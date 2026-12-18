-- Prove2me | solution 2 for ShapleyFair.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:11:22.116698+00:00
-- url     : https://prove2.me/submissions/29008f9d-5624-4eba-9fd1-95c761a041ad

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel


open Finset ShapleyFair

namespace SFAux

lemma inCube_iff {m : ℕ} (x : Bundle m) : InCube x ↔ x ∈ bundleCube m := by
  simp only [InCube, bundleCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩, fun h e => ⟨h.1 e, h.2 e⟩⟩

lemma coalSet_closed {n m : ℕ} (S : Finset (Fin n)) (y : Bundle m) :
    IsClosed {z : Allocation n m | IsCoalitionAllocation S y z} := by
  have h1 : {z : Allocation n m | IsCoalitionAllocation S y z} =
      (⋂ i ∈ S, ⋂ e, ({z : Allocation n m | 0 ≤ z i e} ∩ {z | z i e ≤ 1})) ∩
      (⋂ i ∈ (Sᶜ : Finset (Fin n)), ⋂ e, {z : Allocation n m | z i e = 0}) ∩
      (⋂ e, {z : Allocation n m | ∑ i ∈ S, z i e = y e}) := by
    ext z
    simp only [IsCoalitionAllocation, InCube, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter, mem_compl]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun i hi e => h1 i hi e, fun i hi e => by rw [h2 i hi]; rfl⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i hi e => h1 i hi e, fun i hi => funext fun e => h2 i hi e, h3⟩
  rw [h1]
  have hc : ∀ i e, Continuous fun z : Allocation n m => z i e :=
    fun i e => (continuous_apply e).comp (continuous_apply i)
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_biInter fun i _ => isClosed_iInter fun e =>
      (isClosed_le continuous_const (hc i e)).inter (isClosed_le (hc i e) continuous_const)
  · exact isClosed_biInter fun i _ => isClosed_iInter fun e => isClosed_eq (hc i e) continuous_const
  · exact isClosed_iInter fun e => isClosed_eq (continuous_finsetSum _ fun i _ => hc i e)
      continuous_const

theorem exists_maximizer {n m : ℕ} (I : Instance n m) (hI : IsContinuousInstance I)
    (S : Finset (Fin n)) (hS : S.Nonempty) : ∃ z, IsWelfareMaximizer I S z := by
  set K := {z : Allocation n m | IsCoalitionAllocation S (fullBundle m) z}
  have hKc : IsCompact K := by
    apply IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1))
      (coalSet_closed S _)
    intro z hz
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i e
    by_cases hi : i ∈ S
    · exact hz.1 i hi e
    · rw [hz.2.1 i hi]; simp
  obtain ⟨j, hj⟩ := hS
  have hKn : K.Nonempty := by
    refine ⟨fun i => if i = j then fullBundle m else 0, ?_, ?_, ?_⟩
    · intro i _ e; dsimp only; split_ifs <;> simp [fullBundle]
    · intro i hi; have : i ≠ j := fun h => hi (h ▸ hj)
      simp [this]
    · intro e
      have : ∀ i, (if i = j then fullBundle m else (0 : Bundle m)) e =
          if i = j then fullBundle m e else 0 := fun i => by split_ifs <;> rfl
      dsimp only
      rw [sum_congr rfl (fun i _ => this i), sum_ite_eq' S j, if_pos hj]
  have hcont : ContinuousOn (fun z : Allocation n m => ∑ i ∈ S, I.value i (z i)) K := by
    apply continuousOn_finsetSum
    intro i hi
    exact (hI.2 i).comp (continuous_apply i).continuousOn
      (fun z hz => (inCube_iff _).1 (hz.1 i hi))
  obtain ⟨z, hzK, hzmax⟩ := hKc.exists_isMaxOn hKn hcont
  refine ⟨z, hzK, ?_⟩
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 ⟨j, hj⟩)]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, hzK.1, hzK.2.1, hzK.2.2, rfl⟩, ?_⟩
  rintro w ⟨z', h1, h2, h3, rfl⟩
  exact hzmax ⟨h1, h2, h3⟩

theorem exists_selection {n m : ℕ} (I : Instance n m) (hI : IsContinuousInstance I) :
    ∃ X, IsWelfareSelection I X := by
  classical
  refine ⟨fun S => if h : S.Nonempty then (exists_maximizer I hI S h).choose else 0, ?_⟩
  intro S hS
  simp only [dif_pos hS]
  exact (exists_maximizer I hI S hS).choose_spec

lemma concave_cont {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) :
    IsContinuousInstance I := ⟨hI.1, fun i => (hI.2 i).2.2⟩

lemma value_le_full {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) (i : Fin n)
    (x : Bundle m) (hx : InCube x) : I.value i x ≤ I.value i (fullBundle m) := by
  apply (hI.2 i).2.1 ((inCube_iff x).1 hx) ((inCube_iff _).1 (fun e => by simp [fullBundle]))
  intro e; exact (hx e).2

lemma le_coalitionValue {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I)
    (S : Finset (Fin n)) (hS : S.Nonempty) (z : Allocation n m)
    (hz : IsCoalitionAllocation S (fullBundle m) z) :
    ∑ i ∈ S, I.value i (z i) ≤ coalitionValue I S := by
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  apply le_csSup
  · refine ⟨∑ i ∈ S, I.value i (fullBundle m), ?_⟩
    rintro w ⟨z', h1, _, _, rfl⟩
    exact sum_le_sum fun i hi => value_le_full I hI i _ (h1 i hi)
  · exact ⟨z, hz.1, hz.2.1, hz.2.2, rfl⟩

/-- Lemma 3.2. -/
theorem lemma32 {n m : ℕ} (I : Instance n m)
    (hI : IsConcaveInstance I) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (z : Allocation n m) (hz : IsWelfareMaximizer I (insert i S) z) :
    coalitionValue I (insert i S) - coalitionValue I S ≤ I.value i (z i) := by
  rw [← hz.2, sum_insert hi]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [coalitionValue, groupWelfare]
  obtain ⟨j0, hj0⟩ := hS
  have hji : j0 ≠ i := fun h => hi (h ▸ hj0)
  set z' : Allocation n m := fun l => if l = i then 0 else if l = j0 then z j0 + z i else z l
  have hzc := hz.1
  have hnn : ∀ l ∈ insert i S, ∀ e, 0 ≤ z l e := fun l hl e => (hzc.1 l hl e).1
  have hsum : ∀ e, ∑ l ∈ insert i S, z l e = 1 := fun e => hzc.2.2 e
  have hz' : IsCoalitionAllocation S (fullBundle m) z' := by
    refine ⟨fun l hl e => ?_, fun l hl => ?_, fun e => ?_⟩
    · have hli : l ≠ i := fun h => hi (h ▸ hl)
      simp only [z', if_neg hli]
      split_ifs with hl0
      · subst hl0
        have h1 := hnn l (mem_insert_of_mem hl) e
        have h2 := hnn i (mem_insert_self _ _) e
        refine ⟨by simp only [Pi.add_apply]; linarith, ?_⟩
        have : z l e + z i e ≤ ∑ k ∈ insert i S, z k e := by
          rw [sum_insert hi, add_comm]
          have := single_le_sum (fun k hk => hnn k (mem_insert_of_mem hk) e) hl
          linarith
        rw [hsum e] at this; simpa using this
      · exact hzc.1 l (mem_insert_of_mem hl) e
    · simp only [z']
      split_ifs with h1 h2
      · rfl
      · exact absurd (h2 ▸ hj0) hl
      · exact hzc.2.1 l (by simp [h1, hl])
    · have : ∑ l ∈ S, z' l e = ∑ l ∈ S, z l e + z i e := by
        rw [← sum_erase_add S _ hj0, ← sum_erase_add S (fun l => z l e) hj0]
        have : ∑ l ∈ S.erase j0, z' l e = ∑ l ∈ S.erase j0, z l e := by
          refine sum_congr rfl fun l hl => ?_
          have h1 : l ≠ i := fun h => hi (h ▸ mem_of_mem_erase hl)
          have h2 : l ≠ j0 := ne_of_mem_erase hl
          simp [z', h1, h2]
        rw [this]; simp [z', hji]; ring
      rw [this, show (fullBundle m) e = ∑ l ∈ insert i S, z l e from (hsum e).symm, sum_insert hi]
      ring
  have hle := le_coalitionValue I hI S ⟨j0, hj0⟩ z' hz'
  have hmono : ∑ l ∈ S, I.value l (z l) ≤ ∑ l ∈ S, I.value l (z' l) := by
    refine sum_le_sum fun l hl => ?_
    have hli : l ≠ i := fun h => hi (h ▸ hl)
    by_cases hl0 : l = j0
    · subst hl0
      have h1 : z' l = z l + z i := by simp [z', hli]
      rw [h1]
      apply (hI.2 l).2.1 ((inCube_iff _).1 (hzc.1 l (mem_insert_of_mem hl)))
        ((inCube_iff _).1 (by rw [← h1]; exact hz'.1 l hl))
      intro e; simp only [Pi.add_apply]; linarith [hnn i (mem_insert_self _ _) e]
    · simp [z', hli, hl0]
  linarith

/-- Jensen + Lemma 3.2 in the form used for Lemma 3.3 and Section 3.2. -/
theorem shapley_le_avg {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) (i : Fin n)
    (y : Equiv.Perm (Fin n) → Bundle m) (hy : ∀ π, InCube (y π))
    (hmarg : ∀ π, marginalContribution I π i ≤ I.value i (y π)) :
    shapleyValue I i ≤ I.value i (fun e => (∑ π, y π e) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have hJ := (hI.2 i).1.le_map_sum (t := univ)
    (w := fun _ => 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) (p := y)
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun π _ => (inCube_iff _).1 (hy π))
  have heq : (∑ π, (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) • y π) =
      (fun e => (∑ π, y π e) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
    ext e; simp [Finset.sum_apply, div_eq_inv_mul, mul_sum]
  rw [heq] at hJ
  refine le_trans ?_ hJ
  unfold shapleyValue
  rw [div_eq_inv_mul, mul_sum]
  refine sum_le_sum fun π _ => ?_
  simp only [smul_eq_mul, one_div]
  exact mul_le_mul_of_nonneg_left (hmarg π) (by positivity)

theorem temp_inCube {n m : ℕ} (I : Instance n m) (X : Finset (Fin n) → Allocation n m)
    (hX : IsWelfareSelection I X) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    InCube (temporaryBundle X π i) :=
  (hX _ (insert_nonempty _ _)).1.1 i (mem_insert_self _ _)

theorem marg_le_temp {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I)
    (X : Finset (Fin n) → Allocation n m)
    (hX : IsWelfareSelection I X) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    marginalContribution I π i ≤ I.value i (temporaryBundle X π i) :=
  lemma32 I hI _ i (by simp [predecessors]) (X (insert i (predecessors π i)))
    (hX _ (insert_nonempty _ _))

/-- Lemma 3.3. -/
theorem lemma33 {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ i, shapleyValue I i ≤ I.value i (expectedTemporary X i) := fun i =>
  shapley_le_avg I hI i (fun π => temporaryBundle X π i) (fun π => temp_inCube I X hX π i)
    (fun π => marg_le_temp I hI X hX π i)

end SFAux

open ShapleyFair in
theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (z : Allocation n m) (hz : IsWelfareMaximizer I (insert i S) z) :
    coalitionValue I (insert i S) - coalitionValue I S ≤ I.value i (z i) :=
  SFAux.lemma32 I hI S i hi z hz
