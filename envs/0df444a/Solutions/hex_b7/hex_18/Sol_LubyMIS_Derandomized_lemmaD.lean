-- Prove2me | solution 1 for LubyMIS.Derandomized.lemmaD
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:27:38.950624+00:00
-- url     : https://prove2.me/submissions/1db4b155-0e86-4da2-825f-046efa6a5a9b

import Mathlib
import Definitions.hex_a4.hex_63.Def_LubyMIS_Derandomized_Basic
import Theorems.hex_4a.hex_f5.Thm_LubyMIS_Derandomized_technical_lemma
import Theorems.hex_5b.hex_c4.Thm_LubyMIS_Derandomized_pprime_bounds

set_option autoImplicit false

namespace LubyMIS.Derandomized.LCLib
open MeasureTheory ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- neighbours of `i`, sorted by degree ascending -/
noncomputable def nb (i : V) : List V :=
  (H.neighborFinset i).toList.mergeSort (fun a b => decide (H.degree a ≤ H.degree b))

lemma nb_perm (i : V) : (nb H i).Perm (H.neighborFinset i).toList := List.mergeSort_perm _ _

lemma nb_length (i : V) : (nb H i).length = H.degree i := by
  rw [(nb_perm H i).length_eq, Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]

lemma nb_nodup (i : V) : (nb H i).Nodup := (nb_perm H i).nodup_iff.mpr (Finset.nodup_toList _)

lemma nb_mem (i v : V) : v ∈ nb H i ↔ H.Adj i v := by
  rw [(nb_perm H i).mem_iff, Finset.mem_toList, SimpleGraph.mem_neighborFinset]

lemma nb_sorted (i : V) : (nb H i).Pairwise (fun a b => H.degree a ≤ H.degree b) := by
  have := List.pairwise_mergeSort (le := fun a b => decide (H.degree a ≤ H.degree b))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (H.neighborFinset i).toList
  exact this.imp (fun h => by simpa using h)

/-- `a k` = the `k`-th neighbour (1-indexed). -/
noncomputable def a (i : V) (k : ℕ) : V := (nb H i).getD (k - 1) i

lemma a_eq (i : V) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ H.degree i) :
    a H i k = (nb H i)[k - 1]'(by rw [nb_length]; omega) := by
  unfold a; rw [List.getD_eq_getElem]

lemma a_adj (i : V) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ H.degree i) : H.Adj i (a H i k) := by
  rw [← nb_mem, a_eq H i k hk1 hk]; exact List.getElem_mem _

lemma a_inj (i : V) (k l : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ H.degree i) (hl1 : 1 ≤ l) (hl : l ≤ H.degree i)
    (h : a H i k = a H i l) : k = l := by
  rw [a_eq H i k hk1 hk, a_eq H i l hl1 hl] at h
  have := (List.Nodup.getElem_inj_iff (nb_nodup H i)).mp h
  omega

lemma a_mono (i : V) (l k : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ H.degree i) :
    H.degree (a H i l) ≤ H.degree (a H i k) := by
  rcases eq_or_lt_of_le hlk with h | h
  · rw [h]
  rw [a_eq H i l hl1 (by omega), a_eq H i k (by omega) hk]
  exact List.pairwise_iff_getElem.mp (nb_sorted H i) _ _ _ _ (by omega)

lemma a_surj (i v : V) (hv : H.Adj i v) : ∃ k, 1 ≤ k ∧ k ≤ H.degree i ∧ a H i k = v := by
  rw [← nb_mem] at hv
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
  refine ⟨m + 1, by omega, by rw [← nb_length]; omega, ?_⟩
  rw [a_eq H i (m + 1) (by omega) (by rw [← nb_length]; omega)]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Core of Lemmas C and D: marginals `P (d v)`, antitone in the degree, at most `1/(2 d)`. -/
theorem core (coin : V → Ω → Bool) (hmeas : ∀ v, Measurable (coin v))
    (hpair : Pairwise fun u v => IndepFun (coin u) (coin v) μ) (P : ℕ → ℝ)
    (hP0 : ∀ d, 1 ≤ d → 0 ≤ P d) (hPle : ∀ d, 1 ≤ d → P d ≤ 1 / (2 * (d : ℝ)))
    (hPanti : ∀ d d', 1 ≤ d → d ≤ d' → P d' ≤ P d)
    (hmarg : ∀ v, 1 ≤ H.degree v → μ.real {ω | coin v ω = true} = P (H.degree v)) (i : V) :
    μ.real {ω | i ∈ nbhd H (selectB H (fun v => coin v ω))} ≥
      1 / 4 * min (∑ j ∈ H.neighborFinset i, P (H.degree j)) (1 / 2) := by
  classical
  set D := H.degree i with hD
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have : H.neighborFinset i = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]; omega
    rw [this, Finset.sum_empty, min_eq_left (by norm_num)]
    simp only [mul_zero]; exact measureReal_nonneg
  -- events
  let X : V → Set Ω := fun v => {ω | coin v ω = true}
  have hXm : ∀ v, MeasurableSet (X v) := fun v => hmeas v (measurableSet_singleton true)
  have hdeg1 : ∀ v, H.Adj i v → 1 ≤ H.degree v := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨i, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv.symm⟩
  have hdeg1' : ∀ u v, H.Adj u v → 1 ≤ H.degree u := by
    intro u v huv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
  have hinter : ∀ u v, u ≠ v → 1 ≤ H.degree u → 1 ≤ H.degree v →
      μ.real (X u ∩ X v) = P (H.degree u) * P (H.degree v) := by
    intro u v huv hu hv
    have := (hpair huv).measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton _) (measurableSet_singleton _)
    have e : X u ∩ X v = coin u ⁻¹' {true} ∩ coin v ⁻¹' {true} := by ext; simp [X]
    rw [e, measureReal_def, this, ENNReal.toReal_mul]
    rw [← hmarg u hu, ← hmarg v hv]; rfl
  -- indexing
  let p : ℕ → ℝ := fun k => if 1 ≤ k ∧ k ≤ D then P (H.degree (a H i k)) else 0
  have hp : ∀ k, 1 ≤ k → k ≤ D → p k = P (H.degree (a H i k)) := by
    intro k h1 h2; simp only [p, if_pos (And.intro h1 h2)]
  have hanti : ∀ j k : ℕ, 1 ≤ j → j ≤ k → k ≤ D → p k ≤ p j := by
    intro j k hj hjk hk
    rw [hp k (by omega) hk, hp j hj (by omega)]
    exact hPanti _ _ (hdeg1 _ (a_adj H i j hj (by omega))) (a_mono H i j k hj hjk hk)
  have hpD : 0 ≤ p D := by rw [hp D hDpos le_rfl]; exact hP0 _ (hdeg1 _ (a_adj H i D hDpos le_rfl))
  obtain ⟨ℓ, hℓ1, hℓD, hγ⟩ := technical_lemma D hDpos p hanti hpD 2 (by norm_num)
  -- α_D equals the neighbour sum
  have hαD : ∑ j ∈ Finset.Icc 1 D, p j = ∑ j ∈ H.neighborFinset i, P (H.degree j) := by
    apply Finset.sum_bij (fun k _ => a H i k)
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (a_adj H i k hk.1 hk.2)
    · intro k hk l hl h; simp only [Finset.mem_Icc] at hk hl
      exact a_inj H i k l hk.1 hk.2 hl.1 hl.2 h
    · intro v hv
      obtain ⟨k, h1, h2, h3⟩ := a_surj H i v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
      exact ⟨k, Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact hp k hk.1 hk.2
  -- events E_k, A_k
  let E : ℕ → Set Ω := fun k => X (a H i k) \ ⋃ l ∈ Finset.Ico 1 k, X (a H i l)
  let A : ℕ → Set Ω := fun k => {ω | a H i k ∈ selectB H (fun v => coin v ω)}
  let Z : ℕ → Finset V := fun k =>
    (H.neighborFinset (a H i k)).filter (fun z => H.degree (a H i k) ≤ H.degree z)
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    exact (hXm _).diff (Finset.measurableSet_biUnion _ (fun l _ => hXm _))
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k
    have e : A k = X (a H i k) ∩ ⋂ j : V,
        {ω | H.Adj (a H i k) j → coin j ω = true → H.degree j < H.degree (a H i k)} := by
      ext ω; simp [A, X, selectB]
    rw [e]
    refine (hXm _).inter (MeasurableSet.iInter fun j => ?_)
    by_cases h1 : H.Adj (a H i k) j
    · by_cases h2 : H.degree j < H.degree (a H i k)
      · have : {ω | H.Adj (a H i k) j → coin j ω = true → H.degree j < H.degree (a H i k)} =
            Set.univ := by ext ω; simp [h2]
        rw [this]; exact MeasurableSet.univ
      · have : {ω | H.Adj (a H i k) j → coin j ω = true → H.degree j < H.degree (a H i k)} =
            (X j)ᶜ := by ext ω; simp [X, h1, h2]
        rw [this]; exact (hXm j).compl
    · have : {ω | H.Adj (a H i k) j → coin j ω = true → H.degree j < H.degree (a H i k)} =
          Set.univ := by ext ω; simp [h1]
      rw [this]; exact MeasurableSet.univ
  -- disjointness
  have hdisj : (↑(Finset.Icc 1 ℓ) : Set ℕ).PairwiseDisjoint (fun k => E k ∩ A k) := by
    intro k hk l hl hkl
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk hl
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hkl with h | h
    · apply h2.1.2
      exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk.1, h⟩) h1.1.1
    · apply h1.1.2
      exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hl.1, h⟩) h2.1.1
  -- union inside target
  have hsub : (⋃ k ∈ Finset.Icc 1 ℓ, E k ∩ A k) ⊆ {ω | i ∈ nbhd H (selectB H (fun v => coin v ω))} := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_Icc] at hω
    obtain ⟨k, hk, -, hA⟩ := hω
    simp only [Set.mem_setOf_eq, nbhd, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a H i k, hA, a_adj H i k hk.1 (by omega)⟩
  have hmain : ∑ k ∈ Finset.Icc 1 ℓ, μ.real (E k ∩ A k) ≤
      μ.real {ω | i ∈ nbhd H (selectB H (fun v => coin v ω))} := by
    rw [← measureReal_biUnion_finset hdisj (fun k _ => (hEm k).inter (hAm k))]
    exact measureReal_mono hsub
  -- per-k bound
  have hk_bound : ∀ k ∈ Finset.Icc 1 ℓ,
      p k / 2 - ∑ l ∈ Finset.Ico 1 k, p l * p k ≤ μ.real (E k ∩ A k) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hkD : k ≤ D := by omega
    set ak := a H i k
    have hak1 : 1 ≤ H.degree ak := hdeg1 _ (a_adj H i k hk.1 hkD)
    -- E_k ⊆ (E_k ∩ A_k) ∪ (X ak ∩ ⋃ z ∈ Z k, X z)
    have h1 : E k ⊆ (E k ∩ A k) ∪ ⋃ z ∈ Z k, (X ak ∩ X z) := by
      intro ω hω
      by_cases hA : ω ∈ A k
      · exact Or.inl ⟨hω, hA⟩
      · right
        have hc : coin ak ω = true := hω.1
        simp only [A, Set.mem_setOf_eq, selectB, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and, not_forall, not_lt] at hA
        obtain ⟨z, hz1, hz2, hz3⟩ := hA hc
        simp only [Set.mem_iUnion]
        refine ⟨z, ?_, hc, hz2⟩
        simp only [Z, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hz1, hz3⟩
    have h2 : μ.real (⋃ z ∈ Z k, (X ak ∩ X z)) ≤ P (H.degree ak) / 2 := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have : ∀ z ∈ Z k, μ.real (X ak ∩ X z) ≤ P (H.degree ak) * (1 / (2 * (H.degree ak : ℝ))) := by
        intro z hz
        simp only [Z, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
        rw [hinter ak z (H.ne_of_adj hz.1) hak1 (hdeg1' z ak hz.1.symm)]
        apply mul_le_mul_of_nonneg_left _ (hP0 _ hak1)
        refine (hPle _ (hdeg1' z ak hz.1.symm)).trans ?_
        have : (1 : ℝ) ≤ H.degree ak := by exact_mod_cast hak1
        have : (H.degree ak : ℝ) ≤ H.degree z := by exact_mod_cast hz.2
        apply one_div_le_one_div_of_le (by positivity); linarith
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hZc : ((Z k).card : ℝ) ≤ H.degree ak := by
        have : (Z k).card ≤ H.degree ak := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
        exact_mod_cast this
      have hd : (0 : ℝ) < H.degree ak := by exact_mod_cast hak1
      have hP := hP0 _ hak1
      calc ((Z k).card : ℝ) * (P (H.degree ak) * (1 / (2 * (H.degree ak : ℝ))))
          ≤ (H.degree ak : ℝ) * (P (H.degree ak) * (1 / (2 * (H.degree ak : ℝ)))) :=
            mul_le_mul_of_nonneg_right hZc (by positivity)
        _ = P (H.degree ak) / 2 := by field_simp
    have h3 : μ.real (E k) ≤ μ.real (E k ∩ A k) + P (H.degree ak) / 2 := by
      calc μ.real (E k) ≤ μ.real ((E k ∩ A k) ∪ ⋃ z ∈ Z k, (X ak ∩ X z)) := measureReal_mono h1
        _ ≤ μ.real (E k ∩ A k) + μ.real (⋃ z ∈ Z k, (X ak ∩ X z)) := measureReal_union_le _ _
        _ ≤ _ := by linarith
    -- E_k lower bound
    have h4 : p k - ∑ l ∈ Finset.Ico 1 k, p l * p k ≤ μ.real (E k) := by
      have hsub2 : X ak ⊆ E k ∪ ⋃ l ∈ Finset.Ico 1 k, (X ak ∩ X (a H i l)) := by
        intro ω hω
        by_cases hE : ω ∈ E k
        · exact Or.inl hE
        · right
          have : ω ∈ ⋃ l ∈ Finset.Ico 1 k, X (a H i l) := by
            by_contra hc; exact hE ⟨hω, hc⟩
          simp only [Set.mem_iUnion] at this ⊢
          obtain ⟨l, hl, hx⟩ := this
          exact ⟨l, hl, hω, hx⟩
      have hb : μ.real (⋃ l ∈ Finset.Ico 1 k, (X ak ∩ X (a H i l))) ≤
          ∑ l ∈ Finset.Ico 1 k, p l * p k := by
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        simp only [Finset.mem_Ico] at hl
        have hne : ak ≠ a H i l := by
          intro h; have := a_inj H i k l hk.1 hkD hl.1 (by omega) h; omega
        rw [hinter ak (a H i l) hne hak1 (hdeg1 _ (a_adj H i l hl.1 (by omega))),
          hp k hk.1 hkD, hp l hl.1 (by omega), mul_comm]
      have hXa : μ.real (X ak) = p k := by rw [hp k hk.1 hkD]; exact hmarg ak hak1
      have := (measureReal_mono hsub2).trans (measureReal_union_le (μ := μ) _ _)
      linarith
    have hpk : p k = P (H.degree ak) := hp k hk.1 hkD
    linarith
  -- assemble
  have hswap : ∑ k ∈ Finset.Icc 1 ℓ, ∑ l ∈ Finset.Ico 1 k, p l * p k =
      ∑ j ∈ Finset.Icc 1 ℓ, ∑ k ∈ Finset.Ioc j ℓ, p j * p k := by
    apply Finset.sum_comm'
    intro k l
    simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hsum := Finset.sum_le_sum hk_bound
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hswap] at hsum
  rw [hαD] at hγ
  linarith

end LubyMIS.Derandomized.LCLib

open MeasureTheory ProbabilityTheory LubyMIS.Derandomized in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (n q : ℕ) (hq : q.Prime) (hnq : n ≤ q)
    (hq2 : q ≤ 2 * n) (hV : Fintype.card V ≤ n) (hdeg : ∀ i, 16 * H.degree i < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (coin : V → Ω → Bool) (hmeas : ∀ v, Measurable (coin v))
    (hpair : Pairwise fun u v => IndepFun (coin u) (coin v) μ)
    (hmarg : ∀ v, 1 ≤ H.degree v →
      μ.real {ω | coin v ω = true} = ((q / (2 * H.degree v) : ℕ) : ℝ) / q) (i : V) :
    μ.real {ω | i ∈ nbhd H (selectB H (fun v => coin v ω))} ≥ 1 / 9 * min (sumInv H i) 1 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h := LubyMIS.Derandomized.LCLib.core H μ coin hmeas hpair
    (fun d => ((q / (2 * d) : ℕ) : ℝ) / q)
    (fun d _ => by positivity)
    (fun d hd => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      rw [div_le_iff₀ hqpos]
      have : ((q / (2 * d) : ℕ) : ℝ) ≤ (q : ℝ) / ((2 * d : ℕ) : ℝ) := Nat.cast_div_le
      calc ((q / (2 * d) : ℕ) : ℝ) ≤ (q : ℝ) / ((2 * d : ℕ) : ℝ) := this
        _ = 1 / (2 * (d : ℝ)) * q := by push_cast; field_simp)
    (fun d d' hd hdd' => by
      apply div_le_div_of_nonneg_right _ hqpos.le
      exact_mod_cast Nat.div_le_div_left (by omega) (by omega))
    hmarg i
  have hlow : ∀ j ∈ H.neighborFinset i, 8 / 9 * (1 / (2 * (H.degree j : ℝ))) ≤
      ((q / (2 * H.degree j) : ℕ) : ℝ) / q := by
    intro j hj
    have hj1 : 1 ≤ H.degree j := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨i, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hj).symm⟩
    exact (pprime_bounds n q (H.degree j) hq hnq hq2 hj1 (hdeg j)).1
  have hs : ∑ j ∈ H.neighborFinset i, 8 / 9 * (1 / (2 * (H.degree j : ℝ))) = 4 / 9 * sumInv H i := by
    unfold sumInv; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; field_simp; ring
  have hsum := Finset.sum_le_sum hlow
  rw [hs] at hsum
  have hs0 : 0 ≤ sumInv H i := by
    unfold sumInv; apply Finset.sum_nonneg; intro j _; positivity
  have hm : 4 / 9 * min (sumInv H i) 1 ≤
      min (∑ j ∈ H.neighborFinset i, ((q / (2 * H.degree j) : ℕ) : ℝ) / q) (1 / 2) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hsum
    · have := min_le_right (sumInv H i) 1; linarith
  linarith
