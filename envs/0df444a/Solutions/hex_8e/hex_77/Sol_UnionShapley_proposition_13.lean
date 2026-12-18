-- Prove2me | solution 1 for UnionShapley.proposition_13
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:16:09.509396+00:00
-- url     : https://prove2.me/submissions/67e6c4fd-46dd-4047-8e5f-2d753e89f671

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 13, all three equivalent conditions. -/
theorem _root_.solution (φ : GroupValue) (p : ℕ → ℕ → ℝ)
    (hp : AdmissibleWeights p) (hrep : RepresentsGroupWeights φ p) :
    (SingletonEfficiency φ ↔ ExtendsPlayerValue φ shapleyValue) ∧
    (ExtendsPlayerValue φ shapleyValue ↔ ∀ t, 1 ≤ t → p t 1 = 1 / (t : ℝ)) := by
  have hdiv_res : ∀ (N : Finset ℕ) (v : Game) (T : Finset ℕ), T ⊆ N →
      dividend (restrictGame N v) T = dividend v T := by
    intro N v T hTN
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUN : U ⊆ N := (Finset.mem_powerset.mp hU).trans hTN
    simp [Finset.inter_eq_left.mpr hUN]
  have hdiv_unam : ∀ (N : Finset ℕ), N.Nonempty → ∀ T ∈ N.powerset,
      dividend (unanimity N) T = if T = N then 1 else 0 := by
    intro N hNne T hTN
    rw [Finset.mem_powerset] at hTN
    unfold dividend unanimity
    dsimp only
    split_ifs with hEq
    · rw [hEq, Finset.sum_eq_single N]
      · simp [hNne]
      · intro U hU hUN
        have hnot : ¬ N ⊆ U := fun hNU => hUN (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) hNU)
        simp [hnot]
      · intro hNmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hNmem
    · refine Finset.sum_eq_zero fun U hU => ?_
      have hnot : ¬ N ⊆ U := fun hNU => hEq (Finset.Subset.antisymm hTN (hNU.trans (Finset.mem_powerset.mp hU)))
      simp [hnot]
  have hsv_rep : PlayerDividendRepresentation shapleyValue (fun t => 1 / (t : ℝ)) := by
    intro N v i hi
    unfold shapleyValue PlayerValue.ofFormula
    dsimp only
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hdiv_res N v T hT.1]
    ring
  have hiff2 : ExtendsPlayerValue φ shapleyValue ↔ ∀ t, 1 ≤ t → p t 1 = 1 / (t : ℝ) := by
    constructor
    · intro hext t ht
      let N : Finset ℕ := Finset.range t
      have hNcard : N.card = t := Finset.card_range t
      have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
      have h0 : 0 ∈ N := Finset.mem_range.mpr (by omega)
      have hEq := hext N (unanimity N) 0 h0
      rw [hrep N (unanimity N) {0} (Finset.singleton_subset_iff.mpr h0) (Finset.singleton_nonempty 0),
          hsv_rep N (unanimity N) 0 h0] at hEq
      have hlhs : ∑ T ∈ N.powerset.filter (fun T => ({0} ∩ T).Nonempty),
          p T.card ({0} ∩ T).card * dividend (unanimity N) T = p t 1 := by
        rw [Finset.sum_eq_single N]
        · have h0N : ({0} ∩ N : Finset ℕ) = {0} := by ext x; simp [h0]
          rw [hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl, h0N]
          simp [hNcard]
        · intro T hT hTN
          rw [Finset.mem_filter] at hT
          rw [hdiv_unam N hNne T hT.1, if_neg hTN, mul_zero]
        · intro hNmem
          exfalso; apply hNmem
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.Subset.rfl, ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 0, h0⟩⟩⟩
      have hrhs : ∑ T ∈ N.powerset.filter (fun T => 0 ∈ T),
          (1 / (T.card : ℝ)) * dividend (unanimity N) T = 1 / (t : ℝ) := by
        rw [Finset.sum_eq_single N]
        · rw [hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl]
          simp [hNcard]
        · intro T hT hTN
          rw [Finset.mem_filter] at hT
          rw [hdiv_unam N hNne T hT.1, if_neg hTN, mul_zero]
        · intro hNmem
          exfalso; apply hNmem
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.Subset.rfl, h0⟩
      rw [hlhs, hrhs] at hEq
      exact hEq
    · intro hp_eq N v i hi
      rw [hrep N v {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i),
          hsv_rep N v i hi]
      have hfilt : N.powerset.filter (fun T => ({i} ∩ T).Nonempty) =
          N.powerset.filter (fun T => i ∈ T) := by
        ext T; simp [Finset.Nonempty]
      rw [hfilt]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_filter] at hT
      have hinter : ({i} ∩ T : Finset ℕ) = {i} := by ext x; simp [hT.2]
      have hcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hT.2⟩
      rw [hinter, Finset.card_singleton, hp_eq T.card hcard]
  have hmobius : ∀ (N : Finset ℕ) (v : Game), ∑ T ∈ N.powerset, dividend v T = v N := by
    intro N v
    unfold dividend
    have hswap : ∑ T ∈ N.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U =
        ∑ U ∈ N.powerset, (∑ T ∈ N.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * v U := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUT => ⟨hUT.trans hT, hUT⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_eq_single N]
    · have hfilt : N.powerset.filter (fun T => N ⊆ T) = {N} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      rw [hfilt]; simp
    · intro U hU hUN
      rw [Finset.mem_powerset] at hU
      have hbij : ∑ T ∈ N.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
          ∑ R ∈ (N \ U).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
        · intro T₁ hT₁ T₂ hT₂ hEq
          rw [Finset.mem_filter] at hT₁ hT₂
          rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, hEq]
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨R ∪ U, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hU, Finset.subset_union_right⟩
          · have hdisj : Disjoint R U := Finset.sdiff_disjoint.mono_left hR
            exact Finset.union_sdiff_cancel_right hdisj
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.card_sdiff_of_subset hT.2]
      rw [hbij]
      have hne : (N \ U).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hNU; exact hUN (Finset.Subset.antisymm hU hNU)
      have hpow : ∀ (A : Finset ℕ), A.Nonempty → ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
        intro A hA
        obtain ⟨a, ha⟩ := hA
        have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
        have hnot : a ∉ A.erase a := Finset.notMem_erase a A
        rw [hAeq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun R hR => ?_
            have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
            rw [Finset.card_insert_of_notMem haR, pow_succ]
            ring
          · intro R₁ hR₁ R₂ hR₂ hEq
            have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
            have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
            have := congrArg (fun S => S.erase a) hEq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro R hR1 hR2
          rw [Finset.mem_image] at hR2
          obtain ⟨R', _, rfl⟩ := hR2
          exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
      rw [hpow (N \ U) hne, zero_mul]
    · intro hNmem
      exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hNmem
  refine ⟨⟨?_, ?_⟩, hiff2⟩
  · intro heff
    rw [hiff2]
    intro t ht
    let N : Finset ℕ := Finset.range t
    have hNcard : N.card = t := Finset.card_range t
    have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
    have heffN := heff N (unanimity N)
    have hvN : unanimity N N = 1 := by simp [unanimity, hNne]
    rw [hvN] at heffN
    have hphi : ∀ i ∈ N, φ N (unanimity N) {i} = p t 1 := by
      intro i hi
      rw [hrep N (unanimity N) {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)]
      rw [Finset.sum_eq_single N]
      · have hiN : ({i} ∩ N : Finset ℕ) = {i} := by ext x; simp [hi]
        rw [hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl, hiN]
        simp [hNcard]
      · intro T hT hTN
        rw [Finset.mem_filter] at hT
        rw [hdiv_unam N hNne T hT.1, if_neg hTN, mul_zero]
      · intro hNmem
        exfalso; apply hNmem
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.rfl, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hi⟩⟩⟩
    have hsum : ∑ i ∈ N, φ N (unanimity N) {i} = (t : ℝ) * p t 1 := by
      rw [Finset.sum_congr rfl hphi, Finset.sum_const, nsmul_eq_mul, hNcard]
    rw [hsum] at heffN
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ht0]
    linarith
  · intro hext N v
    have h1 : ∑ i ∈ N, φ N v {i} = ∑ i ∈ N, ∑ T ∈ N.powerset.filter (fun T => i ∈ T), (1 / (T.card : ℝ)) * dividend v T := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hext N v i hi, hsv_rep N v i hi]
    rw [h1]
    have hswap : ∑ i ∈ N, ∑ T ∈ N.powerset.filter (fun T => i ∈ T), (1 / (T.card : ℝ)) * dividend v T =
        ∑ T ∈ N.powerset, ∑ _i ∈ T, (1 / (T.card : ℝ)) * dividend v T := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
    rw [hswap]
    have hterm : ∀ T ∈ N.powerset, ∑ _i ∈ T, (1 / (T.card : ℝ)) * dividend v T = dividend v T := by
      intro T _
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases hT : T = ∅
      · subst hT; simp [dividend, v.empty_worth]
      · have hpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
        field_simp [hpos]
    rw [Finset.sum_congr rfl hterm, hmobius N v]

end UnionShapley

