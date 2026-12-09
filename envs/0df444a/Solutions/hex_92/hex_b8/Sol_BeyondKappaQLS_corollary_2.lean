-- Prove2me | solution 1 for BeyondKappaQLS.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:30:52.535068+00:00
-- url     : https://prove2.me/submissions/527cc934-e792-4dea-b254-4033cc34c811

import Definitions.hex_a2.hex_7c.Def_BeyondKappaQLS_GenInverse

set_option autoImplicit false

open Filter Finset
open scoped Topology

private theorem finite_step_two_sided (n : ℕ) (x w : Fin n → ℝ) (s : ℝ) :
    let f : ℝ → ℝ := fun t => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ t), w k
    Function.leftLim f s = ∑ k ∈ Finset.univ.filter (fun k => x k < s), w k ∧
    Function.rightLim f s = f s := by
  dsimp only
  let f : ℝ → ℝ := fun t => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ t), w k
  let left : ℝ := ∑ k ∈ Finset.univ.filter (fun k => x k < s), w k
  change Function.leftLim f s = left ∧ Function.rightLim f s = f s
  constructor
  · apply leftLim_eq_of_tendsto
    have heq : f =ᶠ[𝓝[<] s] (fun _ => left) := by
      have h : ∀ᶠ t in 𝓝[<] s, ∀ k ∈ (univ : Finset (Fin n)), x k ≤ t ↔ x k < s := by
        apply (eventually_all_finset _).mpr
        intro k _
        by_cases hk : x k < s
        · filter_upwards [Ioo_mem_nhdsLT hk] with t ht
          exact iff_of_true ht.1.le hk
        · filter_upwards [self_mem_nhdsWithin (s := Set.Iio s)] with t ht
          exact iff_of_false (not_le.mpr (ht.trans_le (not_lt.mp hk))) hk
      filter_upwards [h] with t ht
      dsimp [f, left]
      congr 1
      ext k
      simp only [mem_filter, mem_univ, true_and]
      exact ht k (mem_univ k)
    exact (tendsto_congr' heq).mpr tendsto_const_nhds
  · apply rightLim_eq_of_tendsto
    have heq : f =ᶠ[𝓝[>] s] (fun _ => f s) := by
      have h : ∀ᶠ t in 𝓝[>] s, ∀ k ∈ (univ : Finset (Fin n)), x k ≤ t ↔ x k ≤ s := by
        apply (eventually_all_finset _).mpr
        intro k _
        by_cases hk : x k ≤ s
        · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi s)] with t ht
          exact iff_of_true (hk.trans ht.le) hk
        · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hk)] with t ht
          exact iff_of_false (not_le.mpr ht.2) hk
      filter_upwards [h] with t ht
      dsimp [f]
      congr 1
      ext k
      simp only [mem_filter, mem_univ, true_and]
      exact ht k (mem_univ k)
    exact (tendsto_congr' heq).mpr tendsto_const_nhds


private theorem finite_step_first_crossing (n : ℕ) (x w : Fin n → ℝ) (y : ℝ)
    (hy : 0 < y) (hyw : y < ∑ k, w k) :
    let f : ℝ → ℝ := fun t => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ t), w k
    ∃ q, IsLeast {t : ℝ | y < f t} q ∧ Function.leftLim f q ≤ y := by
  let f : ℝ → ℝ := fun t => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ t), w k
  let T : Finset ℝ := Finset.univ.image x
  let Q := T.filter (fun t => y < f t)
  have hT : T.Nonempty := by
    by_contra h
    have hz : (Finset.univ : Finset (Fin n)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact h ⟨x k, Finset.mem_image_of_mem x hk⟩
    rw [hz, Finset.sum_empty] at hyw
    exact (not_lt_of_ge hy.le) hyw
  have hQ : Q.Nonempty := by
    let t := T.max' hT
    have ht : t ∈ T := Finset.max'_mem T hT
    have hf : f t = ∑ k, w k := by
      dsimp only [f]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' T (x k) (Finset.mem_image_of_mem x (Finset.mem_univ k))
    refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩⟩
    rwa [hf]
  let q := Q.min' hQ
  have hq : q ∈ Q := Finset.min'_mem Q hQ
  have hmin (t : ℝ) (ht : y < f t) : q ≤ t := by
    let U := T.filter (fun r => r ≤ t)
    have hU : U.Nonempty := by
      by_contra h
      have hz : (Finset.univ.filter (fun k => x k ≤ t)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        exact h ⟨x k, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ k),
          (Finset.mem_filter.mp hk).2⟩⟩
      change y < ∑ k ∈ Finset.univ.filter (fun k => x k ≤ t), w k at ht
      rw [hz, Finset.sum_empty] at ht
      exact (not_lt_of_ge hy.le) ht
    let u := U.max' hU
    have hu := Finset.mem_filter.mp (Finset.max'_mem U hU)
    have hf : f u = f t := by
      dsimp only [f]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hk => hk.trans hu.2, fun hk => Finset.le_max' U _ <|
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ k), hk⟩⟩
    have huQ : u ∈ Q := Finset.mem_filter.mpr ⟨hu.1, by rwa [hf]⟩
    exact (Finset.min'_le Q u huQ).trans hu.2
  refine ⟨q, ⟨(Finset.mem_filter.mp hq).2, hmin⟩, ?_⟩
  have hleft : Function.leftLim f q = ∑ k ∈ Finset.univ.filter (fun k => x k < q), w k :=
    (finite_step_two_sided n x w q).1
  rw [hleft]
  let U := T.filter (fun r => r < q)
  by_cases hU : U.Nonempty
  · let u := U.max' hU
    have hu := Finset.mem_filter.mp (Finset.max'_mem U hU)
    have hf : f u = ∑ k ∈ Finset.univ.filter (fun k => x k < q), w k := by
      dsimp only [f]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hk => hk.trans_lt hu.2, fun hk => Finset.le_max' U _ <|
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ k), hk⟩⟩
    rw [← hf]
    exact le_of_not_gt (fun h => (not_le_of_gt hu.2) (hmin u h))
  · have hz : (Finset.univ.filter (fun k => x k < q)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact hU ⟨x k, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ k),
        (Finset.mem_filter.mp hk).2⟩⟩
    rw [hz, Finset.sum_empty]
    exact hy.le


open BeyondKappaQLS

theorem solution (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) (w : Fin n → ℝ)
    (hw : ∀ k, 0 < w k) :
    let f : ℝ → ℝ := fun s => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ s), w k
    (∀ s : ℝ, Function.leftLim f s = ∑ k ∈ Finset.univ.filter (fun k => x k < s), w k ∧
      Function.rightLim f s = f s) ∧
    ∀ y : ℝ, 0 < y → y < ∑ k, w k →
      ∃ q : ℝ, genInv f y = (q : EReal) ∧ Function.leftLim f q ≤ y ∧ y < f q := by
  let f : ℝ → ℝ := fun t => ∑ k ∈ Finset.univ.filter (fun k => x k ≤ t), w k
  refine ⟨finite_step_two_sided n x w, ?_⟩
  intro y hy hyw
  obtain ⟨q, hq, hl⟩ := finite_step_first_crossing n x w y hy hyw
  have hqf : y < f q := hq.1
  have hqQuant : IsQuantile f y q := by
    refine ⟨hl, ?_⟩
    rw [(finite_step_two_sided n x w q).2]
    exact hqf.le
  have hqGreatest : IsGreatest ((fun t : ℝ => (t : EReal)) '' {t : ℝ | IsQuantile f y t}) (q : EReal) := by
    constructor
    · exact ⟨q, hqQuant, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      change (t : EReal) ≤ (q : EReal)
      exact_mod_cast (show t ≤ q by
        by_contra! hqt
        have hft : f q ≤ Function.leftLim f t := by
          rw [(finite_step_two_sided n x w t).1]
          unfold f
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            have h := Finset.mem_filter.mp hk
            exact Finset.mem_filter.mpr ⟨h.1, h.2.trans_lt hqt⟩
          · intro k _ _
            exact (hw k).le
        exact (not_le_of_gt hqf) (hft.trans ht.1))
  exact ⟨q, hqGreatest.csSup_eq, hl, hqf⟩

#print axioms solution
