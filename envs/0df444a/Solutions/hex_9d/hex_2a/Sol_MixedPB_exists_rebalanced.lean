-- Prove2me | solution 1 for MixedPB.exists_rebalanced
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:43.143589+00:00
-- url     : https://prove2.me/submissions/a4b62bb4-2e5a-46e3-8edb-653c6beacf52

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

noncomputable section

open scoped BigOperators

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π : Fin n → ℝ) :
    ∃ b, IsRebalanced I α π b := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne π with hm
  set M := Finset.univ.sup' hne π with hM
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' hne π
  have hi0' : m = π i0 := by rw [hm]; exact hi0
  have hAB : 0 ≤ α * I.budget := mul_nonneg hα I.budget_pos.le
  set g : ℝ → ℝ := fun L => ∑ i, max (L - π i) 0 with hg
  have hgc : Continuous g := continuous_finsetSum _ fun i _ =>
    (continuous_id.sub continuous_const).max continuous_const
  have hmle : ∀ i, m ≤ π i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hMge : ∀ i, π i ≤ M := fun i => Finset.le_sup' _ (Finset.mem_univ i)
  have hg0 : g m = 0 := by
    simp only [hg]
    exact Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hmle i])
  have hg1 : α * I.budget ≤ g (M + α * I.budget) := by
    simp only [hg]
    calc α * I.budget ≤ max (M + α * I.budget - π i0) 0 := by
          apply le_max_of_le_left; linarith [hMge i0]
      _ ≤ ∑ i, max (M + α * I.budget - π i) 0 :=
          Finset.single_le_sum (f := fun i => max (M + α * I.budget - π i) 0)
            (fun i _ => le_max_right _ _) (Finset.mem_univ i0)
  have hmM : m ≤ M + α * I.budget := by linarith [hmle i0, hMge i0]
  obtain ⟨L, ⟨hL1, -⟩, hL⟩ :=
    intermediate_value_Icc hmM hgc.continuousOn ⟨by rw [hg0]; exact hAB, hg1⟩
  refine ⟨fun i => max (L - π i) 0, ⟨fun i => le_max_right _ _, hL⟩, L, ⟨fun i => ?_, i0, ?_⟩, ?_⟩
  · show L ≤ π i + max (L - π i) 0
    linarith [le_max_left (L - π i) 0]
  · show π i0 + max (L - π i0) 0 = L
    rw [max_eq_left (by linarith)]; ring
  · intro b' L' hb' hL'
    by_contra hlt
    push_neg at hlt
    have hge : ∀ i, max (L - π i) 0 ≤ b' i := fun i =>
      max_le (by linarith [hL'.1 i]) (hb'.1 i)
    have hstrict : max (L - π i0) 0 < b' i0 := by
      rw [max_eq_left (by linarith)]
      linarith [hL'.1 i0]
    have : ∑ i, max (L - π i) 0 < ∑ i, b' i :=
      Finset.sum_lt_sum (fun i _ => hge i) ⟨i0, Finset.mem_univ _, hstrict⟩
    have h1 : ∑ i, max (L - π i) 0 = α * I.budget := hL
    linarith [hb'.2]
