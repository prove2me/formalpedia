-- Prove2me | solution 1 for UnionShapley.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:14:33.574526+00:00
-- url     : https://prove2.me/submissions/20d56293-cb82-4213-9d3d-b698cbc61868

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Lemma 27. -/
theorem _root_.solution (φ : GroupValue) (p : ℕ → ℕ → ℝ)
    (hp : AdmissibleWeights p) (hrep : RepresentsSynergyWeights φ p)
    (heff : SingletonEfficiency φ) :
    ∀ t, 1 ≤ t → p t 1 = 1 / (t : ℝ) := by
  intro t ht
  let N : Finset ℕ := Finset.range t
  have hNcard : N.card = t := Finset.card_range t
  have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
  have hdiv : ∀ T ∈ N.powerset, dividend (unanimity N) T = if T = N then 1 else 0 := by
    intro T hTN
    rw [Finset.mem_powerset] at hTN
    unfold dividend unanimity
    dsimp only
    split_ifs with hEq
    · subst hEq
      rw [Finset.sum_eq_single N]
      · simp [hNne]
      · intro U hU hUN
        have hnot : ¬ N ⊆ U := fun hNU => hUN (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) hNU)
        simp [hnot]
      · intro hNmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hNmem
    · refine Finset.sum_eq_zero fun U hU => ?_
      have hnot : ¬ N ⊆ U := fun hNU => hEq (Finset.Subset.antisymm hTN (hNU.trans (Finset.mem_powerset.mp hU)))
      simp [hnot]
  have heffN := heff N (unanimity N)
  have hvN : unanimity N N = 1 := by simp [unanimity, hNne]
  rw [hvN] at heffN
  have hphi : ∀ i ∈ N, φ N (unanimity N) {i} = p t 1 := by
    intro i hi
    rw [hrep N (unanimity N) {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)]
    rw [Finset.sum_eq_single N]
    · rw [hdiv N (Finset.mem_powerset.mpr Finset.Subset.rfl)]
      simp [hNcard]
    · intro T hT hTN
      rw [Finset.mem_filter] at hT
      rw [hdiv T hT.1, if_neg hTN, mul_zero]
    · intro hNmem
      exfalso
      apply hNmem
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.rfl, Finset.singleton_subset_iff.mpr hi⟩
  have hsum : ∑ i ∈ N, φ N (unanimity N) {i} = (t : ℝ) * p t 1 := by
    rw [Finset.sum_congr rfl hphi, Finset.sum_const, nsmul_eq_mul, hNcard]
  rw [hsum] at heffN
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ht0]
  linarith

end UnionShapley

