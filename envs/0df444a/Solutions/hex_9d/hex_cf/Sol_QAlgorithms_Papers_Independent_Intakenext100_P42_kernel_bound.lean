-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P42.kernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:08:31.436419+00:00
-- url     : https://prove2.me/submissions/92352759-7112-4054-8a97-e0aa28eaa3ba

import Definitions.hex_2e.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P42
import Mathlib.Tactic

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder ENNReal Topology

namespace QAlgorithms.Papers.Independent.Intakenext100.P42

open QAlgorithms QAlgorithms.Entanglement

open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

open QAlgorithms.Papers.Independent.Information100.P04 (copies)

open QAlgorithms.Papers.Independent.Bridge50.P49 (groupedProduct)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Lemma, PDF p.13, Eqs.(27)–(30): zero weights and the diagonal use their defined limits. -/
theorem _root_.solution (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ kernelG p q ∧ kernelG p q ≤ 1  := by
  have main : ∀ p q : ℝ, 0 < p → p < q →
      0 ≤ Real.sqrt (p*q) * Real.log (q/p) / (q-p) ∧ Real.sqrt (p*q) * Real.log (q/p) / (q-p) ≤ 1 := by
    intro p q hp0 hpq
    have hq0 : 0 < q := hp0.trans hpq
    have h1 : 1 < q/p := by rw [lt_div_iff₀ hp0]; linarith
    have hl : 0 ≤ Real.log (q/p) := (Real.log_pos h1).le
    refine ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    set t := Real.sqrt (q/p) with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht2 : t^2 = q/p := Real.sq_sqrt (by positivity)
    have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.mpr h1.le
    have hq : q = p * t^2 := by rw [ht2]; field_simp
    have hlog : Real.log (q/p) = 2 * Real.log t := by rw [← ht2, Real.log_pow]; norm_num
    have hsq : Real.sqrt (p*q) = p * t := by
      have : p * q = (p*t)^2 := by rw [hq]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    have key : Real.log t ≤ (t - t⁻¹)/2 := by
      have := Real.self_le_sinh_iff.mpr (Real.log_nonneg ht1)
      rwa [Real.sinh_log ht0] at this
    rw [hsq, hlog]
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * (p*t) by positivity)
    have e : 2 * (p*t) * ((t - t⁻¹)/2) = p * t^2 - p := by field_simp
    rw [e, ← hq] at this
    linarith
  unfold kernelG
  split_ifs with h0 he
  · norm_num
  · norm_num
  have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h => h0 (Or.inl h.symm))
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 (fun h => h0 (Or.inr h.symm))
  rcases lt_or_gt_of_ne he with h | h
  · exact main p q hp0 h
  · have := main q p hq0 h
    have e : Real.sqrt (p*q) * Real.log (q/p) / (q-p) = Real.sqrt (q*p) * Real.log (p/q) / (p-q) := by
      have l : Real.log (q/p) = - Real.log (p/q) := by rw [← Real.log_inv, inv_div]
      rw [l, mul_comm p q, show q - p = -(p-q) by ring, mul_neg, neg_div_neg_eq]
    rwa [e]


end QAlgorithms.Papers.Independent.Intakenext100.P42

end

