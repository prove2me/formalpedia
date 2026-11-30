-- Prove2me | solution 1 for PositivityTheory.Xgp.gram_grad.inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:31.064576+00:00
-- url     : https://prove2.me/submissions/d6045370-9a31-46b2-986a-1af5345bda30

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
import Definitions.hex_04.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramGrad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad
namespace PositivityTheory.Xgp.gram_grad
theorem _root_.solution {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℝ) (ha : 0 < a) (hH : H.PosDef)
    (h : (H - (a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef) (p q : Fin k) : ‖H⁻¹ p q‖ ≤ 1 / a := by
  set w : Fin k → ℂ := fun i => H⁻¹ i q with hw
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have h1 : H *ᵥ w = Pi.single q 1 := by
    ext i
    have := congrFun (congrFun (Matrix.mul_nonsing_inv H hu) i) q
    rw [Matrix.mul_apply] at this
    simp only [mulVec, dotProduct, hw, this, Matrix.one_apply, Pi.single_apply]
  have h2 := h.re_dotProduct_nonneg w
  rw [sub_mulVec, h1, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_single] at h2
  have h3 : star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h3, smul_eq_mul, ← Complex.ofReal_mul] at h2
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re, mul_one, Pi.star_apply] at h2
  have h4 : (star (w q)).re ≤ ‖w q‖ := by
    have := Complex.re_le_norm (star (w q))
    rwa [norm_star] at this
  have h5 : ∀ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h6 : a * ‖w q‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have hq : 0 < ‖w q‖ := by
      by_contra h0
      have : ‖w q‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [this] at hc
      linarith
    nlinarith [h5 q, mul_le_mul_of_nonneg_left (h5 q) ha.le]
  have h7 : (a * ‖w p‖) ^ 2 ≤ 1 := by
    have e1 := mul_le_mul_of_nonneg_left (h5 p) ha.le
    have e2 : a * ‖w p‖ ^ 2 ≤ ‖w q‖ := by linarith
    have e3 := mul_le_mul_of_nonneg_left e2 ha.le
    nlinarith
  have h8 : a * ‖w p‖ ≤ 1 := by
    nlinarith [mul_nonneg ha.le (norm_nonneg (w p))]
  rw [le_div_iff₀ ha]
  show ‖w p‖ * a ≤ 1
  linarith
end PositivityTheory.Xgp.gram_grad
