-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_exp_mul_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:26:25.009121+00:00
-- url     : https://prove2.me/submissions/b86d40d1-d44c-44bd-b1a1-929cf7bbe0c1

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_9a.hex_88.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_apolar
import Theorems.hex_33.hex_bf.Thm_GlobalTheory_GaussGauge_apolar_quad_mul
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_GaussGauge_taylor_quad
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_28.hex_af.Thm_GlobalTheory_taylorDir_eq_taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero



set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
variable {σ : Type*} [Fintype σ] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution (P : MvPolynomial σ ℂ) (β : σ → σ → ℂ)
    (hP : ∑ s, ∑ t, β s t • MvPolynomial.pderiv s (MvPolynomial.pderiv t P) = 0)
    (u : σ → W) {B G : W → ℂ} (hBa : AnalyticAt ℂ B 0)
    (hB : ∀ z : σ → ℂ, B (∑ i, z i • u i) = ∑ s, ∑ t, β s t * z s * z t)
    (hG : AnalyticAt ℂ G 0) :
    polyDeriv P u (fun w => Complex.exp (B w) * G w) 0 = polyDeriv P u G 0 := by
  classical
  have hd : AnalyticAt ℂ (dslope Complex.exp 0) (B 0) := by
    have : Differentiable ℂ (dslope Complex.exp 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2
        Complex.differentiable_exp.differentiableOn)
    exact this.analyticAt _
  have hH : AnalyticAt ℂ (fun w => dslope Complex.exp 0 (B w) * G w) 0 := (hd.comp hBa).mul hG
  have h1 : (fun w => Complex.exp (B w) * G w) =
      G + B * fun w => dslope Complex.exp 0 (B w) * G w := by
    funext w
    have := sub_smul_dslope Complex.exp 0 (B w)
    simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at this
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination (-G w) * this
  have hT : taylorDir u B = ∑ s, ∑ t, β s t • (MvPowerSeries.X t * MvPowerSeries.X s) := by
    rw [taylorDir_eq_taylor u hBa, ← taylor_quad]
    simp only [hB]
  rw [h1, polyDeriv_eq_apolar, polyDeriv_eq_apolar, taylorDir_add u hG (hBa.mul hH),
    taylorDir_mul u hBa hH, map_add, hT, apolar_quad_mul P β hP, add_zero]
end GlobalTheory.GaussGauge
