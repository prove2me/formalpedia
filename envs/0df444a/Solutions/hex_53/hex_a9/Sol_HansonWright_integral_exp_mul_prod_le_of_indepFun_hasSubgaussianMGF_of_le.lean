-- Prove2me | solution 1 for HansonWright.integral_exp_mul_prod_le_of_indepFun_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:31.585154+00:00
-- url     : https://prove2.me/submissions/e8f06e59-09f5-4d72-b27d-a5b05245f844

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_e3.hex_95.Thm_HansonWright_hasSubgaussianMGF_id_map
import Theorems.hex_ec.hex_64.Thm_HansonWright_integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (h_indep : X ⟂ᵢ[μ] Y)
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ)
    (hY : HasSubgaussianMGF Y cY μ) {C0 θ : ℝ}
    (hC0 : 0 < C0) (hcX : (cX : ℝ) ≤ C0) (hcY : (cY : ℝ) ≤ C0)
    (hθ_half : (C0 * θ ^ 2 / 2) * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * X ω * Y ω) ∂μ ≤ exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := by
  let φ : Ω → ℝ × ℝ := fun ω => (Y ω, X ω)
  let g : ℝ × ℝ → ℝ := fun p => exp (θ * p.2 * p.1)
  have hφ : AEMeasurable φ μ :=
    (hY.aestronglyMeasurable.prodMk hX.aestronglyMeasurable).aemeasurable
  have hg : AEStronglyMeasurable g (μ.map φ) := by
    dsimp [g]
    fun_prop
  haveI : IsProbabilityMeasure (μ.map X) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hX.aemeasurable
  haveI : IsProbabilityMeasure (μ.map Y) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hY.aemeasurable
  have hmap_eq :
      μ.map φ = (μ.map Y).prod (μ.map X) := by
    simpa [φ] using (h_indep.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable)
  have hprod_bound :
      ∫ p : ℝ × ℝ, g p ∂((μ.map Y).prod (μ.map X)) ≤
        exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) :=
    integral_exp_mul_snd_fst_prod_le_of_hasSubgaussianMGF_of_le
      (νX := μ.map X) (νY := μ.map Y)
      (hasSubgaussianMGF_id_map hX) (hasSubgaussianMGF_id_map hY)
      hC0 hcX hcY hθ_half
  calc
    ∫ ω, exp (θ * X ω * Y ω) ∂μ
        = ∫ p : ℝ × ℝ, g p ∂(μ.map φ) := by
          rw [integral_map hφ hg]
    _ = ∫ p : ℝ × ℝ, g p ∂((μ.map Y).prod (μ.map X)) := by rw [hmap_eq]
    _ ≤ exp (exp 1 ^ 2 * C0 ^ 2 * θ ^ 2) := hprod_bound
end HansonWright
