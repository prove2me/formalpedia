-- Prove2me | solution 1 for SYK.MatrixAnalysis.contDiff_traceExp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:26.822224+00:00
-- url     : https://prove2.me/submissions/94a07e6c-5ec6-47e5-a7c1-c1fb64356d2a

module
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
attribute [local instance] SYK.MatrixAnalysis.realNormedSpace
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
attribute [local instance] SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_88
attribute [local instance] SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_91
attribute [local instance] SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_94
namespace SYK.MatrixAnalysis
theorem _root_.solution :
    ContDiff ℝ ⊤ (traceExp : Matrix n n 𝕜 → 𝕜) := by
  have hexp : ContDiff ℝ ⊤ (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := 𝕜) x).restrictScalars.contDiffAt
  have htrace : ContDiff ℝ ⊤ (Matrix.trace : Matrix n n 𝕜 → 𝕜) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    let L : Matrix n n 𝕜 →L[𝕜] 𝕜 := (Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap
    exact (L.analyticAt x).restrictScalars.contDiffAt
  have hNS : (NormedAlgebra.toNormedSpace 𝕜 : NormedSpace ℝ 𝕜) =
      RCLike.toInnerProductSpaceReal.toNormedSpace := by
    ext a b
    rfl
  have hsmooth : @ContDiff ℝ _ (Matrix n n 𝕜) _ _ 𝕜 _
      (NormedAlgebra.toNormedSpace 𝕜) ⊤ traceExp := by
    change @ContDiff ℝ _ (Matrix n n 𝕜) _ _ 𝕜 _
      (NormedAlgebra.toNormedSpace 𝕜) ⊤ (fun A : Matrix n n 𝕜 =>
        (Fintype.card n : 𝕜)⁻¹ * Matrix.trace (NormedSpace.exp A))
    exact contDiff_const.mul (htrace.comp hexp)
  exact hNS ▸ hsmooth
end SYK.MatrixAnalysis
