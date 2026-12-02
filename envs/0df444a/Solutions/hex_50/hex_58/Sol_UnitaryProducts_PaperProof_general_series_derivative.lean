-- Prove2me | solution 1 for UnitaryProducts.PaperProof.general_series_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:24.644515+00:00
-- url     : https://prove2.me/submissions/c28a3c32-1bd5-4fb3-81be-1c7c1184cc4c

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
public import Theorems.hex_d0.hex_94.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivWithinAt_comp
public import Theorems.hex_b0.hex_e4.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm_derivative
public import Theorems.hex_c1.hex_d8.Thm_UnitaryProducts_Corrector_hasDerivWithinAt_complex_clm_apply
public import Theorems.hex_11.hex_ce.Thm_UnitaryProducts_Corrector_hasDerivWithinAt_complex_clm_comp
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_bc.hex_06.Thm_UnitaryProducts_tsum_apply_of_summable
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄} {S : Set ℝ} {s : ℝ}
    (hΩ : HasDerivWithinAt Ω Ωd S s) (hD : HasDerivWithinAt D Dd S s)
    (ha : ‖adL (Ω s)‖ < 2 * π) :
    HasDerivWithinAt (fun t ↦ commutatorSeries c (Ω t) (D t))
      (commutatorSeries c (Ω s) Dd + ∑' n, (c n : ℂ) •
        (∑ k ∈ Finset.range n, (adL (Ω s) ^ k)
          (adL Ωd ((adL (Ω s) ^ (n - 1 - k)) (D s))))) S s := by
  have hA := hasDerivWithinAt_complex_clm_comp (E := 𝕄) (F := 𝕄 →L[ℂ] 𝕄) (adLCLM d) hΩ
  change HasDerivWithinAt (fun t ↦ adL (Ω t)) (adL Ωd) S s at hA
  have hd := hasDerivWithinAt_complex_clm_apply (E := 𝕄) (F := 𝕄)
    (hc.hasDerivWithinAt_comp hA ha) hD
  have hs := (hc.summable_norm_derivative (b := adL Ωd) le_rfl ha).of_norm
  rw [tsum_apply_of_summable hs] at hd
  simp only [ContinuousLinearMap.smul_apply] at hd
  simp_rw [cubicPowDerivative_outer_sum] at hd
  simpa only [commutatorSeries, add_comm] using hd
end UnitaryProducts.PaperProof
