-- Prove2me | solution 1 for Auto.aux_planeRescale_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:15:33.635989+00:00
-- url     : https://prove2.me/submissions/a0d354b2-b4a1-45e2-be56-9547ec627206

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_e7.hex_ab.Thm_Auto_aux_WContinuousLinearEquiv_apply
public import Theorems.hex_da.hex_09.Thm_Auto_aux_scaledBracketBumpReal_simul_rescale


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (Psi : WhitneyKernelData) {t : ℝ} (ht : 0 < t)
    (v : RealPlane) :
    |aux_planeRescale t Psi.kernel v| ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).2) := by
  have hW (u : Fin 2) : W u (t⁻¹ • v) = t⁻¹ • W u v := by
    rw [← aux_WContinuousLinearEquiv_apply, ← aux_WContinuousLinearEquiv_apply]
    exact (aux_WContinuousLinearEquiv u).map_smul _ _
  have hbracket (x : ℝ) :
      scaledBracketBumpReal (3 / 2 : ℝ) 1 (t⁻¹ * x) =
        t * scaledBracketBumpReal (3 / 2 : ℝ) t x := by
    have h := Auto.aux_scaledBracketBumpReal_simul_rescale
      (3 / 2 : ℝ) t 1 (t⁻¹ * x) ht
    convert h.symm using 1
    field_simp [ne_of_gt ht]
  have hscale : (t⁻¹ * v.1, t⁻¹ * v.2) = t⁻¹ • v := by rfl
  have hbase := Psi.decay (t⁻¹ • v)
  simp_rw [hW] at hbase
  have hcoord0 (u : Fin 2) : (t⁻¹ • W u v).1 = t⁻¹ * (W u v).1 := by rfl
  have hcoord1 (u : Fin 2) : (t⁻¹ • W u v).2 = t⁻¹ * (W u v).2 := by rfl
  simp_rw [hcoord0, hcoord1, hbracket] at hbase
  change |t⁻¹ ^ 2 * Psi.kernel (t⁻¹ * v.1, t⁻¹ * v.2)| ≤ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [hscale]
  calc
    t⁻¹ ^ 2 * |Psi.kernel (t⁻¹ • v)| ≤
        t⁻¹ ^ 2 *
          ∑ u : Fin 2,
            (t * scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).1)) *
              (t * scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).2)) :=
      mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
    _ = ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      field_simp [ne_of_gt ht]
end Auto
