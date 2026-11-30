-- Prove2me | solution 1 for Auto.aux_planeRescale_fourierPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:28.003898+00:00
-- url     : https://prove2.me/submissions/5f93fa5e-3658-4052-82c0-147cffbb9cfc

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (t : ℝ) (ht : 0 < t)
    (Psi : RealPlane → ℝ) (xi : RealPlane) :
    aux_fourierPlane (aux_planeRescale t Psi) xi =
      aux_fourierPlane Psi (t • xi) := by
  unfold aux_fourierPlane
  let g : RealPlane → ℂ := fun q => (Psi q : ℂ) * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (q.1 * (t • xi).1 + q.2 * (t • xi).2)))
  calc
    (∫ v : RealPlane, (aux_planeRescale t Psi v : ℂ) * Complex.exp
        (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * xi.1 + v.2 * xi.2)))) =
        ∫ v : RealPlane, (t⁻¹ ^ 2 : ℂ) * g (t⁻¹ • v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      dsimp [aux_planeRescale, g]
      have hsmul : t⁻¹ • v = (t⁻¹ * v.1, t⁻¹ * v.2) := by rfl
      have hphase : Complex.exp
          (-((2 : ℂ) * Real.pi * Complex.I *
            (((t⁻¹ * v.1 : ℝ) : ℂ) * ((t * xi.1 : ℝ) : ℂ) +
              ((t⁻¹ * v.2 : ℝ) : ℂ) * ((t * xi.2 : ℝ) : ℂ)))) =
          Complex.exp (-((2 : ℂ) * Real.pi * Complex.I *
            (v.1 * xi.1 + v.2 * xi.2))) := by
        congr 1
        push_cast
        field_simp [ne_of_gt ht]
      rw [hsmul, hphase]
      push_cast
      ring
    _ = (t⁻¹ ^ 2 : ℂ) * ∫ v : RealPlane, g (t⁻¹ • v) := by
      rw [integral_const_mul]
    _ = (t⁻¹ ^ 2 : ℂ) * (t ^ Module.finrank ℝ RealPlane • ∫ q : RealPlane, g q) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg (μ := volume) g ht.le]
    _ = ∫ q : RealPlane, g q := by
      norm_num
      field_simp [ne_of_gt ht]
    _ = aux_fourierPlane Psi (t • xi) := by rfl
end Auto
