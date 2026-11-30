-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_twistedAverageAtScale_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:25.115138+00:00
-- url     : https://prove2.me/submissions/1be9cc07-55c5-4238-8ae2-e2bf06d3309e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi0 phi1 : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (s : ℝ) (hs : s ≠ 0) :
    twistedAverageAtScale s (fun u => phi0 u - phi1 u) (fun i x => f i x) =
      twistedAverageAtScale s (fun u => phi0 u) (fun i x => f i x) -
        twistedAverageAtScale s (fun u => phi1 u) (fun i x => f i x) := by
  funext x
  let P : ℝ → ℝ := fun q => ∏ i,
    f i (x + q • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let B : ℝ := ∏ i, ‖(f i).toBoundedContinuousFunction‖
  have hPcont : Continuous P := by
    dsimp [P]
    fun_prop
  have hPbound : ∀ q : ℝ, ‖P q‖ ≤ B := by
    intro q
    rw [show ‖P q‖ = ∏ i, ‖f i (x + q • WithLp.toLp 2 (Pi.single i (1 : ℝ)))‖ by
      simp [P, norm_prod]]
    apply Finset.prod_le_prod
    · intro i hi
      exact norm_nonneg _
    · intro i hi
      exact BoundedContinuousFunction.norm_coe_le_norm
        (f i).toBoundedContinuousFunction _
  have hscaled0 : Integrable (fun q : ℝ => s⁻¹ * phi0 (s⁻¹ * q)) := by
    convert (phi0.integrable.comp_mul_left' (inv_ne_zero hs)).const_mul s⁻¹ using 1
  have hscaled1 : Integrable (fun q : ℝ => s⁻¹ * phi1 (s⁻¹ * q)) := by
    convert (phi1.integrable.comp_mul_left' (inv_ne_zero hs)).const_mul s⁻¹ using 1
  have hI0 : Integrable (fun q : ℝ =>
      (s⁻¹ * phi0 (s⁻¹ * q)) * P q) :=
    hscaled0.mul_bdd hPcont.aestronglyMeasurable (ae_of_all _ hPbound)
  have hI1 : Integrable (fun q : ℝ =>
      (s⁻¹ * phi1 (s⁻¹ * q)) * P q) :=
    hscaled1.mul_bdd hPcont.aestronglyMeasurable (ae_of_all _ hPbound)
  unfold twistedAverageAtScale
  unfold aux_twistedAverageAtScale aux_twistedAverage
  change (∫ q : ℝ, s⁻¹ * (phi0 (s⁻¹ * q) - phi1 (s⁻¹ * q)) * P q) = _
  calc
    (∫ q : ℝ, s⁻¹ * (phi0 (s⁻¹ * q) - phi1 (s⁻¹ * q)) * P q) =
      ∫ q : ℝ, ((s⁻¹ * phi0 (s⁻¹ * q)) * P q -
        (s⁻¹ * phi1 (s⁻¹ * q)) * P q) := by
        apply integral_congr_ae
        filter_upwards [] with q
        ring
    _ = _ := integral_sub hI0 hI1
end Auto
