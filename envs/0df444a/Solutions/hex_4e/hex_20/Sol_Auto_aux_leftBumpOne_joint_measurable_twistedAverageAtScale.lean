-- Prove2me | solution 1 for Auto.aux_leftBumpOne_joint_measurable_twistedAverageAtScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:22.403889+00:00
-- url     : https://prove2.me/submissions/c299f427-d7ca-4b07-a71a-b93e6b1bf365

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
    (psi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (α : ℝ) :
    StronglyMeasurable (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
      twistedAverageAtScale (α * tx.1) (fun u ↦ psi u) (fun i y ↦ f i y) tx.2) := by
  let F : ((ℝ × EuclideanSpace ℝ (Fin n)) × ℝ) → ℝ := fun z ↦
    (α * z.1.1)⁻¹ * psi ((α * z.1.1)⁻¹ * z.2) *
      ∏ i, f i (z.1.2 + z.2 • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hF : Measurable F := by
    dsimp [F]
    fun_prop
  have hInt : StronglyMeasurable (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∫ s : ℝ, F (tx, s) ∂(volume : Measure ℝ)) :=
    hF.stronglyMeasurable.integral_prod_right' (ν := volume)
  simpa only [F, aux_twistedAverageAtScale, aux_twistedAverage] using hInt
end Auto
