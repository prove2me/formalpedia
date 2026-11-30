-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_whitney_lift_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:39.416128+00:00
-- url     : https://prove2.me/submissions/53b81dc7-7121-47c8-8725-b93ed520deff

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
theorem _root_.solution
    (M : RealPlane → ℝ)
    (hquad : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * M v) :
    ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ u : RealVector 1 × RealVector 1,
        g (u.1 0) * g (u.2 0) * aux_liftPlaneKernel M u := by
  intro g hg
  let e1 : RealVector 1 ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  let e : (RealVector 1 × RealVector 1) ≃ᵐ RealPlane := e1.prodCongr e1
  have he1 : MeasurePreserving e1 volume volume := by
    simpa [e1] using volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have he : MeasurePreserving e volume volume := by
    change MeasurePreserving (Prod.map e1 e1) volume volume
    simpa only [Measure.volume_eq_prod] using he1.prod he1
  let G : RealPlane → ℝ := fun v => g v.1 * g v.2 * M v
  calc
    0 ≤ ∫ v : RealPlane, G v := by simpa [G] using hquad g hg
    _ = ∫ u : RealVector 1 × RealVector 1, G (e u) := (he.integral_comp' G).symm
    _ = ∫ u : RealVector 1 × RealVector 1,
        g (u.1 0) * g (u.2 0) * aux_liftPlaneKernel M u := by
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp [G, e, e1, aux_liftPlaneKernel]
      rfl
end Auto
