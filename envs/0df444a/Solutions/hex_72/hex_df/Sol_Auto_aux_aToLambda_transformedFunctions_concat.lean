-- Prove2me | solution 1 for Auto.aux_aToLambda.transformedFunctions_concat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:34:52.278398+00:00
-- url     : https://prove2.me/submissions/bfab1b16-96de-48fc-8183-19a94f86e1a8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_2b.hex_9a.Thm_Auto_aux_aToLambda_coordinate_concat_eq_neg_add_single

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (i : Fin (d + 1)) (r : ℝ) (x : RealVector (d + 1)) :
    transformedFunctions f i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) =
      f i (WithLp.toLp 2 (-x + (r + coordinateSum x) • Pi.single i (1 : ℝ))) := by
  change f i (coordinateToEuclidean d i
    (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x))) = _
  change f i (WithLp.toLp 2 (coordinate d i
    (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)))) = _
  rw [coordinate_concat_eq_neg_add_single]
end Auto.aux_aToLambda
