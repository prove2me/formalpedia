-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.ValuationInjectivePi.tensor_pi_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:43:34.450395+00:00
-- url     : https://prove2.me/submissions/4e203bb5-a71e-4009-9031-aa546f418480

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_4c.hex_d4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatDesc
import Definitions.hex_d8.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfFlat
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.ValuationInjectivePi
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [Algebra R R']
namespace PositivityTheory.HtPt.Htat.ValuationInjectivePi
theorem _root_.solution {T Q : Type} [Fintype T] [DecidableEq T] [AddCommGroup Q] [Module R Q]
    (y : R' ⊗[R] (T → Q)) (h : ∀ t, (LinearMap.proj t : (T → Q) →ₗ[R] Q).lTensor R' y = 0) : y = 0 := by
  have key : ∀ (y : R' ⊗[R] (T → Q)) (t : T),
      TensorProduct.piRight R R' R' (fun _ : T => Q) y t =
        (LinearMap.proj t : (T → Q) →ₗ[R] Q).lTensor R' y := by
    intro y t
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r f => simp [TensorProduct.piRight_apply]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  apply (TensorProduct.piRight R R' R' (fun _ : T => Q)).injective
  rw [map_zero]
  funext t
  rw [key, h]
  rfl
end PositivityTheory.HtPt.Htat.ValuationInjectivePi
