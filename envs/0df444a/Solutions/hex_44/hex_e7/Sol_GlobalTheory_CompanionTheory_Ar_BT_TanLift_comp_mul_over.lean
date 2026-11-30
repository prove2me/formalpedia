-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TanLift.comp_mul_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:29:23.991042+00:00
-- url     : https://prove2.me/submissions/4c2e68f5-1d24-4e84-910f-544222259aa5

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_ef.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TanLift
namespace GlobalTheory.CompanionTheory.Ar.BT.TanLift
theorem _root_.solution {S : Scheme.{0}} {X Y M : Over S} [GrpObj M] (u : Y ⟶ X) (a b : X ⟶ M) :
    u ≫ (a * b) = (u ≫ a) * (u ≫ b) := by
  exact MonObj.comp_mul u a b
end GlobalTheory.CompanionTheory.Ar.BT.TanLift
