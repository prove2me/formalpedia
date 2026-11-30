-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.bt_flat_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:46:17.762976+00:00
-- url     : https://prove2.me/submissions/309d3123-7928-40a9-89d4-0ea70b0b6454

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_4c.hex_d4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatDesc
import Definitions.hex_d8.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfFlat
import Theorems.hex_c0.hex_c4.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_btOrder_flat_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
namespace PositivityTheory.HtPt.Htat
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → Module.Flat R R' → Γ'.btOrder ⊤ = extOrder (algebraMap R R') (Γ.btOrder ⊤) :=
  @PositivityTheory.HtPt.Htat.ValuationInjectivePi.btOrder_flat_baseChange
end PositivityTheory.HtPt.Htat
