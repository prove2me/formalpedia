-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.bt_hopf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:30:58.109159+00:00
-- url     : https://prove2.me/submissions/ee22a1cf-a9ee-4de9-b83e-c6a6ac878e3d

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_d8.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfFlat
import Definitions.hex_02.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrderStatement
import Definitions.hex_a5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrimeStatement
import Definitions.hex_87.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfDesc
import Definitions.hex_d4.hex_bd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfTop
import Definitions.hex_f9.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfSub
import Definitions.hex_60.hex_51.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
import Theorems.hex_b3.hex_05.Thm_PositivityTheory_HtPt_Htat_HopfOrderTop_btOrder_top_isHopfOrder
import Theorems.hex_25.hex_2c.Thm_GlobalTheory_CompanionTheory_Relay_regular_at_base_change
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_exists_base_change_group
import Theorems.hex_4b.hex_93.Thm_GlobalTheory_T_exists_henselian_flat_over_prime
import Theorems.hex_8f.hex_f5.Thm_GlobalTheory_T_regular_at_base_change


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
namespace PositivityTheory.HtPt.Htat
theorem _root_.solution (hHenselian : type_of% @GlobalTheory.T.exists_henselian_flat_over_prime) (hBaseChange : type_of% @GlobalTheory.T.exists_base_change_group) (hRegular : type_of% @GlobalTheory.T.regular_at_base_change) : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T), IsHopfOrder (Γ.btOrder ⊤) :=
  @PositivityTheory.HtPt.Htat.HopfOrderTop.btOrder_top_isHopfOrder hHenselian hBaseChange hRegular
end PositivityTheory.HtPt.Htat
