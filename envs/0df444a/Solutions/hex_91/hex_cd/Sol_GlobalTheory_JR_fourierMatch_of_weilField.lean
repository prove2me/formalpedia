-- Prove2me | solution 1 for GlobalTheory.JR.fourierMatch_of_weilField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:11:52.864654+00:00
-- url     : https://prove2.me/submissions/687469e1-de35-431b-bc27-7e502b7b78ee

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_6b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchOfWeilRepresentationStatement
import Definitions.hex_4a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRepresentationEtaleOfQuadraticFieldStatement
import Definitions.hex_7f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleOrbitalFourierRankOneTransferStatement
import Definitions.hex_21.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilConstantStandardHermitianEqOneStatement
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchingOfWeilField
import Theorems.hex_ae.hex_5f.Thm_GlobalTheory_T_etaleOrbitalFourier_rankOne_transfer
import Theorems.hex_35.hex_07.Thm_GlobalTheory_T_jacquetRallisFourierMatch_of_weilRepresentation
import Theorems.hex_c6.hex_04.Thm_GlobalTheory_T_weilConstantStandardHermitian_eq_one
import Theorems.hex_7f.hex_a8.Thm_GlobalTheory_T_weilRepresentationEtale_of_quadraticField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR
namespace GlobalTheory.JR
theorem _root_.solution : WeilField → ∀ r, FourierMatch r := fun h =>
  GlobalTheory.T.jacquetRallisFourierMatch_of_weilRepresentation (GlobalTheory.T.weilRepresentationEtale_of_quadraticField h) GlobalTheory.T.etaleOrbitalFourier_rankOne_transfer GlobalTheory.T.weilConstantStandardHermitian_eq_one
end GlobalTheory.JR
