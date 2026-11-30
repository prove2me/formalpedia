-- Prove2me | solution 1 for QEC.Coding.BDL26RXPrimitiveFailureLocalization.actual_X_dressed_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T11:01:16.549627+00:00
-- url     : https://prove2.me/submissions/5590855e-fcfe-4ccd-a804-91ba876c7d88

import Definitions.hex_85.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXPhysicalCoordinateTrace_Semantics
import Definitions.hex_f3.hex_6c.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXPrimitiveFailureLocalization
import Theorems.hex_6d.hex_59.Thm_QEC_Coding_BDL26ActualFailureReadout_actual_X_dressed_Z
import Theorems.hex_06.hex_be.Thm_QEC_Coding_BDL26BoundaryTailInvariance_actual_X_dressed_Z
import Theorems.hex_b1.hex_21.Thm_QEC_Coding_BDL26FirstZeroEmptySuffix_actual_X_dressed_Z
import Theorems.hex_8f.hex_76.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_actual_X_dressed_Z
import Theorems.hex_31.hex_a6.Thm_QEC_Coding_BDL26FirstZeroQVertexTower_actual_X_dressed_Z
import Theorems.hex_f9.hex_5d.Thm_QEC_Coding_BDL26HigherRXFaceTower_actual_X_dressed_Z
import Theorems.hex_30.hex_ac.Thm_QEC_Coding_BDL26LocalSearchFailureReduction_actual_X_dressed_Z
import Theorems.hex_0b.hex_b6.Thm_QEC_Coding_BDL26RXFaceEdgeTower_actual_X_dressed_Z
import Theorems.hex_e7.hex_99.Thm_QEC_Coding_BDL26RZLocalEdgeTower_actual_X_dressed_Z


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXPrimitiveFailureLocalization
open MultiscaleDecoder PauliSymplectic BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26CSSHamiltonian BDL26ActualFailureReadout
open BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26LocalizedHistoryErrorDescent BDL26RZMap1CoordinateBridge
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26OwnerIncidenceMasks
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder BDL26RXPhysicalCoordinateTrace
open scoped Classical BigOperators
open QEC.Semantics BDL26PairedDecoderPhase
namespace QEC.Coding.BDL26RXPrimitiveFailureLocalization
theorem _root_.solution (S : OddScale) (N : Nat) (s : Visible S N)
    (q : Physical S (N+2)) (hs : firstReadout S N s.1=0)
    (hSafe : (parse S N q).safe=true) :
    (BDL26CSSDaviesLocality.coupling S (N+2) q .x*BDL26PairedDecoderChannel.dressedZ S N-
      BDL26PairedDecoderChannel.dressedZ S N*BDL26CSSDaviesLocality.coupling S (N+2) q .x)*
      atom S N s=0 :=
  BDL26LocalSearchFailureReduction.actual_X_dressed_Z S N s q hs (safe_search S N s.1 q hs hSafe)
end QEC.Coding.BDL26RXPrimitiveFailureLocalization
