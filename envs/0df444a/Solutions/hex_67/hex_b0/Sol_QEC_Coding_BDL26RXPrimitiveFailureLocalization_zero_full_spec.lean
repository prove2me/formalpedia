-- Prove2me | solution 1 for QEC.Coding.BDL26RXPrimitiveFailureLocalization.zero_full_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:43:17.266092+00:00
-- url     : https://prove2.me/submissions/4d1758a3-7304-4b7c-9135-e0a7352f2517

import Definitions.hex_85.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXPhysicalCoordinateTrace_Semantics
import Definitions.hex_f3.hex_6c.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXPrimitiveFailureLocalization
import Theorems.hex_c3.hex_e2.Thm_QEC_Coding_BDL26BoundaryTailInvariance_physical_potential_spec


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
namespace QEC.Coding.BDL26RXPrimitiveFailureLocalization
theorem _root_.solution (S : OddScale) (N : Nat) (u : XSyndromeDomain S N)
    (q : Physical S (N+2)) (a : LevelIndex N)
    (hz : (BDL26BoundaryTailInvariance.snapshot S N u q a).word=0) :
    (SuffixData S N).family.coboundary0 (TopIndex N) (zeroFullPotential S N u q a hz)=
      BDL26LogicalDefectProtection.deltaX S N u q :=
  BDL26BoundaryTailInvariance.physical_potential_spec S N u q a 0
    (zero_boundary S N u q a hz)
end QEC.Coding.BDL26RXPrimitiveFailureLocalization
