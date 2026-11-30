-- Prove2me | solution 1 for QEC.Coding.BDL26BoundaryTailInvariance.paired_X_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T08:26:15.354169+00:00
-- url     : https://prove2.me/submissions/86bb646d-4ac8-4406-a6bf-e48cb7e24ba1

import Definitions.hex_41.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_ActualFailureReadout
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
import Theorems.hex_69.hex_3c.Thm_QEC_Coding_BDL26BoundaryTailInvariance_physical_chiX_zero
import Theorems.hex_d6.hex_5b.Thm_QEC_Coding_BDL26ActualFailureReadout_paired_X_bit


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BoundaryTailInvariance
open MultiscaleDecoder BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26TannerLocalRegularity
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26LocalizedHistoryErrorDescent BDL26RZMap1CoordinateBridge
open BDL26CSSHamiltonian BDL26ActualFailureReadout
open BDL26TransposedStoppedDecoder PauliSymplectic
open scoped Classical
open QEC.Semantics BDL26PairedDecoderPhase
namespace QEC.Coding.BDL26BoundaryTailInvariance
theorem _root_.solution (S : OddScale) (n : Nat) (s : Visible S n) (q : Physical S (n+2))
    (a : LevelIndex n) (p : V S n a)
    (hp : (SuffixData S n).family.coboundary0 a p=(snapshot S n s.1 q a).word) :
    BDL26LogicalDefectProtection.dX S n s (CSSDaviesLocality.singlePauli q .x)=0 := by
  rw [paired_X_bit]
  exact physical_chiX_zero S n s.1 q a p hp
end QEC.Coding.BDL26BoundaryTailInvariance
