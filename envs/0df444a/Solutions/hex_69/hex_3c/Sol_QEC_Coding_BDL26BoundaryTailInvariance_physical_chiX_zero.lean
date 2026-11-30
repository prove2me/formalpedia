-- Prove2me | solution 1 for QEC.Coding.BDL26BoundaryTailInvariance.physical_chiX_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T08:12:35.928473+00:00
-- url     : https://prove2.me/submissions/3e89fd84-6975-46c4-8ebb-38aa62f9ee48

import Definitions.hex_41.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_ActualFailureReadout
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
import Theorems.hex_c3.hex_e2.Thm_QEC_Coding_BDL26BoundaryTailInvariance_physical_potential_spec
import Theorems.hex_8d.hex_2a.Thm_QEC_Coding_BDL26ActualFailureReadout_chiX_top_coefficient
import Theorems.hex_08.hex_9f.Thm_QEC_Coding_BDL26ActualFailureReadout_full_residual
import Theorems.hex_10.hex_25.Thm_QEC_Coding_BDL26HistoryLogicalResidual_top_zero_iff_boundary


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
namespace QEC.Coding.BDL26BoundaryTailInvariance
theorem _root_.solution (S : OddScale) (n : Nat) (u : BDL26TransposedStoppedDecoder.XSyndromeDomain S n)
    (q : Physical S (n+2)) (a : LevelIndex n) (p : V S n a)
    (hp : (SuffixData S n).family.coboundary0 a p=(snapshot S n u q a).word) :
    BDL26LogicalDefectProtection.chiX S n u q=0 := by
  rw [chiX_top_coefficient]
  apply (top_zero_iff_boundary S n (input S n u) (BDL26ActualFailureReadout.flip S n q)).mpr
  refine ⟨physicalPotential S n u q a p hp,?_⟩
  rw [BDL26ActualFailureReadout.full_residual]
  exact physical_potential_spec S n u q a p hp
end QEC.Coding.BDL26BoundaryTailInvariance
