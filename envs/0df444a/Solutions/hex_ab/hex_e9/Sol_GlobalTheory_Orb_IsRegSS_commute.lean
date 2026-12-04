-- Prove2me | solution 1 for GlobalTheory.Orb.IsRegSS.commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:20.678626+00:00
-- url     : https://prove2.me/submissions/0dfd0ba4-4129-4e45-94af-6c58d56d36e0

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_3f.hex_38.Thm_GlobalTheory_Orb_IsRegSS_exists_aeval
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {A : Type} [CommRing A] {r : ℕ}
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.Orb
namespace IsRegSS
theorem _root_.solution [IsArtinianRing A] {M N N' : Matrix n n A} (hM : IsRegSS M) (h : N * M = M * N)
    (h' : N' * M = M * N') : N * N' = N' * N := by
  obtain ⟨p, rfl⟩ := hM.exists_aeval h
  obtain ⟨q, rfl⟩ := hM.exists_aeval h'
  rw [← map_mul, ← map_mul, mul_comm]
end IsRegSS
end GlobalTheory.Orb
