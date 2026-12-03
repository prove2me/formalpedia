-- Prove2me | solution 1 for GlobalTheory.MemLoc.TateTwist.Fz_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:50:49.059242+00:00
-- url     : https://prove2.me/submissions/b1fd0ead-5159-44f3-b712-425ea78c672f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_MemLoc_TateTwist_pow_mem_Fz
import Theorems.hex_af.hex_24.Thm_GlobalTheory_MemLoc_TateTwist_zeta_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TateTwist
theorem _root_.solution (C : Core l) : Monotone fun n => Fz (C.ζ n) := by
  intro a b hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [IntermediateField.adjoin_simple_le_iff, ← zeta_pow C a m]
  exact pow_mem_Fz _ _
end GlobalTheory.MemLoc.TateTwist
