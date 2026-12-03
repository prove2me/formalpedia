-- Prove2me | solution 1 for GlobalTheory.MemLoc.KerAll.rt_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:47.906882+00:00
-- url     : https://prove2.me/submissions/628c5a51-a60e-4e4a-a319-cf924f087a9b

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
import Theorems.hex_ee.hex_a6.Thm_GlobalTheory_MemLoc_KerAll_rt_succ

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
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.KerAll
open Ideal
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.KerAll
theorem _root_.solution (e : Per.Fl l) (n : ℕ) : rt (e - 1) n = rt e n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rt_succ, rt_succ, ih, map_sub, map_one]
end GlobalTheory.MemLoc.KerAll
