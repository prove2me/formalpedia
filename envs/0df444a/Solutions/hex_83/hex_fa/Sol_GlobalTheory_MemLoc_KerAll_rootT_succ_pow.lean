-- Prove2me | solution 1 for GlobalTheory.MemLoc.KerAll.rootT_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:39:33.06836+00:00
-- url     : https://prove2.me/submissions/d5db3fa8-084e-4731-ad69-70fb2af980da

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
import Theorems.hex_3e.hex_1d.Thm_GlobalTheory_MemLoc_KerAll_rt_succ_pow
import Theorems.hex_e7.hex_57.Thm_GlobalTheory_MemLoc_KerAll_rootT_eq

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
theorem _root_.solution (x : Per.Fl l) (n : ℕ) : rootT x (n + 1) ^ l = rootT x n := by
  rw [rootT_eq, rootT_eq, ← map_pow, rt_succ_pow]
end GlobalTheory.MemLoc.KerAll
