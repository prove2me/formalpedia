-- Prove2me | solution 1 for GlobalTheory.Glue.Roots.zt_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:22.328289+00:00
-- url     : https://prove2.me/submissions/f90930f3-d54c-4a28-82ac-ae4361033334

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPrimitiveRootEOmLevel
import Theorems.hex_79.hex_95.Thm_GlobalTheory_Glue_Roots_zt_add_pow
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.Roots
open GlobalTheory.KZ GlobalTheory.K5
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
namespace GlobalTheory.Glue.Roots
theorem _root_.solution (ε : Ω →+* ℂ) {l : ℕ} (hl : l ≠ 0) (m : ℕ) :
    zt ε l (m + 1) ^ l = zt ε l m := by
  simpa using zt_add_pow ε hl m 1
end GlobalTheory.Glue.Roots
