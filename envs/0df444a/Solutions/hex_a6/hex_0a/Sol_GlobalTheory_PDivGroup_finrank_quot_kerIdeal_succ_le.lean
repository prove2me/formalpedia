-- Prove2me | solution 1 for GlobalTheory.PDivGroup.finrank_quot_kerIdeal_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:23.742289+00:00
-- url     : https://prove2.me/submissions/671c0da8-eb76-4f6a-bf2a-33981d93d7d0

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_34.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupMulPUnitFibreEqLevelOne
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHomStatement
import Definitions.hex_fd.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealSuccLeMulLevels
import Theorems.hex_32.hex_79.Thm_GlobalTheory_PDiv_finrank_quot_kerIdeal_le_mul
import Theorems.hex_b0.hex_6c.Thm_GlobalTheory_PDivGroup_resOne_app
import Theorems.hex_02.hex_db.Thm_GlobalTheory_PDivGroup_kerIdeal_mulP
import Theorems.hex_e6.hex_c7.Thm_GlobalTheory_PDivGroup_ker_resOne
import Theorems.hex_c4.hex_1a.Thm_GlobalTheory_PDivGroup_resOne_surjective
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup
namespace GlobalTheory.PDivGroup
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (G : PDivGroup p k) (u : G ⟶ G) (n : ℕ) :
    Module.finrank k (G.A (n + 1) ⧸ kerIdeal (u.app (n + 1))) ≤
      Module.finrank k (G.A 1 ⧸ kerIdeal (u.app 1)) *
        Module.finrank k (G.A n ⧸ kerIdeal (u.app n)) :=
  finrank_quot_kerIdeal_le_mul (G.mulP n) (G.resOne n) (G.resOne_surjective n)
    ((G.ker_resOne n).trans (G.kerIdeal_mulP n).symm).le _ _ _ (app_mulP u n) (resOne_app u n)
end GlobalTheory.PDivGroup
