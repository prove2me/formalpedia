-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.quat_transpose_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:34.94252+00:00
-- url     : https://prove2.me/submissions/9bb5a526-cf34-4ad3-8abd-18c2e16dd7bf

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Theorems.hex_66.hex_f8.Thm_GlobalTheory_exists_int_matrix_transpose_mul_eq_smul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam
namespace GlobalTheory.ZarhinFam
theorem _root_.solution (d : ℕ) :
    (quat d)ᵀ * quat d = ((d - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) :=
  (Classical.choose_spec (GlobalTheory.exists_int_matrix_transpose_mul_eq_smul_one (d - 1))).1
end GlobalTheory.ZarhinFam
