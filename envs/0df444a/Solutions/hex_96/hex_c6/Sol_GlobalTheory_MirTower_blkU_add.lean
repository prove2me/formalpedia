-- Prove2me | solution 1 for GlobalTheory.MirTower.blkU_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:57:20.059453+00:00
-- url     : https://prove2.me/submissions/4b88a767-6460-4a31-9018-4d7eeb7272f2

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_d4.hex_53.Thm_GlobalTheory_CuspGeneric_posU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution {n : ℕ} (x y : UnipotentBlockColumnIndex a n n → R) : (blkU (x + y) : GL (Fin a) R) = blkU x * blkU y := posU_add _ x y
end GlobalTheory.MirTower
