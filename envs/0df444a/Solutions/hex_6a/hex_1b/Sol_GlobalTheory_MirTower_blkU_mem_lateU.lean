-- Prove2me | solution 1 for GlobalTheory.MirTower.blkU_mem_lateU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:21.70113+00:00
-- url     : https://prove2.me/submissions/eef0354a-7070-492c-915b-2ad6b00d7ac3

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_0c.hex_43.Thm_GlobalTheory_MirTower_blkU_apply
import Theorems.hex_c8.hex_fd.Thm_GlobalTheory_MirTower_blkU_mem_mirU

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
theorem _root_.solution {m n : ℕ} (h : m ≤ n) (y : UnipotentBlockColumnIndex a n n → R) : blkU y ∈ lateU R a m :=
  ⟨blkU_mem_mirU m y, fun i k hk => by rw [blkU_apply, dif_neg (by omega), add_zero]⟩
end GlobalTheory.MirTower
