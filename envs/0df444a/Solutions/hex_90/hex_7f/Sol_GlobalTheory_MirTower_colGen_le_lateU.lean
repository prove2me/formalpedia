-- Prove2me | solution 1 for GlobalTheory.MirTower.colGen_le_lateU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:57:22.78022+00:00
-- url     : https://prove2.me/submissions/bdbf0117-4f19-4b18-881c-06fbd8c27253

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_6a.hex_1b.Thm_GlobalTheory_MirTower_blkU_mem_lateU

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
theorem _root_.solution {n : ℕ} : colGen R a n ≤ lateU R a n :=
  (Subgroup.closure_le _).2 (by rintro _ ⟨k, hk, y, rfl⟩; exact blkU_mem_lateU hk y)
end GlobalTheory.MirTower
