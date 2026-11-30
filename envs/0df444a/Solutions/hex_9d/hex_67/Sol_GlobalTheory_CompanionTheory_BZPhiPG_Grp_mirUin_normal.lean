-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Grp.mirUin_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:44.201935+00:00
-- url     : https://prove2.me/submissions/1fbe4d04-001b-496d-b4bb-0f1fa098dae1

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ec.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaOpenMirabolic
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Theorems.hex_8d.hex_58.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mirProj_eq_one_of_mem
import Theorems.hex_73.hex_ad.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mem_of_mirProj_eq_one__09caab007a0e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Grp
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Grp
theorem _root_.solution (n : ℕ) : (MirUin k n).Normal := by
  refine ⟨fun u hu g => mem_of_mirProj_eq_one' _ ?_⟩
  rw [map_mul, map_mul, mirProj_eq_one_of_mem u hu, mul_one, map_inv, mul_inv_cancel]
end GlobalTheory.CompanionTheory.BZPhiPG.Grp
