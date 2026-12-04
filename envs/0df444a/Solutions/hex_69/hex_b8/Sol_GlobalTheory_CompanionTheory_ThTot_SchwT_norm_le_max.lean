-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.SchwT.norm_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:52:20.943605+00:00
-- url     : https://prove2.me/submissions/9117bbc2-de02-4c21-b797-d2f076ce5130

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensity
import Theorems.hex_f7.hex_3c.Thm_GlobalTheory_CompanionTheory_ThTot_SchwT_norm_coord_le
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_CompanionTheory_ThTot_SchwT_norm_le_of_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.ThTot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.SchwT
variable {T : Type*} [Fintype T] {r s p : ℕ}
namespace GlobalTheory.CompanionTheory.ThTot.SchwT
theorem _root_.solution (t : T → Fin (r + s) → Fin p → ℂ) : ‖t‖ ≤ max ‖topL T r s p t‖ ‖botL T r s p t‖ := by
  refine norm_le_of_coord (le_max_of_le_left (norm_nonneg _)) fun τ i j => ?_
  induction i using Fin.addCases with
  | left a => exact le_max_of_le_left (norm_coord_le (topL T r s p t) τ a j)
  | right b => exact le_max_of_le_right (norm_coord_le (botL T r s p t) τ b j)
end GlobalTheory.CompanionTheory.ThTot.SchwT
