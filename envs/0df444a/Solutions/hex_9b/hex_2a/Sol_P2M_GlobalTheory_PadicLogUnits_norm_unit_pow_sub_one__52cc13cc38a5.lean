-- Prove2me | solution 1 for P2M_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one__52cc13cc38a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:24:46.260598+00:00
-- url     : https://prove2.me/submissions/8fa69e1c-b870-480f-b7ad-4aa29f0bf681

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Theorems.hex_f5.hex_32.Thm_GlobalTheory_PadicLogUnits_norm_unit_pow_sub_one
import Theorems.hex_25.hex_f0.Thm_GlobalTheory_PadicLogUnits_zpow_le_third

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.PadicLogUnits
theorem _root_.solution {u : ℚ_[l]} (hu : ‖u‖ = 1) : ‖u ^ (l * (l - 1)) - 1‖ ≤ 1 / 3 :=
  (norm_unit_pow_sub_one hu).trans (zpow_le_third (by norm_num) fun _ => le_rfl)
end GlobalTheory.PadicLogUnits
