-- Prove2me | solution 1 for GlobalTheory.PadicLogUnits.norm_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:11:04.11305+00:00
-- url     : https://prove2.me/submissions/21d5147d-34ff-4a30-9338-ca646fa64bb9

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Theorems.hex_16.hex_b1.Thm_GlobalTheory_PadicLogUnits_norm_pow_div_le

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
theorem _root_.solution {y : ℚ_[l]} (hy : ‖y‖ ≤ 1 / 3) (k : ℕ) :
    ‖term y k‖ ≤ ‖y‖ * (2 / 3) ^ k := by
  rw [term, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_pow_div_le hy k
end GlobalTheory.PadicLogUnits
