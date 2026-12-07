-- Prove2me | solution 1 for GlobalTheory.LTTilt.mem_span_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:09.403628+00:00
-- url     : https://prove2.me/submissions/3bb10dc2-2413-439c-a664-abff40c94a32

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_LTTilt_mem_OC_iff
import Theorems.hex_63.hex_63.Thm_GlobalTheory_LTTilt_norm_OC_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (c z : OC l) : z ∈ span {c} ↔ ‖(z : ℂ_[l])‖ ≤ ‖(c : ℂ_[l])‖ := by
  rw [mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    push_cast
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_OC_le_one a)
  · intro h
    by_cases hc : (c : ℂ_[l]) = 0
    · rw [hc, norm_zero, norm_le_zero_iff] at h
      refine ⟨0, Subtype.ext ?_⟩
      push_cast
      rw [zero_mul, h]
    · refine ⟨⟨(z : ℂ_[l]) / c, (mem_OC_iff _).2 ?_⟩, Subtype.ext ?_⟩
      · rw [norm_div, div_le_one (norm_pos_iff.2 hc)]
        exact h
      · show (z : ℂ_[l]) / c * c = z
        exact div_mul_cancel₀ _ hc
end GlobalTheory.LTTilt
