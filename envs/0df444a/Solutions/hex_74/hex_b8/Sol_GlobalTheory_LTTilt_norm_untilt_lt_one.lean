-- Prove2me | solution 1 for GlobalTheory.LTTilt.norm_untilt_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:39.160558+00:00
-- url     : https://prove2.me/submissions/6ba980d6-ca44-40c9-96a0-7f12806dce83

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_39.hex_a2.Thm_GlobalTheory_LTTilt_norm_lt_one_of_not_isUnit
import Theorems.hex_a4.hex_29.Thm_GlobalTheory_LTTilt_sharpRoot_sub_mem
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_TiltAlgClosed_sharpRoot_pow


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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution {f : ℕ} {π : OC l} (hπ : ¬ IsUnit π) (hπl : ((l : ℕ) : OC l) ∈ span {π}) {x : OCb l}
    {v : ℕ → OC l} (hx : IsTiltOf f π x v) (h0 : v 0 = 0) : ‖((x.untilt : OC l) : ℂ_[l])‖ < 1 := by
  have h1 := sharpRoot_sub_mem hπl hx 0
  have e := GlobalTheory.TiltAlgClosed.sharpRoot_pow (O := OC l) (p := l) x 0
  rw [mul_zero, h0, sub_zero] at h1
  rw [pow_zero, pow_one] at e
  rw [e, mem_span_iff_norm] at h1
  exact h1.trans_lt (norm_lt_one_of_not_isUnit π hπ)
end GlobalTheory.LTTilt
