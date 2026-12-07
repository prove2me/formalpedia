-- Prove2me | solution 1 for GlobalTheory.LTTilt.dvd_of_isTiltOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:05.431149+00:00
-- url     : https://prove2.me/submissions/6b1bfae1-d41c-4852-8640-9a854dd48922

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_a4.hex_29.Thm_GlobalTheory_LTTilt_sharpRoot_sub_mem
import Theorems.hex_d0.hex_61.Thm_GlobalTheory_LTTilt_norm_le_max_of_sub_mem
import Theorems.hex_f2.hex_c8.Thm_GlobalTheory_LTTilt_exists_norm_sharpRoot_gt
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_21.hex_64.Thm_GlobalTheory_TiltAlgClosed_dvd_of_untilt_dvd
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
theorem _root_.solution {f : ℕ} (hf : 0 < f) {π : OC l} (hπ : ¬ IsUnit π) (hπl : ((l : ℕ) : OC l) ∈ span {π})
    {y X : OCb l} {d e : ℕ → OC l} (hy : IsTiltOf f π y d) (hX : IsTiltOf f π X e) (hX0 : X.untilt ≠ 0)
    (hde : ∀ n, ‖(d n : ℂ_[l])‖ ≤ ‖(e n : ℂ_[l])‖) : X ∣ y := by
  obtain ⟨n, hn⟩ := exists_norm_sharpRoot_gt hX0 hπ hf
  have he : ‖(e n : ℂ_[l])‖ ≤ ‖(GlobalTheory.TiltAlgClosed.sharpRoot (O := OC l) (p := l) X (f * n) : ℂ_[l])‖ := by
    have h1 := (span {π}).neg_mem (sharpRoot_sub_mem hπl hX n)
    rw [neg_sub] at h1
    exact (norm_le_max_of_sub_mem h1).trans (max_le le_rfl hn.le)
  have hyn : ‖(GlobalTheory.TiltAlgClosed.sharpRoot (O := OC l) (p := l) y (f * n) : ℂ_[l])‖ ≤
      ‖(GlobalTheory.TiltAlgClosed.sharpRoot (O := OC l) (p := l) X (f * n) : ℂ_[l])‖ :=
    (norm_le_max_of_sub_mem (sharpRoot_sub_mem hπl hy n)).trans (max_le ((hde n).trans he) hn.le)
  apply GlobalTheory.TiltAlgClosed.dvd_of_untilt_dvd
  rw [← Ideal.mem_span_singleton, mem_span_iff_norm, ← GlobalTheory.TiltAlgClosed.sharpRoot_pow y (f * n),
    ← GlobalTheory.TiltAlgClosed.sharpRoot_pow X (f * n), SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, norm_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hyn _
end GlobalTheory.LTTilt
