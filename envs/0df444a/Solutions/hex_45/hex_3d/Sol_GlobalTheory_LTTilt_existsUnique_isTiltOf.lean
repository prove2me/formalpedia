-- Prove2me | solution 1 for GlobalTheory.LTTilt.existsUnique_isTiltOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:50.517024+00:00
-- url     : https://prove2.me/submissions/13cacf7e-7844-4add-8173-1fcd7e05edaf

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_17.hex_a0.Thm_GlobalTheory_LTTilt_isTiltOf_tiltOf
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_LTTilt_isTiltOf_unique
import Theorems.hex_bd.hex_7b.Thm_GlobalTheory_LTTilt_exists_pow_mem_span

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
theorem _root_.solution (f : ℕ) (hf : 0 < f) (π : OC l) (hπ : ¬ IsUnit π)
    (hπl : ((l : ℕ) : OC l) ∈ span {π}) (v : ℕ → OC l)
    (hv : ∀ n, v (n + 1) ^ (l ^ f) - v n ∈ span {π}) : ∃! x : OCb l, IsTiltOf f π x v := by
  obtain ⟨N, hN⟩ := exists_pow_mem_span π hπ
  exact ⟨tiltOf hf hπl N hN v hv, isTiltOf_tiltOf hf hπl N hN v hv,
    fun x' hx' => isTiltOf_unique hf hπl N hN hx' (isTiltOf_tiltOf hf hπl N hN v hv)⟩
end GlobalTheory.LTTilt
