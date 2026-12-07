-- Prove2me | solution 1 for GlobalTheory.LTTilt.exists_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:41.988846+00:00
-- url     : https://prove2.me/submissions/ccf518a1-4198-40e2-9676-7da5961b5e23

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_33.hex_6c.Thm_GlobalTheory_LTTilt_ne_zero_of_isTiltOf
import Theorems.hex_fc.hex_01.Thm_GlobalTheory_LTTilt_not_isUnit_of_isTiltOf
import Theorems.hex_92.hex_69.Thm_GlobalTheory_LTTilt_pow_sub_mem_of_hasSum
import Theorems.hex_a2.hex_cb.Thm_GlobalTheory_LTTilt_exists_not_mem_span
import Theorems.hex_22.hex_ba.Thm_GlobalTheory_LTTilt_isTiltOf_actT
import Theorems.hex_45.hex_3d.Thm_GlobalTheory_LTTilt_existsUnique_isTiltOf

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
namespace GlobalTheory.LTTilt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (f : ℕ), 0 < f → ∀ (π : OC l), ¬ IsUnit π → ((l : ℕ) : OC l) ∈ span {π} →
    ∀ (F : PowerSeries (OC l)), PowerSeries.constantCoeff F = 0 → PowerSeries.coeff 1 F = π →
      (∀ i, PowerSeries.coeff i (F - PowerSeries.X ^ (l ^ f)) ∈ span {π}) →
    ∀ v : ℕ → OC l,
      (∀ n, HasSum (fun i => ((PowerSeries.coeff i F * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l])) →
      v 0 = 0 → v 1 ≠ 0 →
    ∃ x : OCb l, IsTiltOf f π x v ∧ x ≠ 0 ∧ ¬ IsUnit x ∧ (∀ x' : OCb l, IsTiltOf f π x' v → x' = x) ∧
      ∀ (P : LocPrime l) (AI : LocAinf l P) (g : GQ l) (w : ℕ → OC l),
        (∀ n, (w n : ℂ_[l]) = AI.actC g (v n)) → IsTiltOf f π (AI.actT g x) w := by
  intro l _ f hf π hπ hπl F h0 h1 hF v hS hv0 hv1
  have hv : ∀ n, v (n + 1) ^ (l ^ f) - v n ∈ span {π} := fun n =>
    pow_sub_mem_of_hasSum _ π F hF _ _ (hS n)
  obtain ⟨x, hx, hu⟩ := existsUnique_isTiltOf f hf π hπ hπl v hv
  obtain ⟨n, hn⟩ := exists_not_mem_span π hπ F h0 h1 v hS hv1
  refine ⟨x, hx, ne_zero_of_isTiltOf hπl hx n hn, not_isUnit_of_isTiltOf hπl hπ hx ?_, hu,
    fun P AI g w hw => isTiltOf_actT AI g f π hx hw⟩
  rw [hv0]
  exact zero_mem _
end GlobalTheory.LTTilt
