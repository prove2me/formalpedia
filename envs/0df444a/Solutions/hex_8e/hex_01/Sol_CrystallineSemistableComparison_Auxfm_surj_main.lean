-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.surj_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:09:17.734048+00:00
-- url     : https://prove2.me/submissions/4ae382df-34a4-4351-abb4-37ab07dc676c

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_ba.hex_b9.Thm_CrystallineSemistableComparison_Auxfm_inj_get
import Theorems.hex_d5.hex_a7.Thm_CrystallineSemistableComparison_Auxfm_sign_eq_zero
import Theorems.hex_af.hex_c9.Thm_CrystallineSemistableComparison_Auxfm_Bf_le
import Theorems.hex_00.hex_ef.Thm_CrystallineSemistableComparison_Auxfm_D_at
import Theorems.hex_19.hex_dd.Thm_P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078
import Theorems.hex_0e.hex_05.Thm_CrystallineSemistableComparison_Auxfm_doubleComplexMap_mem_total
import Theorems.hex_24.hex_c4.Thm_CrystallineSemistableComparison_Auxfm_D_res
import Theorems.hex_e0.hex_1d.Thm_CrystallineSemistableComparison_Auxfm_surj_stage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ)
    (hS : ∀ p q, p + q = n → SurjUpTo s ((φ.col p).mapH q))
    (hI : ∀ p q, p + q = n + 1 → InjUpTo s ((φ.col p).mapH q))
    (y : ∀ p q, L.X p q) (hy : y ∈ L.T n) (hDy : L.D y = 0) :
    ∃ x ∈ K.T n, K.D x = 0 ∧ Φ φ x - s ^ (2 * n + 3) • y ∈ Bf L n := by
  obtain ⟨a, ha, w, hw, hr, hb⟩ := surj_stage φ s n hS hI y hy hDy (n + 1) le_rfl
  have hrT : s ^ (2 * (n + 1)) • y - Φ φ a - w ∈ L.T n :=
    sub_mem (sub_mem (Submodule.smul_mem _ _ hy) (doubleComplexMap_mem_total φ ha)) (Bf_le L hw)
  have hr0 : s ^ (2 * (n + 1)) • y - Φ φ a - w = 0 := by
    funext p q
    by_cases hp : p < n + 1
    · exact hr p q hp
    · exact hrT p q (by omega)
  have hDaT : K.D a ∈ K.T (n + 1) := K.D_mem _ a ha
  have hbc : K.dv (n + 1) 0 (K.D a (n + 1) 0) = 0 := by
    have h := congrFun (congrFun (K.DD a) (n + 1)) (0 + 1)
    rw [D_at K hb 0] at h
    exact sign_eq_zero h
  have hφb : φ.f (n + 1) 0 (K.D a (n + 1) 0) = 0 := by
    have h := congrFun (congrFun (D_res φ y hDy (s ^ (2 * (n + 1))) a hw) (n + 1)) 0
    rw [hr0, map_zero, Pi.neg_apply, Pi.neg_apply, Φ_apply] at h
    exact neg_eq_zero.1 h.symm
  have hs := inj_get (φ.col (n + 1)) s 0 (hI (n + 1) 0 rfl) _ hbc
    (by show φ.f (n + 1) 0 (K.D a (n + 1) 0) ∈ _; rw [hφb]; exact Submodule.zero_mem _)
  have hsb : s • K.D a (n + 1) 0 = 0 := (Submodule.mem_bot R).1 hs
  refine ⟨s • a, Submodule.smul_mem _ _ ha, ?_, ?_⟩
  · rw [map_smul]
    funext p q
    simp only [Pi.smul_apply, Pi.zero_apply]
    by_cases hp : p < n + 1
    · rw [hb p q hp, smul_zero]
    · by_cases h : p = n + 1 ∧ q = 0
      · obtain ⟨rfl, rfl⟩ := h; exact hsb
      · rw [hDaT p q (by omega), smul_zero]
  · have e : Φ φ (s • a) - s ^ (2 * n + 3) • y = - (s • w) - s • (s ^ (2 * (n + 1)) • y - Φ φ a - w) := by
      rw [map_smul, show 2 * n + 3 = 2 * (n + 1) + 1 by ring, pow_succ s (2 * (n + 1)), mul_smul,
        smul_comm (s ^ (2 * (n + 1))) s y, smul_sub, smul_sub]; abel
    rw [e, hr0, smul_zero, sub_zero]
    exact neg_mem (Submodule.smul_mem _ _ hw)
end CrystallineSemistableComparison.Auxfm
