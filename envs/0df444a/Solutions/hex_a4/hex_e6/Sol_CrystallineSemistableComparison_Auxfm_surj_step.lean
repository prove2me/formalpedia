-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.surj_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:36.695582+00:00
-- url     : https://prove2.me/submissions/92f62d93-aebe-4084-930f-6eb2495191c0

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_82.hex_08.Thm_CrystallineSemistableComparison_Auxfm_surj_get
import Theorems.hex_ba.hex_b9.Thm_CrystallineSemistableComparison_Auxfm_inj_get
import Theorems.hex_c0.hex_93.Thm_CrystallineSemistableComparison_Auxfm_unsign
import Theorems.hex_d5.hex_a7.Thm_CrystallineSemistableComparison_Auxfm_sign_eq_zero
import Theorems.hex_af.hex_c9.Thm_CrystallineSemistableComparison_Auxfm_Bf_le
import Theorems.hex_00.hex_ef.Thm_CrystallineSemistableComparison_Auxfm_D_at
import Theorems.hex_8d.hex_ad.Thm_CrystallineSemistableComparison_Auxfm_sgl_mem
import Theorems.hex_19.hex_dd.Thm_P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078
import Theorems.hex_7f.hex_e3.Thm_P2M_CrystallineSemistableComparison_Auxfm___sgl_33fbc1b62eea
import Theorems.hex_0e.hex_05.Thm_CrystallineSemistableComparison_Auxfm_doubleComplexMap_mem_total
import Theorems.hex_d9.hex_62.Thm_CrystallineSemistableComparison_Auxfm_colB
import Theorems.hex_24.hex_c4.Thm_CrystallineSemistableComparison_Auxfm_D_res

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
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (s : R) (k q : ℕ)
    (hS : SurjUpTo s ((φ.col k).mapH q)) (hI : InjUpTo s ((φ.col k).mapH (q + 1)))
    (y : ∀ p q, L.X p q) (hy : y ∈ L.T (k + q)) (hDy : L.D y = 0)
    (a : ∀ p q, K.X p q) (ha : a ∈ K.T (k + q)) (w : ∀ p q, L.X p q) (hw : w ∈ Bf L (k + q))
    (hr : Sup L k (s ^ (2 * k) • y - Φ φ a - w)) (hb : Sup K k (K.D a)) :
    ∃ a ∈ K.T (k + q), ∃ w ∈ Bf L (k + q),
      Sup L (k + 1) (s ^ (2 * (k + 1)) • y - Φ φ a - w) ∧ Sup K (k + 1) (K.D a) := by
  set r := s ^ (2 * k) • y - Φ φ a - w with hr_def
  have hDr : L.D r = - Φ φ (K.D a) := D_res φ y hDy _ a hw
  have hbc : K.dv k (q + 1) (K.D a k (q + 1)) = 0 := by
    have h := congrFun (congrFun (K.DD a) k) (q + 1 + 1)
    rw [D_at K hb (q + 1)] at h
    exact sign_eq_zero h
  have hφb : (φ.col k).f (q + 1) (K.D a k (q + 1)) ∈ (L.col k).B (q + 1) := by
    refine ⟨-((-1 : ℤ) ^ k • r k q), ?_⟩
    have h := congrFun (congrFun hDr k) (q + 1)
    rw [D_at L hr q] at h
    change L.dv k q (-((-1 : ℤ) ^ k • r k q)) = φ.f k (q + 1) (K.D a k (q + 1))
    rw [map_neg, map_zsmul, h, Pi.neg_apply, Pi.neg_apply, neg_neg]; rfl
  obtain ⟨c, hc⟩ := inj_get (φ.col k) s (q + 1) hI _ hbc hφb
  change K.dv k q c = s • K.D a k (q + 1) at hc
  have hDaT : K.D a ∈ K.T (k + q + 1) := K.D_mem _ a ha
  have ha'T : s • a - (-1 : ℤ) ^ k • K.sgl k q c ∈ K.T (k + q) :=
    sub_mem (Submodule.smul_mem _ _ ha) (zsmul_mem (sgl_mem K rfl c) _)
  set a' := s • a - (-1 : ℤ) ^ k • K.sgl k q c with ha'
  have hb' : Sup K (k + 1) (K.D a') := by
    intro p' q' hp
    rw [ha', map_sub, map_smul, map_zsmul, K.D_sgl, smul_add, unsign]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
    rw [K.sgl_ne _ (Or.inl (by omega)), smul_zero, zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · rw [hb p' q' hp, K.sgl_ne _ (Or.inl (by omega)), smul_zero, sub_zero]
    · subst hp
      by_cases hq : q' = q + 1
      · subst hq; rw [K.sgl_self, ← hc, sub_self]
      · rw [hDaT _ q' (by omega), K.sgl_ne _ (Or.inr hq), smul_zero, sub_zero]
  have hDr' : L.D (s ^ (2 * k + 1) • y - Φ φ a' - s • w) = - Φ φ (K.D a') :=
    D_res φ y hDy _ a' (Submodule.smul_mem _ s hw)
  have e1 : s ^ (2 * k + 1) • y - Φ φ a' - s • w = s • r + (-1 : ℤ) ^ k • L.sgl k q (φ.f k q c) := by
    rw [hr_def, ha', map_sub, map_smul, map_zsmul, Φ_sgl, pow_succ s (2 * k), mul_smul,
      smul_comm (s ^ (2 * k)) s y, smul_sub, smul_sub]; abel
  have hr'T : s ^ (2 * k + 1) • y - Φ φ a' - s • w ∈ L.T (k + q) :=
    sub_mem (sub_mem (Submodule.smul_mem _ _ hy) (doubleComplexMap_mem_total φ ha'T)) (Submodule.smul_mem _ _ (Bf_le L hw))
  set r' := s ^ (2 * k + 1) • y - Φ φ a' - s • w with hr'_def
  have hr'k : Sup L k r' := by
    intro p' q' hp
    rw [e1]; simp only [Pi.add_apply, Pi.smul_apply]
    rw [hr p' q' hp, L.sgl_ne _ (Or.inl (by omega)), smul_zero, smul_zero, add_zero]
  have hr'c : L.dv k q (r' k q) = 0 := by
    have h := congrFun (congrFun hDr' k) (q + 1)
    rw [D_at L hr'k q, Pi.neg_apply, Pi.neg_apply, Φ_apply, hb' k (q + 1) (by omega), map_zero, neg_zero] at h
    exact sign_eq_zero h
  obtain ⟨c', hc'0, hc'⟩ := surj_get (φ.col k) s q hS (r' k q) hr'c
  change K.dv k q c' = 0 at hc'0
  change φ.f k q c' - s • r' k q ∈ _ at hc'
  obtain ⟨w₀, hw₀, hw₀e⟩ := colB _ hc'
  refine ⟨s • a' + K.sgl k q c', add_mem (Submodule.smul_mem _ _ ha'T) (sgl_mem K rfl c'),
    s • (s • w) - w₀, sub_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hw)) hw₀, ?_, ?_⟩
  · have e2 : s ^ (2 * (k + 1)) • y - Φ φ (s • a' + K.sgl k q c') - (s • (s • w) - w₀) =
        s • r' - L.sgl k q (φ.f k q c') + w₀ := by
      rw [hr'_def, map_add, map_smul, Φ_sgl, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ s (2 * k + 1),
        mul_smul, smul_comm (s ^ (2 * k + 1)) s y, smul_sub, smul_sub]; abel
    rw [e2]
    intro p' q' hp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [hw₀e p' q' (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · rw [hr'k p' q' hp, L.sgl_ne _ (Or.inl (by omega)), L.sgl_ne _ (Or.inl (by omega))]; simp
    · subst hp
      by_cases hq : q' = q
      · subst hq; rw [L.sgl_self, L.sgl_self]; abel
      · rw [hr'T _ q' (by omega), L.sgl_ne _ (Or.inr hq), L.sgl_ne _ (Or.inr hq)]; simp
  · intro p' q' hp
    rw [map_add, map_smul, K.D_sgl, hc'0, map_zero, smul_zero, add_zero]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [hb' p' q' hp, K.sgl_ne _ (Or.inl (by omega)), smul_zero, add_zero]
end CrystallineSemistableComparison.Auxfm
