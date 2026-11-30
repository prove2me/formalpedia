-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:02.576877+00:00
-- url     : https://prove2.me/submissions/cb1fac54-0bac-470e-9d34-91abaf49672b

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_c9.hex_5c.Thm_Formalism_ExponentWindows_E_LC_lam_dvd
import Theorems.hex_55.hex_11.Thm_Formalism_ExponentWindows_E_LC_lam_ne_zero
import Theorems.hex_6c.hex_03.Thm_Formalism_ExponentWindows_E_LC_lamLess_eq
import Theorems.hex_c5.hex_ce.Thm_Formalism_ExponentWindows_E_LC_lam_eq_lamLess
import Theorems.hex_81.hex_59.Thm_Formalism_ExponentWindows_E_LC_NN_form
import Theorems.hex_3c.hex_2d.Thm_Formalism_ExponentWindows_E_LC_linExt_extL
import Theorems.hex_4d.hex_3b.Thm_Formalism_ExponentWindows_E_LC_lattice_condition_up_down_pair
import Theorems.hex_d2.hex_a7.Thm_Formalism_ExponentWindows_E_LC_levels
import Theorems.hex_85.hex_bc.Thm_Formalism_ExponentWindows_isSat_pow_of_unitDist
import Theorems.hex_e3.hex_60.Thm_Formalism_ExponentWindows_linExt_cst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module (PowerSeries O) V₁] [AddCommGroup V₂]
  [Module (PowerSeries O) V₂] {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n}
  {ell : ℕ} {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁}
  {S₂ : LevelData L₂ c ell Λ r₂}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (m : LevelMap h S₁ S₂) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (U₁ : ℕ → Submodule O (Fin r₁ → O)) (U₂ : ℕ → Submodule O (Fin r₂ → O)) (g sig rr : ℕ)
    (hset : LevelModelSetting ϖ B.ℓ ell B.p H b kind U₁ U₂)
    (hRD₁ : S₁.RD g) (hRD₂ : S₂.RD g) (hPa₁ : S₁.Partner sig) (hPa₂ : S₂.Partner sig)
    (hP3₁ : S₁.P3) (hP3₂ : S₂.P3) (hP4a₁ : S₁.DivisibleIff g) (hP4a₂ : S₂.DivisibleIff g)
    (hBr₁ : S₁.Bridge ϖ H b kind U₁) (hBr₂ : S₂.Bridge ϖ H b kind U₂) (hFl : S₂.FlReg ϖ H)
    (hMap : m.MapFl) (hP4d : h.LiftsDivisible c ell g rr)
    (s₀ s₁ : ℕ) (hs₁ : s₁ < ell) (hk1 : kind s₁ = Kind.up)
    (hk0 : kind s₀ = Kind.down) (hthin : ∀ s < ell, s ≠ s₀ → s ≠ s₁ → kind s = Kind.thin)
    (e : Fin r₂ → O) (he : e ∈ U₂ s₁) (lam : (Fin r₂ → O) →ₗ[O] O) (a : O)
    (ha : ∀ v ∈ U₁ s₁, lam (m.prL v) ∈ Ideal.span {a}) :
    C (lam e) * (C ((B.ℓ : O) ^ (2 * sig + rr)) * B.Th ell g ^ 2 * B.p s₀ ^ b s₀) ∈
      Ideal.span {C a, B.p s₁ ^ b s₁} := by
  obtain ⟨_, hp, hsat₁, _, hbH⟩ := hset
  have honly : ∀ s < ell, s ≠ s₁ → kind s ≠ Kind.up := by
    intro s hs h1 hk
    by_cases h0 : s = s₀
    · rw [h0, hk0] at hk
      exact Kind.noConfusion hk
    · rw [hthin s hs h0 h1] at hk
      exact Kind.noConfusion hk
  obtain ⟨y₁, hNN₁, hδ⟩ := levels m ϖ H b kind U₁ U₂ g sig rr hRD₁ hRD₂ hPa₁ hPa₂ hP3₁ hP3₂ hP4a₁
    hP4a₂ hBr₁ hBr₂ hFl hMap hP4d _ (lattice_condition_up_down_pair ϖ B.p H b kind U₂ ell s₀ s₁ hk1 hk0 hthin e he)
  have hd : abelian₂ B.p H ell ∣ linExt lam (extL m.prL y₁ - C ((B.ℓ : O) ^ (2 * sig + rr)) •
      ((B.p s₀ ^ b s₀ * LamLess B.p H ell s₁ (b s₁)) • cst e)) := by
    apply lam_dvd ϖ hϖ hp
    intro s hs
    obtain ⟨N, z, hz⟩ := hδ s hs
    apply isSat_pow_of_unitDist ϖ hϖ _ _ (hp.1 s hs) _ N
    have h1 := congrArg (linExt lam) hz
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [h1]
    exact dvd_mul_right _ _
  obtain ⟨d', hd'⟩ := hd
  obtain ⟨Y', Y'', hY⟩ := NN_form ϖ hϖ hp H b kind U₁ _ hNN₁ s₁ hs₁ honly (hsat₁ s₁ hs₁)
    (lam ∘ₗ m.prL) a ha
  rw [map_smul, ← linExt_extL, smul_eq_mul] at hY
  rw [map_sub, map_smul, map_smul, linExt_cst, smul_eq_mul, smul_eq_mul] at hd'
  have hΛ := lam_eq_lamLess B.p H ell s₁ (b s₁) hs₁ (hbH s₁ hs₁ hk1)
  have hG : LamLess B.p H ell s₁ (b s₁) ≠ 0 := by
    rw [lamLess_eq B.p H ell s₁ (b s₁) hs₁]
    exact lam_ne_zero ϖ hϖ hp _
  rw [hΛ] at hY hd'
  have key : LamLess B.p H ell s₁ (b s₁) *
      (C (lam e) * (C ((B.ℓ : O) ^ (2 * sig + rr)) * B.Th ell g ^ 2 * B.p s₀ ^ b s₀)) =
      LamLess B.p H ell s₁ (b s₁) *
        (Y' * C a + (Y'' - B.Th ell g ^ 2 * d') * B.p s₁ ^ b s₁) := by
    linear_combination hY - B.Th ell g ^ 2 * hd'
  rw [Ideal.mem_span_pair]
  exact ⟨Y', Y'' - B.Th ell g ^ 2 * d', (mul_left_cancel₀ hG key).symm⟩
end Formalism.ExponentWindows.E.LC
