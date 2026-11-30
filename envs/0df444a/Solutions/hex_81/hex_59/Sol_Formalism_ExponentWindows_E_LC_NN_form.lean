-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.NN_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:19:44.109639+00:00
-- url     : https://prove2.me/submissions/a561133b-0ce8-43e4-9893-b3c3772d51e9

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_35.hex_e3.Thm_Formalism_ExponentWindows_E_LC_lam_isSat
import Theorems.hex_6c.hex_03.Thm_Formalism_ExponentWindows_E_LC_lamLess_eq
import Theorems.hex_aa.hex_6d.Thm_Formalism_ExponentWindows_E_LC_NN_dvd_lamLess
import Theorems.hex_65.hex_bd.Thm_Formalism_ExponentWindows_E_LC_NN_dvd_lam
import Theorems.hex_85.hex_d4.Thm_Formalism_ExponentWindows_exists_proj_of_saturated
import Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply
import Theorems.hex_e7.hex_32.Thm_Formalism_ExponentWindows_linExt_sub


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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) {ℓ ell : ℕ} {p : ℕ → PowerSeries O}
    (hp : DistinguishedFamily ϖ ℓ ell p) (H b : ℕ → ℕ) (kind : ℕ → Kind) (V : ℕ → Submodule O (Fin r → O))
    (y : Fin r → PowerSeries O) (hy : NN ϖ p H b kind V ell y) (s₁ : ℕ) (hs₁ : s₁ < ell)
    (honly : ∀ s < ell, s ≠ s₁ → kind s ≠ Kind.up) (hsat : Saturated ϖ (V s₁))
    (μ : (Fin r → O) →ₗ[O] O) (a : O) (ha : ∀ v ∈ V s₁, μ v ∈ Ideal.span {a}) :
    ∃ Y' Y'' : PowerSeries O,
      linExt μ y = LamLess p H ell s₁ (b s₁) * (C a * Y') + abelian₂ p H ell * Y'' := by
  obtain ⟨f, hf0, hf1⟩ := exists_proj_of_saturated ϖ hϖ (V s₁) hsat
  obtain ⟨Y'', hY''⟩ := NN_dvd_lam ϖ hϖ hp H b kind V y hy s₁ honly (μ ∘ₗ f)
    (fun v hv => by rw [LinearMap.comp_apply, hf0 v hv, map_zero])
  have hG := NN_dvd_lamLess ϖ hϖ hp H b kind V y hy s₁ hs₁ honly (μ - μ ∘ₗ f)
  have hCa : C a ∣ linExt (μ - μ ∘ₗ f) y := by
    rw [linExt_apply]
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
    have h1 : (μ - μ ∘ₗ f) (Pi.single i 1) = μ (Pi.single i 1 - f (Pi.single i 1)) := by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [h1]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (ha _ (hf1 (Pi.single i 1)))
    rw [hq, map_mul]
    exact dvd_mul_right _ _
  obtain ⟨Y₀, hY₀⟩ := hCa
  have hsplit : linExt μ y = linExt (μ - μ ∘ₗ f) y + linExt (μ ∘ₗ f) y := by
    rw [linExt_sub]
    ring
  by_cases ha0 : a = 0
  · refine ⟨0, Y'', ?_⟩
    rw [hsplit, hY₀, hY'', ha0]
    simp
  · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    have hdvd : LamLess p H ell s₁ (b s₁) ∣ Y₀ := by
      have hS : IsSat ϖ (LamLess p H ell s₁ (b s₁)) := by
        rw [lamLess_eq p H ell s₁ (b s₁) hs₁]
        exact lam_isSat ϖ hϖ hp _
      have h2 : LamLess p H ell s₁ (b s₁) ∣ C (ϖ ^ k) * (C (u : O) * Y₀) := by
        have h3 : C (ϖ ^ k) * (C (u : O) * Y₀) = C a * Y₀ := by
          rw [hu, map_mul]
          ring
        rw [h3, ← hY₀]
        exact hG
      have h4 := hS k _ h2
      have hunit : IsUnit (C (u : O) : PowerSeries O) := u.isUnit.map C
      exact (hunit.dvd_mul_left).1 h4
    obtain ⟨Y', hY'⟩ := hdvd
    refine ⟨Y', Y'', ?_⟩
    rw [hsplit, hY₀, hY'', hY']
    ring
end Formalism.ExponentWindows.E.LC
