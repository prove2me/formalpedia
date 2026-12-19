-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.LiftExp.coefAt_eq_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:02:51.323825+00:00
-- url     : https://prove2.me/submissions/57a280b0-1be9-4a2a-af3d-0280d19e1b00

import Mathlib
import Definitions.hex_ba.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsAdelicFourierExpansionOfLift
import Theorems.hex_92.hex_d2.Thm_GlobalTheory_HilbertThetaSeries_LiftExp_coefAt_of_genD
import Theorems.hex_f7.hex_8c.Thm_GlobalTheory_HilbertThetaSeries_LiftExp_coef_unit
import Theorems.hex_72.hex_8b.Thm_GlobalTheory_HilbertThetaSeries_LiftExp_coef_rat
import Theorems.hex_60.hex_2f.Thm_GlobalTheory_HilbertThetaSeries_LiftExp_coef_dual
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_HilbertThetaSeries_LiftExp_ne_zero_of_tp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LiftExp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {k : ℕ} {Ψ : GL (Fin 2) (Af F) → Hn F → ℂ} {a : (Af F)ˣ → F → ℂ}
namespace GlobalTheory.HilbertThetaSeries.LiftExp
theorem _root_.solution (hΨ : Sys k Ψ) (ha : ∀ y, HasQ ((((absF y ^ ((k : ℝ) / 2) : ℝ) : ℂ))⁻¹ • Ψ (aff y 0)) (a y))
    (c : Ideal (𝓞 F) → ℂ) (hc : ∀ 𝔪, 𝔪 ≠ ⊥ → ∃ Y : (Af F)ˣ, GenD (Y : Af F) 𝔪 ∧ c 𝔪 = a Y 1)
    (y : (Af F)ˣ) (ξ : F) (hξ : TP ξ) : coefAt c (algebraMap F (Af F) ξ * (y : Af F)) = a y ξ := by
  have h0 := ne_zero_of_tp hξ
  by_cases h : ∃ 𝔪, GenD (algebraMap F (Af F) ξ * (y : Af F)) 𝔪
  · obtain ⟨𝔪, hm⟩ := h
    obtain ⟨Y, hY, hcY⟩ := hc 𝔪 hm.1
    have hr := coef_rat hΨ ha y (Units.mk0 ξ h0) hξ
    set y' := Units.map (algebraMap F (Af F)).toMonoidHom (Units.mk0 ξ h0) * y with hy'
    have hv : (y' : Af F) = algebraMap F (Af F) ξ * (y : Af F) := rfl
    have hu := coef_unit hΨ ha Y (Y⁻¹ * y') fun w => by
      rw [Units.val_mul, map_mul, map_mul, hv, hm.2 w, ← hY.2 w, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    rw [mul_inv_cancel_left] at hu
    rw [coefAt_of_genD hm, hcY, ← hu, hr, Units.val_mk0]
  · rw [coefAt, dif_neg h]
    by_contra hne
    exact h (coef_dual hΨ ha y ξ h0 (Ne.symm hne))
end GlobalTheory.HilbertThetaSeries.LiftExp
