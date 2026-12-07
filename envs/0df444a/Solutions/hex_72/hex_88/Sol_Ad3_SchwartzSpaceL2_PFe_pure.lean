-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.PFe.pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:28.003485+00:00
-- url     : https://prove2.me/submissions/0f5f13de-7767-4041-b25f-232bd09b0c4e

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
import Theorems.hex_f3.hex_2c.Thm_Ad3_SchwartzSpaceL2_PFe_isUnit1_mul
import Theorems.hex_65.hex_a4.Thm_Ad3_SchwartzSpaceL2_PFe_comp_neg_mem
import Theorems.hex_9e.hex_75.Thm_Ad3_SchwartzSpaceL2_PFe_rhs_pure
import Theorems.hex_80.hex_50.Thm_Ad3_SchwartzSpaceL2_PFe_lhs_pure
import Theorems.hex_ce.hex_42.Thm_GroundTheory_LocalField_localZeta_comp_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.PFe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace Ad3.SchwartzSpaceL2.PFe
theorem _root_.solution (hDZ : SDZ) (hWd : SWd) (hTr : STrans) (hTate : STate) {ψ : AddChar F Circle} (hψ : IsStd ψ)
    {μ₁ μ₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 μ₁) (h₂ : IsUnit1 μ₂) {f g : F → ℂ} (hf : f ∈ schwartzBruhat F)
    (hg : g ∈ schwartzBruhat F) {c : Fˣ →* ℂˣ} (hc : IsUnit1 c) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun a : Fˣ => W2 ψ μ₁ μ₂ (pt f g) (dg2 a 1 * w0) * (((μ₁ a * μ₂ a * c a)⁻¹ : ℂˣ) : ℂ) *
        mp a (1 / 2 - s)) (multHaar F) ∧
      Integrable (fun a : Fˣ => W2 ψ μ₁ μ₂ (pt f g) (dg2 a 1) * ((c a : ℂˣ) : ℂ) * mp a (s - 1 / 2))
        (multHaar F) ∧
      ∫ a, W2 ψ μ₁ μ₂ (pt f g) (dg2 a 1 * w0) * (((μ₁ a * μ₂ a * c a)⁻¹ : ℂˣ) : ℂ) *
          mp a (1 / 2 - s) ∂multHaar F =
        gam ψ (μ₁ * c) s * gam ψ (μ₂ * c) s *
          ∫ a, W2 ψ μ₁ μ₂ (pt f g) (dg2 a 1) * ((c a : ℂˣ) : ℂ) * mp a (s - 1 / 2) ∂multHaar F := by
  obtain ⟨hIL, hEL⟩ := lhs_pure hDZ hWd hTr hψ h₁ h₂ hf hg hc hs1
  obtain ⟨hIR, hER⟩ := rhs_pure hDZ hWd hψ h₁ h₂ hf hg hc hs0
  refine ⟨hIL, hIR, ?_⟩
  have hf' := comp_neg_mem hf
  have T2 := (hTate F ψ hψ (μ₂ * c) (isUnit1_mul h₂ hc) _ hf' s hs0 hs1).1
  have T1 := (hTate F ψ hψ (μ₁ * c) (isUnit1_mul h₁ hc) g hg s hs0 hs1).2
  rw [hEL, hER, localZeta_comp_neg (localFourier (selfDualMeasure ψ) ψ (fun y => f (-y))) (μ₂ * c)⁻¹ (1 - s),
    T2, localZeta_comp_neg f (μ₂ * c) s, T1,
    localZeta_comp_neg (localFourier (selfDualMeasure ψ) ψ g) (μ₁ * c) s]
  have hu : ((((μ₂ * c)⁻¹ (-1 : Fˣ)) : ℂˣ) : ℂ) * (((μ₂ * c) (-1 : Fˣ) : ℂˣ) : ℂ) = 1 := by
    rw [MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  linear_combination (((μ₁ * c) (-1 : Fˣ) : ℂˣ) : ℂ) * gam ψ (μ₁ * c) s *
    localZeta (localFourier (selfDualMeasure ψ) ψ g) (μ₁ * c) s * gam ψ (μ₂ * c) s * localZeta f (μ₂ * c) s * hu
end Ad3.SchwartzSpaceL2.PFe
