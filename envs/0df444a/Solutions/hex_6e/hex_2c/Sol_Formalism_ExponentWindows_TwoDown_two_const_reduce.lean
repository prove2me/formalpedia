-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.two_const_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:15:09.147259+00:00
-- url     : https://prove2.me/submissions/41a83f80-9bc2-4003-abeb-124de9f787f1

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_bc.hex_49.Thm_Formalism_ExponentWindows_TwoDown_cst_mem_ext
import Theorems.hex_9b.hex_f7.Thm_Formalism_ExponentWindows_TwoDown_const_mem_of_ext_add_ideal
import Theorems.hex_75.hex_28.Thm_Formalism_ExponentWindows_TwoDown_const_mem_of_span_add
import Theorems.hex_ab.hex_5a.Thm_Formalism_ExponentWindows_TwoDown_ext_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (P₀ P₁ : PowerSeries O) (b₀ b₁ : ℕ) (V₀ V₁ : Submodule O (Fin r → O)) (ρ : ℕ)
    (fρ : PowerSeries O)
    (hρmin : ∀ k : ℕ, C (ϖ ^ k) ∈ Ideal.span {P₁ ^ b₁, P₀ ^ b₀} → ρ ≤ k)
    (hf1 : fρ ∈ Ideal.span {P₁ ^ b₁}) (hf0 : fρ - C (ϖ ^ ρ) ∈ Ideal.span {P₀ ^ b₀})
    (x : Fin r → PowerSeries O) (l₀ l₁ : Fin r → O) (c₀ z₀ c₁ z₁ : Fin r → PowerSeries O)
    (hc₀ : c₀ ∈ ext V₀) (hc₁ : c₁ ∈ ext V₁) (h₀ : x - cst l₀ = c₀ + P₀ ^ b₀ • z₀)
    (h₁ : x - cst l₁ = c₁ + P₁ ^ b₁ • z₁) :
    ∃ (lam lam' : Fin r → O) (μ : Fin r → PowerSeries O), x = cst lam + fρ • cst lam' + μ ∧
      (∃ c z, c ∈ ext V₀ ∧ μ = c + P₀ ^ b₀ • z) ∧ (∃ c z, c ∈ ext V₁ ∧ μ = c + P₁ ^ b₁ • z) := by
  have hQ := const_mem_of_span_add ϖ hϖ (Ideal.span {P₁ ^ b₁, P₀ ^ b₀}) (ϖ ^ ρ)
    (fun v hv => pow_dvd_pow ϖ (hρmin v hv))
  obtain ⟨u', hu', lam', hδ⟩ := const_mem_of_ext_add_ideal (V₀ ⊔ V₁) _ (ϖ ^ ρ) hQ (l₀ - l₁)
    (c₁ - c₀) (sub_mem (ext_mono le_sup_right hc₁) (ext_mono le_sup_left hc₀))
    (P₁ ^ b₁ • z₁ - P₀ ^ b₀ • z₀)
    (fun i => Ideal.mem_span_pair.mpr ⟨z₁ i, -z₀ i, by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩)
    (by
      funext i
      have e0 := congrFun h₀ i
      have e1 := congrFun h₁ i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst, map_sub] at e0 e1 ⊢
      linear_combination e1 - e0)
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hu'
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hf1
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hf0
  refine ⟨l₁ + v₁, lam', x - cst (l₁ + v₁) - fρ • cst lam', by abel,
    ⟨c₀ + cst v₀, z₀ - h • cst lam', add_mem hc₀ (cst_mem_ext _ _ hv₀), ?_⟩,
    ⟨c₁ - cst v₁, z₁ - g • cst lam', sub_mem hc₁ (cst_mem_ext _ _ hv₁), ?_⟩⟩
  · funext i
    have e0 := congrFun h₀ i
    have hC := congrArg C (congrFun hδ i)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
      map_mul] at hC
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst, map_add] at e0 ⊢
    linear_combination e0 + hC + C (lam' i) * hh
  · funext i
    have e1 := congrFun h₁ i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst, map_add] at e1 ⊢
    linear_combination e1 + C (lam' i) * hg
end Formalism.ExponentWindows.TwoDown
