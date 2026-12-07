-- Prove2me | solution 1 for GlobalTheory.T.exists_pos_classSum_eq_mul_invariantForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:51.615325+00:00
-- url     : https://prove2.me/submissions/4dbea56e-3307-423f-a4c1-feb90d58e13b

import Mathlib
import Definitions.hex_0e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ISupIndepOfPairwiseOrthogonalDefinite
import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ISupIndepOfPairwiseOrthogonalDefiniteStatement
import Theorems.hex_7b.hex_07.Thm_GlobalTheory_petersson_form_classSum_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ), GlobalTheory.CoefDuty.IsInvForm a β → ∃ B, GlobalTheory.CoefDuty.IsPetersson a B ∧ ∀ (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (T : Finset (GAf L n)), GlobalTheory.CoefDuty.IsBounded J → (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → GlobalTheory.CoefDuty.IsClassReps J T → ∃ c : ℝ, 0 < c ∧ ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ f' ∈ NG.TypeSp a.ρ J χ, GlobalTheory.CoefDuty.classSum a β J T f f' = (c : ℂ) * B f f' := by
  first | exact @GlobalTheory.petersson_form_classSum_comparison | exact GlobalTheory.petersson_form_classSum_comparison | (intros; apply GlobalTheory.petersson_form_classSum_comparison <;> assumption)
end _root_.GlobalTheory.T
