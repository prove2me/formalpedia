-- Prove2me | solution 2 for UpperTheory.V.Af.CohB.toCo_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:41:06.029044+00:00
-- url     : https://prove2.me/submissions/adfa4157-339c-4801-a51f-2d66c92038bc

import Mathlib
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep CategoryTheory
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CohB
variable {Γ X Y I : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
theorem solution (p : X → Y) (hp : ∀ (γ : Γ) x, p (γ • x) = γ • p x) (y : Y) {d : ℕ} (ξ : Γ →* Matrix (Fin d) (Fin d) ℂ)
    (f : X → Fin d → ℂ) (g : Γ) (x : ↥(fib p hp y)) : (toCo p hp y ξ f).1 g x = ξ g *ᵥ f (g⁻¹ • x.1) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
