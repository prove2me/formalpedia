-- Prove2me | solution 1 for UpperTheory.V.Af.CohB.toCo_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:54:32.427804+00:00
-- url     : https://prove2.me/submissions/44f0cc5b-8499-4f1b-9491-da4ec72d75aa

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
namespace UpperTheory.V.Af.CohB
theorem _root_.solution (p : X → Y) (hp : ∀ (γ : Γ) x, p (γ • x) = γ • p x) (y : Y) {d : ℕ} (ξ : Γ →* Matrix (Fin d) (Fin d) ℂ)
    (f : X → Fin d → ℂ) (g : Γ) (x : ↥(fib p hp y)) : (toCo p hp y ξ f).1 g x = ξ g *ᵥ f (g⁻¹ • x.1) := rfl
end UpperTheory.V.Af.CohB
