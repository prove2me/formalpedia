-- Prove2me | solution 1 for GlobalTheory.T.twisted_sections_finite_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:44.483737+00:00
-- url     : https://prove2.me/submissions/c54b2617-d2dd-411b-a406-09b61d8d9a74

import Mathlib
import Definitions.hex_22.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsFiniteGenerators
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_50.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsFiniteGeneratorsStatement
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_CompanionTheory_GE_TwLim_exists_compat_limit
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A), IsAdicComplete I A → ∀ {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {P : X.Modules}, IsCoherent P → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∀ n : ℤ, (∀ e, ∀ x ∈ twSecs H n (S e), ∃ y ∈ twSecs H n (S (e + 1)), x - y ∈ twPow I H n P (e + 1)) → ∃ W : Set Γ(GlobalTheory.twistZ P H n, ⊤), (∀ e, W ⊆ twSecs H n (S e)) ∧ ∀ e, ∀ x ∈ twSecs H n (S e), ∃ b ∈ W, x - b ∈ twPow I H n P (e + 1) := by
  first | exact @GlobalTheory.CompanionTheory.GE.TwLim.exists_compat_limit | exact GlobalTheory.CompanionTheory.GE.TwLim.exists_compat_limit | (intros; apply GlobalTheory.CompanionTheory.GE.TwLim.exists_compat_limit <;> assumption)
end _root_.GlobalTheory.T
