-- Prove2me | solution 1 for GlobalTheory.T.twisted_graded_generation_global_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:05:17.361839+00:00
-- url     : https://prove2.me/submissions/f7f2d3ef-f753-41f8-9ad0-d85256af9550

import Mathlib
import Definitions.hex_32.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedGradedGenerationGlobalSections
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_c2.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedGradedGenerationGlobalSectionsStatement
import Theorems.hex_e3.hex_8b.Thm_GlobalTheory_CompanionTheory_GE_Step_lifts_succ
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X) {P : X.Modules} (S : ℕ → Subobject P) (hS : ClosedSys I P S) {k : ℕ} (g : Fin k → A), (∀ i, g i ∈ I) → ∀ (hr : ∀ i, MapsDown S (toFunctions (X := X) (A := A) ⊤ (g i))) (n : ℤ) (e : ℕ), Submodule.span Γ(X, ⊤) (⋃ i, Set.range ((GlobalTheory.Twist.map (GlobalTheory.lbZPow H n) (grT (anti hS) (hr i) e)).app ⊤)) = ⊤ → Lifts I H hS n e → Lifts I H hS n (e + 1) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.lifts_succ | exact GlobalTheory.CompanionTheory.GE.Step.lifts_succ | (intros; apply GlobalTheory.CompanionTheory.GE.Step.lifts_succ <;> assumption)
end _root_.GlobalTheory.T
