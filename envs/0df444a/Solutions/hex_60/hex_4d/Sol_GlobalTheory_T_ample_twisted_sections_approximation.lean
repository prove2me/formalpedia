-- Prove2me | solution 1 for GlobalTheory.T.ample_twisted_sections_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:51.810023+00:00
-- url     : https://prove2.me/submissions/befa8983-da74-4c3c-bff7-35deb477ec0e

import Mathlib
import Definitions.hex_68.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistedSectionsApproximation
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_3e.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistedSectionsApproximationStatement
import Theorems.hex_4f.hex_67.Thm_GlobalTheory_CompanionTheory_GE_Step_step_uniform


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
theorem _root_.solution : UniformGen → ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {P : X.Modules}, IsCoherent P → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∃ n₁ : ℤ, ∀ n, n₁ ≤ n → ∀ e, ∀ x ∈ twSecs H n (S e), ∃ y ∈ twSecs H n (S (e + 1)), x - y ∈ twPow I H n P (e + 1) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.step_uniform | exact GlobalTheory.CompanionTheory.GE.Step.step_uniform | (intros; apply GlobalTheory.CompanionTheory.GE.Step.step_uniform <;> assumption)
end _root_.GlobalTheory.T
