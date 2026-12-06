-- Prove2me | solution 1 for GlobalTheory.T.serre_vanishing_first_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:29.274468+00:00
-- url     : https://prove2.me/submissions/f33b75c1-8bc2-4294-ad9e-a2069c935ff8

import Mathlib
import Definitions.hex_50.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreVanishingFirstCohomology
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_aa.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreVanishingFirstCohomologyStatement
import Theorems.hex_0c.hex_9d.Thm_GlobalTheory_CompanionTheory_GE_Step_serre_vanishing_coh_one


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
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {F : X.Modules}, IsCoherent F → ∃ n₂ : ℤ, ∀ n, n₂ ≤ n → Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ F H n) 1) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Step.serre_vanishing_coh_one | exact GlobalTheory.CompanionTheory.GE.Step.serre_vanishing_coh_one | (intros; apply GlobalTheory.CompanionTheory.GE.Step.serre_vanishing_coh_one <;> assumption)
end _root_.GlobalTheory.T
