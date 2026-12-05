-- Prove2me | solution 1 for GlobalTheory.T.completionTensorAllRootsMap_bijective_cm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:36.541061+00:00
-- url     : https://prove2.me/submissions/d565ed36-fa96-44f5-9efc-2d7b4a1e9810

import Mathlib
import Definitions.hex_b0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletionTensorAllRootsMapBijectiveCm
import Mathlib
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CxRootsInjective
import Definitions.hex_9a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletionTensorAllRootsMapBijectiveCmStatement
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_TrEll_RealTorus_PsiAll_bijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (w : InfinitePlace F) (τ : EmbOver E w), Function.Bijective (PsiAll P τ) := by
  first | exact @GlobalTheory.TrEll.RealTorus.PsiAll_bijective | exact GlobalTheory.TrEll.RealTorus.PsiAll_bijective | (intros; apply GlobalTheory.TrEll.RealTorus.PsiAll_bijective <;> assumption)
