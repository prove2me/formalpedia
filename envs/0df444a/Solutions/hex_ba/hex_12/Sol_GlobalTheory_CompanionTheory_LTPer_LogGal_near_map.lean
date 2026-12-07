-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.near_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:59.602001+00:00
-- url     : https://prove2.me/submissions/27c370ec-803b-4864-8fb0-dc0e248d0e42

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
namespace GlobalTheory.CompanionTheory.LTPer.LogGal
theorem _root_.solution (σ : B →+* B) (hS : ∀ s ∈ S, σ s ∈ S) {J : Ideal B} (hJ : ∀ x ∈ J, σ x ∈ J)
    (hϖ : σ ϖ = ϖ) {m : ℕ} {x : B} (hx : Near S ϖ J m x) : Near S ϖ J m (σ x) := by
  obtain ⟨s, hs, hx⟩ := hx
  refine ⟨σ s, hS s hs, ?_⟩
  have := hJ _ hx
  rwa [map_sub, map_mul, map_pow, hϖ] at this
end GlobalTheory.CompanionTheory.LTPer.LogGal
