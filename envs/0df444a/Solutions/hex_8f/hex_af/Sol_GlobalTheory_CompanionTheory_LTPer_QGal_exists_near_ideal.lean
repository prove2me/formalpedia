-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.QGal.exists_near_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:14.258205+00:00
-- url     : https://prove2.me/submissions/e43504ff-ce7d-47c3-98be-2acd848d931b

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.QGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
namespace GlobalTheory.CompanionTheory.LTPer.QGal
theorem _root_.solution (hϖ : ϖ ∈ S) (J : Ideal B) (m : ℕ) :
    ∃ I : Ideal S, ∀ x : S, x ∈ I ↔ Near S ϖ J m (x : B) := by
  refine ⟨Ideal.span {(⟨ϖ, hϖ⟩ : S) ^ m} ⊔ J.comap S.subtype, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine ⟨c, c.2, ?_⟩
    have hb' : (b : B) ∈ J := hb
    have e : (((c * (⟨ϖ, hϖ⟩ : S) ^ m + b : S)) : B) - ϖ ^ m * c = b := by
      push_cast; ring
    rwa [e]
  · rintro ⟨s, hs, hx⟩
    have e : x = (⟨s, hs⟩ : S) * (⟨ϖ, hϖ⟩ : S) ^ m + (x - (⟨ϖ, hϖ⟩ : S) ^ m * ⟨s, hs⟩) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))) ?_
    refine Ideal.mem_sup_right ?_
    show (((x - (⟨ϖ, hϖ⟩ : S) ^ m * ⟨s, hs⟩ : S)) : B) ∈ J
    push_cast
    exact hx
end GlobalTheory.CompanionTheory.LTPer.QGal
