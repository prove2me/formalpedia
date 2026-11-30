-- Prove2me | solution 1 for GlobalTheory.SmGL.IrrRep.hasFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:56:45.999189+00:00
-- url     : https://prove2.me/submissions/10c43ba0-d5d2-4a69-a072-3bf05f867f54

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable (G : Type) [Group G] [TopologicalSpace G]
attribute [instance] IrrRep.acg IrrRep.mod
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL
namespace IrrRep
theorem _root_.solution (σ : IrrRep G) : HasFiniteLength σ.ρ := by
  have φ := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ.ρ)
  haveI : IsSimpleOrder (Subrepresentation σ.ρ) := σ.irr
  haveI : Finite (Subrepresentation σ.ρ) := IsSimpleOrder.instFinite
  haveI : Finite (Submodule (MonoidAlgebra ℂ G) σ.ρ.asModule) := Finite.of_equiv _ φ.toEquiv
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_iff'.2 Finite.to_wellFoundedGT, Finite.to_wellFoundedLT⟩
end IrrRep
end GlobalTheory.SmGL
