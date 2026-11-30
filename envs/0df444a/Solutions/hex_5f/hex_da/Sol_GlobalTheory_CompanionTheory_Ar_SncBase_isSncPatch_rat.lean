-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.isSncPatch_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:25.990573+00:00
-- url     : https://prove2.me/submissions/901cc605-8fb6-4be0-8d3a-f430bd9c7c17

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase
theorem _root_.solution : IsSncPatch (Ω := ℚ) {⊤} ∅ 0 ⊤ Fin.elim0 0 := by
  have hs : Function.Surjective (algebraMap ℚ (⊤ : Subalgebra ℚ ℚ)) := fun a => ⟨a.1, Subtype.ext (by simp)⟩
  have : Subsingleton (KaehlerDifferential ℚ (⊤ : Subalgebra ℚ ℚ)) :=
    KaehlerDifferential.subsingleton_of_surjective _ _ hs
  refine ⟨(inferInstance : Algebra.FiniteType ℚ ℚ).out, ?_, le_rfl, ?_, ?_, ?_⟩
  · exact Algebra.Smooth.of_equiv Subalgebra.topEquiv.symm
  · exact linearIndependent_empty_type
  · exact Subsingleton.elim _ _
  · intro q hq
    refine ⟨⊤, rfl, fun a => ⟨fun _ => ⟨1, ?_, by simp⟩, fun _ => trivial⟩, ?_⟩
    · exact fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
    · simp
end GlobalTheory.CompanionTheory.Ar.SncBase
