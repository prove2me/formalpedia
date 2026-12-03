-- Prove2me | solution 1 for GlobalTheory.SepCech.ringCocone_isColimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:58:11.827698+00:00
-- url     : https://prove2.me/submissions/f59f64ad-ca79-4fd8-84e2-818f5324938c

import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_6b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitFiniteSubextensionRingCocone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.SepCech
namespace GlobalTheory.SepCech
theorem _root_.solution (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] :
    Nonempty (IsColimit (ringCocone K Ω)) := by
  haveI : ReflectsColimitsOfShape (FinSub K Ω) (forget CommRingCat.{0}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget CommRingCat.{0}) ?_⟩
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    change Ω at x
    have hx : _root_.IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    haveI := IntermediateField.adjoin.finiteDimensional hx
    exact ⟨⟨IntermediateField.adjoin K {x}, inferInstance⟩,
      ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩, rfl⟩
  · intro i j xi xj h
    refine ⟨⟨i.1 ⊔ j.1, by haveI := i.2; haveI := j.2; infer_instance⟩,
      homOfLE (le_sup_left (a := i.1)), homOfLE (le_sup_right (b := j.1)), ?_⟩
    apply Subtype.ext
    exact h
end GlobalTheory.SepCech
