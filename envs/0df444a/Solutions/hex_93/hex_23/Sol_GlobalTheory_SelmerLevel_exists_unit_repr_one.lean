-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.exists_unit_repr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:04.354291+00:00
-- url     : https://prove2.me/submissions/e85a110d-40c2-4f95-82de-c3370a94953d

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [Module.Finite O O']
  {ι : Type} [Fintype ι] {b : Module.Basis ι O O'}
namespace GlobalTheory.SelmerLevel
theorem _root_.solution (b : Module.Basis ι O O') : ∃ a, IsUnit (b.repr 1 a) := by
  by_contra h
  push Not at h
  have : (1 : O') ∈ IsLocalRing.maximalIdeal O' := by
    rw [← b.sum_repr 1]
    refine Ideal.sum_mem _ fun a _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ fun hu => h a (isUnit_of_map_unit _ _ hu)
  exact this isUnit_one
end GlobalTheory.SelmerLevel
