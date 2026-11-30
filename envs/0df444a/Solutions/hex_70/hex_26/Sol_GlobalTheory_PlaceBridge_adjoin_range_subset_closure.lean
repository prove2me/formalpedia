-- Prove2me | solution 1 for GlobalTheory.PlaceBridge.adjoin_range_subset_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:21.378589+00:00
-- url     : https://prove2.me/submissions/a3c07ec2-1e88-4060-a8dc-1059beb80add

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [NumberField E] (c : E →+* PadicAlgCl l)
omit [NumberField E]
namespace GlobalTheory.PlaceBridge
theorem _root_.solution :
    (IntermediateField.adjoin ℚ_[l] (Set.range c) : Set (PadicAlgCl l)) ⊆ closure (Set.range c) := by
  let S : Subfield (PadicAlgCl l) := c.fieldRange.topologicalClosure
  have hS : (S : Set (PadicAlgCl l)) = closure (Set.range c) := rfl
  have hq : ∀ x : ℚ_[l], algebraMap ℚ_[l] (PadicAlgCl l) x ∈ S := fun x => by
    refine (Padic.denseRange_ratCast l).induction_on
      (p := fun x => algebraMap ℚ_[l] (PadicAlgCl l) x ∈ S) x ?_ fun q => ?_
    · exact isClosed_closure.preimage (continuous_algebraMap ℚ_[l] (PadicAlgCl l))
    · rw [map_ratCast]
      exact SubfieldClass.ratCast_mem _ _
  have : IntermediateField.adjoin ℚ_[l] (Set.range c) ≤ S.toIntermediateField hq := by
    rw [IntermediateField.adjoin_le_iff]
    exact subset_closure
  exact this
end GlobalTheory.PlaceBridge
