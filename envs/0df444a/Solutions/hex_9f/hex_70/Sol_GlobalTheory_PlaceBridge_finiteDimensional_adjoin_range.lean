-- Prove2me | solution 1 for GlobalTheory.PlaceBridge.finiteDimensional_adjoin_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:49:57.845773+00:00
-- url     : https://prove2.me/submissions/efe419ed-b23f-41d5-b723-b35e99eb9ce0

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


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
namespace GlobalTheory.PlaceBridge
theorem _root_.solution :
    FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range c)) := by
  let b := Module.finBasis ℚ E
  have h : IntermediateField.adjoin ℚ_[l] (Set.range c) =
      IntermediateField.adjoin ℚ_[l] (Set.range fun i => c (b i)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    · apply IntermediateField.adjoin.mono
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
  rw [h]
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
end GlobalTheory.PlaceBridge
