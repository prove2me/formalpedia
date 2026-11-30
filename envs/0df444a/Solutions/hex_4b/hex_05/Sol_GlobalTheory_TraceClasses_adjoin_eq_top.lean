-- Prove2me | solution 1 for GlobalTheory.TraceClasses.adjoin_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:25:45.900267+00:00
-- url     : https://prove2.me/submissions/63bf8203-77e2-4689-bf21-cb889c3c9a84

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_a9.hex_4a.Thm_GlobalTheory_TraceClasses_exists_add_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ)
include h0 hθ
namespace GlobalTheory.TraceClasses
theorem _root_.solution : Algebra.adjoin (plus P) (Set.range (algebraMap E (Fld P))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, b, rfl⟩ := exists_add_mul P h0 hθ y
  exact add_mem (Subalgebra.algebraMap_mem _ a)
    (mul_mem (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin ⟨θ, rfl⟩))
end GlobalTheory.TraceClasses
