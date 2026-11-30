-- Prove2me | solution 1 for GlobalTheory.TraceClasses.exists_unitOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:12:32.466232+00:00
-- url     : https://prove2.me/submissions/36392aea-e985-4718-842b-5aeb77fb1dd3

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
namespace GlobalTheory.TraceClasses
theorem _root_.solution (q : NormClass P (maximalRealSubfield E)) : ∃ t, (unitOf P (maximalRealSubfield E) t : NormClass P (maximalRealSubfield E)) = q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨Units.map (Algebra.TensorProduct.lid (maximalRealSubfield E) (plus P)).toMonoidHom x, congrArg _ (Units.ext ?_)⟩
  exact (Algebra.TensorProduct.lid (maximalRealSubfield E) (plus P)).symm_apply_apply x
end GlobalTheory.TraceClasses
