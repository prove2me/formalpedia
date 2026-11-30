-- Prove2me | solution 1 for GlobalTheory.TraceClasses.mem_classes_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:32.217663+00:00
-- url     : https://prove2.me/submissions/240e02e0-43a6-4642-992b-0813e33071f3

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_5e.hex_2e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfReciprocalLocalField_Isometric_of_norm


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
theorem _root_.solution (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] (G : Matrix (Fin r) (Fin r) E)
    (x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ) : (x : NormClass P k) ∈ classes P k G ↔ Isometric P k G x := by
  refine ⟨?_, fun h => ⟨x, rfl, h⟩⟩
  rintro ⟨y, hy, h⟩
  have := Isometric.of_norm P k (QuotientGroup.eq.1 hy) h
  rwa [mul_inv_cancel_left] at this
end GlobalTheory.TraceClasses
