-- Prove2me | solution 1 for GlobalTheory.TraceClasses.isometric_tmul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:27:29.810679+00:00
-- url     : https://prove2.me/submissions/9031c636-11bb-4cd5-b877-2c0eb9afafd3

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_de.hex_16.Thm_GlobalTheory_TraceClasses_gram_tmul
import Theorems.hex_ff.hex_c2.Thm_GlobalTheory_TraceClasses_isometric_iff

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
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
namespace GlobalTheory.TraceClasses
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (t : plus P) :
    Isometric P k G (1 ⊗ₜ t) ↔ CongrOver k G (gramRat P B t) := by
  rw [isometric_iff P B, gram_tmul]
  rfl
end GlobalTheory.TraceClasses
