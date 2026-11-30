-- Prove2me | solution 1 for GlobalTheory.TraceClasses.invol_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:12:31.413148+00:00
-- url     : https://prove2.me/submissions/727749a5-2c48-46a6-8313-06af2a64585e

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfReciprocalLocalField_invol_algebraMap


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
include hθ
namespace GlobalTheory.TraceClasses
theorem _root_.solution : invol P (algebraMap E (Fld P) θ) = -algebraMap E (Fld P) θ := by
  rw [invol_algebraMap, hθ, map_neg]
end GlobalTheory.TraceClasses
