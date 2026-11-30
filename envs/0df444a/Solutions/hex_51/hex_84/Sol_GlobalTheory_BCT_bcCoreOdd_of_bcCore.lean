-- Prove2me | solution 1 for GlobalTheory.BCT.bcCoreOdd_of_bcCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:54:29.355498+00:00
-- url     : https://prove2.me/submissions/e2d79b91-6e7f-4f30-b388-38b76449c7e9

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ}
namespace GlobalTheory.BCT
theorem _root_.solution : BCCore → BCCoreOdd := fun H E _ _ _ hE _ => H E hE
end GlobalTheory.BCT
