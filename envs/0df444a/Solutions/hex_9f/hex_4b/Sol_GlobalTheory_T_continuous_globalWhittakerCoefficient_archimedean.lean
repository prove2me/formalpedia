-- Prove2me | solution 1 for GlobalTheory.T.continuous_globalWhittakerCoefficient_archimedean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:59.933477+00:00
-- url     : https://prove2.me/submissions/45f38cd9-b198-4b5c-b7a8-594a577eeaf0

import Mathlib
import Definitions.hex_33.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlobalWhittakerCoefficientArchimedean
import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_d2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlobalWhittakerCoefficientArchimedeanStatement
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_JSW_continuous_whit_infGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsAutForm φ → ∀ g h : GA E a, Continuous (fun y : GL (Fin a) (Cinf E) => GlobalTheory.JSW.whit φ.1 (g * infGL E a y * h)) := by
  first | exact @GlobalTheory.JSW.continuous_whit_infGL | exact GlobalTheory.JSW.continuous_whit_infGL | (intros; apply GlobalTheory.JSW.continuous_whit_infGL <;> assumption)
end _root_.GlobalTheory.T
