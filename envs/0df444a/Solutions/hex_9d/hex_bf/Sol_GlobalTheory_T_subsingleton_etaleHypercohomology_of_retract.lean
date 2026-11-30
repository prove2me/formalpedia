-- Prove2me | solution 1 for GlobalTheory.T.subsingleton_etaleHypercohomology_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:49.12922+00:00
-- url     : https://prove2.me/submissions/e69f1acc-0069-4caf-b116-a537a1f4486a

import Mathlib
import Definitions.hex_33.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonEtaleHypercohomologyOfRetract
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonEtaleHypercohomologyOfRetractStatement
import Theorems.hex_3c.hex_40.Thm_GlobalTheory_EtC_RetractAcyc_subsingleton_of_retract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M M' : Shv R) (i : M ⟶ M') (r : M' ⟶ M), i ≫ r = 𝟙 M → ∀ (K : Cx R) (n : ℤ), Subsingleton (HK R K M' n) → Subsingleton (HK R K M n) := by
  first | exact @GlobalTheory.EtC.RetractAcyc.subsingleton_of_retract | exact GlobalTheory.EtC.RetractAcyc.subsingleton_of_retract | (intros; apply GlobalTheory.EtC.RetractAcyc.subsingleton_of_retract <;> assumption)
end _root_.GlobalTheory.T
