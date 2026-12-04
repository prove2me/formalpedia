-- Prove2me | solution 1 for GlobalTheory.T.valued_map_eq_of_continuous_completionIso_extending
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:46:03.200891+00:00
-- url     : https://prove2.me/submissions/ac21a763-ef61-4bd2-bd77-e8e29779d1d3

import Mathlib
import Definitions.hex_33.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuedMapEqOfContinuousCompletionIsoExtending
import Mathlib
import Definitions.hex_be.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuedMapEqOfContinuousCompletionIsoExtendingStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_fc.Thm_GlobalTheory_CompletionIsom_valued_v_map
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E E' : Type) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E'] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E')) (i : w.adicCompletion E ≃+* w'.adicCompletion E'), Continuous i → (∀ x : E, i (algebraMap E _ x) = algebraMap E' _ (algebraMap E E' x)) → ∀ y : w.adicCompletion E, Valued.v (i y) = Valued.v y := by
  first | exact @GlobalTheory.CompletionIsom.valued_v_map | exact GlobalTheory.CompletionIsom.valued_v_map | (intros; apply GlobalTheory.CompletionIsom.valued_v_map <;> assumption)
end _root_.GlobalTheory.T
