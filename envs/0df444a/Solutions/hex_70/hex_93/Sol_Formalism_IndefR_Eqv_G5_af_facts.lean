-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.af_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:50:19.896326+00:00
-- url     : https://prove2.me/submissions/52d43875-1643-4cb3-91e9-8b7bedc3bbe8

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Theorems.hex_e9.hex_24.Thm_Formalism_IndefR_Eqv_G5_ainf_secondCountable
import Theorems.hex_ea.hex_c8.Thm_Formalism_IndefR_Eqv_G5_t2Space_Ainf
import Theorems.hex_06.hex_e7.Thm_Formalism_IndefR_Eqv_G5_af_locallyCompact
import Theorems.hex_c3.hex_c7.Thm_Formalism_IndefR_Eqv_G5_finite_adeles_t2
import Theorems.hex_b9.hex_02.Thm_Formalism_IndefR_Eqv_G5_af_secondCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (F : Type) [Field F] [NumberField F] :
    T2Space (AF F) ∧ LocallyCompactSpace (AF F) ∧ SecondCountableTopology (AF F) := by
  have : T2Space (Ainf F) := t2Space_Ainf (F := F)
  have : SecondCountableTopology (Ainf F) := ainf_secondCountable (F := F)
  have : T2Space (Af F) := finite_adeles_t2 (F := F)
  have : LocallyCompactSpace (Af F) := af_locallyCompact (F := F)
  have : SecondCountableTopology (Af F) := af_secondCountable (F := F)
  exact ⟨inferInstanceAs (T2Space (Ainf F × Af F)), inferInstanceAs (LocallyCompactSpace (Ainf F × Af F)),
    inferInstanceAs (SecondCountableTopology (Ainf F × Af F))⟩
end Formalism.IndefR.Eqv.G5
