-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.fv_locallyCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:55.369888+00:00
-- url     : https://prove2.me/submissions/6a098690-091f-4d34-a762-2189baff19dd

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable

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
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (Fv F v) := by
  have hc : IsCompact ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    PI.IntAdCpctOpenWork.isCompact_adicCompletionIntegers v
  have ho : IsOpen ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    Valued.isOpen_valuationSubring _
  exact hc.locallyCompactSpace_of_mem_nhds_of_addGroup (ho.mem_nhds (zero_mem _))
end Formalism.IndefR.Eqv.G5
