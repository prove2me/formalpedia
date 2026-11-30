-- Prove2me | solution 1 for P2M_Formalism_IndefR_Fin_U1_natCast_mul_apply__c4c34c158c7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:09.787971+00:00
-- url     : https://prove2.me/submissions/a47a1dc3-1b4f-47a6-b633-b1c482dd0dc4

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Theorems.hex_79.hex_b4.Thm_P2M_Formalism_IndefR_Fin_U1_natCast_apply__ccd2266095f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (N : ℕ) (z : Af F) (v : HeightOneSpectrum (𝓞 F)) :
    ((N : Af F) * z) v = (N : v.adicCompletion F) * z v := by
  rw [← natCast_apply' N v]
  rfl
end Formalism.IndefR.Fin.U1
