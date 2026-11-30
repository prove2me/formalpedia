-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tnsCoord_symm_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:11.189151+00:00
-- url     : https://prove2.me/submissions/f1a3ae93-7bfe-4360-8514-ff145e155014

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Theorems.hex_fe.hex_a7.Thm_Formalism_IndefR_Eqv_G5_tns_isTopologicalAddGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tns_isModuleTopology
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution : Continuous (tnsCoord b).symm := by
  haveI : IsTopologicalAddGroup (AF F ⊗[F] E) := tns_isTopologicalAddGroup
  haveI : ContinuousSMul (AF F) (AF F ⊗[F] E) := by
    first
      | exact IsModuleTopology.toContinuousSMul (AF F) (AF F ⊗[F] E)
      | exact IsModuleTopology.toContinuousSMul (R := AF F)
      | infer_instance
  first
    | exact IsModuleTopology.continuous_of_linearMap (R := AF F) (tnsCoord b).symm.toLinearMap
    | exact IsModuleTopology.continuous_of_linearMap (tnsCoord b).symm.toLinearMap
end Formalism.IndefR.Eqv.G5
