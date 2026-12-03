-- Prove2me | solution 1 for Formalism.IndefR.Conj.labOf_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:24:04.103036+00:00
-- url     : https://prove2.me/submissions/7bebe9bb-ba5a-4e05-a238-4378119c4c92

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Theorems.hex_ea.hex_ab.Thm_Formalism_IndefR_Conj_isLabOf_base
import Theorems.hex_88.hex_1b.Thm_Formalism_IndefR_Conj_labOf_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Conj
theorem _root_.solution (hU : LabUnique D) : labOf (D := D) D.what₂.embLL = baseLab D :=
  hU _ _ _ (labOf_spec ⟨_, isLabOf_base⟩) isLabOf_base
end Formalism.IndefR.Conj
