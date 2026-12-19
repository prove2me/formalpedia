-- Prove2me | solution 1 for UpperTheory.V.Cm.isCuspForm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:47:30.196779+00:00
-- url     : https://prove2.me/submissions/7a95c6f1-d2b2-45ff-beb3-f3d1e9f9d83a

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_70.hex_26.Thm_UpperTheory_V_Cm_isStable_range
import Theorems.hex_e3.hex_65.Thm_UpperTheory_V_Fb_isStable_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
open Fb (Stab)
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (o : Op E a) {φ : Sm E a} (h : GlobalTheory.CuspRep.IsCuspForm φ) : GlobalTheory.CuspRep.IsCuspForm (act o φ) :=
  mem_range_ofCusp.1 (isStable_range o φ (mem_range_ofCusp.2 h))
end UpperTheory.V.Cm
