-- Prove2me | solution 1 for P2M_UpperTheory_V_Cm_ofKZ___211d27d6bc96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:37:19.769903+00:00
-- url     : https://prove2.me/submissions/3a38cd5e-5b14-4e90-9fe1-d2d4d0827243

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_e0.hex_bc.Thm_UpperTheory_V_Cm_infEmb_cptEq
import Theorems.hex_8b.hex_4e.Thm_UpperTheory_V_Fb_infEmb_cptEq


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
theorem _root_.solution (k : Kinf E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).σ (cptEq E a k) ψ) = cptRep E a k (ofKZ E a ψ) :=
  Subtype.ext (funext fun g => congrArg (fun x => ψ.1 (g * x)) (infEmb_cptEq k))
end UpperTheory.V.Cm
