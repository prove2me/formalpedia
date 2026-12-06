-- Prove2me | solution 1 for P2M_UpperTheory_V_Cm_uC__C_38740bdf964e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:49:38.969481+00:00
-- url     : https://prove2.me/submissions/d5a2ef2b-e378-47ef-af49-d5f64bbebab4

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_d1.hex_ac.Thm_P2M_UpperTheory_V_Cm_uTC___eb0d1e2326fa
import Theorems.hex_c5.hex_01.Thm_UpperTheory_V_Cm_uC_tmul
import Theorems.hex_ff.hex_19.Thm_P2M_UpperTheory_V_Cm__C_apply_0e85115abc9d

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
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (X : Lie E a) : uC E a (ιC E a X) = lie E a X := by rw [ιC_apply, uC_tmul, one_smul, uTC_ι]
end UpperTheory.V.Cm
