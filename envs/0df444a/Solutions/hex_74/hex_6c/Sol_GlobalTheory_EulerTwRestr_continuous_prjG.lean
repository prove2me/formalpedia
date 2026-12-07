-- Prove2me | solution 1 for GlobalTheory.EulerTwRestr.continuous_prjG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:16:53.622484+00:00
-- url     : https://prove2.me/submissions/6325583a-2321-43e5-95cb-aaff215e8533

import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Theorems.hex_c7.hex_94.Thm_GlobalTheory_EulerTwRestr_continuous_prjM
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTwRestr
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTwRestr
theorem _root_.solution (T : Finset (Pl E)) : Continuous (prjG E n T) :=
  Units.continuous_iff.2 ⟨(continuous_prjM T).comp Units.continuous_val,
    (continuous_prjM T).comp Units.continuous_coe_inv⟩
end GlobalTheory.EulerTwRestr
