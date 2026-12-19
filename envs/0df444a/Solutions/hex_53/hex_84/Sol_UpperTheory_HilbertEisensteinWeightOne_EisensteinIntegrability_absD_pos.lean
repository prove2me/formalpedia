-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability.absD_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T19:20:30.638333+00:00
-- url     : https://prove2.me/submissions/9a7f8f53-2395-4235-b691-cd9ea8c6e36c

import Definitions.hex_45.hex_24.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContinuousPInfApply
import Definitions.hex_08.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContinuousPInfCoord
import Definitions.hex_aa.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleSectionMul
import Definitions.hex_d9.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_InvMulVecScalarMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap nonZeroDivisors Classical Pointwise
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published NumberField.mixedEmbedding
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability
theorem _root_.solution (g : GA F 2) : 0 < absD g := (IdeleGroup.ideleModule F (Matrix.GeneralLinearGroup.det g)).2
end UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability
