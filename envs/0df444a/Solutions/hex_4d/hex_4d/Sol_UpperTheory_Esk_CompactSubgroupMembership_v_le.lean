-- Prove2me | solution 1 for UpperTheory.Esk.CompactSubgroupMembership.v_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:27:11.006345+00:00
-- url     : https://prove2.me/submissions/3fa6c3b0-0fc6-46ae-a24a-40e74f3dc479

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_91.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_44.hex_ed.Thm_UpperTheory_Esk_CompactSubgroupMembership_mem_Ov
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_35.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_mem_Ov
import Theorems.hex_d3.hex_a2.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_mem_Ov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CompactSubgroupMembership
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.Esk.CompactSubgroupMembership
theorem _root_.solution {x : Af F} (hx : x ∈ Ohat F) (w : Pl F) : Valued.v (pLoc F w x) ≤ 1 := mem_Ov.1 hx w
end UpperTheory.Esk.CompactSubgroupMembership
