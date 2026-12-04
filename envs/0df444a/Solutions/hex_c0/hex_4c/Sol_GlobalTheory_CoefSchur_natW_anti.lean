-- Prove2me | solution 1 for GlobalTheory.CoefSchur.natW_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:10.120591+00:00
-- url     : https://prove2.me/submissions/4e8db9f7-0dc9-4d9c-9b8a-71a123a1c200

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleLeSpanExtremalTranslatesStatement
import Definitions.hex_76.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylTensorCoefSpaceLeSpanPureTensorsStatement
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylTensorCoefSpaceEndomorphismPreservesTorusWeiStatement
import Definitions.hex_58.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceCoefficientSpaceEqExtremalTensorLineStatement
import Definitions.hex_e5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpaceEndomorphismScalarSchur
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.CoefSchur
namespace GlobalTheory.CoefSchur
theorem _root_.solution {n : ℕ} (lam : DomWeight n) : Antitone lam.natW := by
  intro i j hij
  have := lam.anti hij
  unfold DomWeight.natW
  omega
end GlobalTheory.CoefSchur
