-- Prove2me | solution 1 for GlobalTheory.CharLocProd.val_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:28:27.987368+00:00
-- url     : https://prove2.me/submissions/bb2040aa-a22a-47a1-aad8-b55cbf3aef97

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CharLocProd
namespace GlobalTheory.CharLocProd
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (a : E) :
    Valued.v (algebraMap E (P.adicCompletion E) a) = P.valuation E a :=
  P.valuedAdicCompletion_eq_valuation' a
end GlobalTheory.CharLocProd
