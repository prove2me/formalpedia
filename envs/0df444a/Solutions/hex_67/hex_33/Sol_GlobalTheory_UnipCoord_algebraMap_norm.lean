-- Prove2me | solution 1 for GlobalTheory.UnipCoord.algebraMap_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:54.359247+00:00
-- url     : https://prove2.me/submissions/68a48300-f0c8-4c82-a9b7-58cdece36e9e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergUnipotentCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnipCoord
theorem _root_.solution {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) (z : AE F E) :
    algebraMap (AF F) (AE F E) (Algebra.norm (AF F) z) = z * cA σ z :=
  GlobalTheory.Doubling.algebraMap_norm_eq hcm z
end GlobalTheory.UnipCoord
