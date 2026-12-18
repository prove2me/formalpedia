-- Prove2me | solution 1 for GlobalTheory.ThK.IsoComp.incM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:15:30.449977+00:00
-- url     : https://prove2.me/submissions/75803fea-df2d-4e19-b7b2-fc2131e38150

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtensionStatement
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenCompatibleStatement
import Definitions.hex_29.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsPairPlaneAdaptedGoodStatement
import Definitions.hex_15.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMapExistsSignatureModelsStatement
import Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesaw
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.IsoComp
theorem _root_.solution (k : ℕ) : incM F (1 : Matrix (Fin k) (Fin k) E) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
end GlobalTheory.ThK.IsoComp
