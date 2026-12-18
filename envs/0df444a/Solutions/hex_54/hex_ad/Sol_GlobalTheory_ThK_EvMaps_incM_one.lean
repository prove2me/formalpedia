-- Prove2me | solution 1 for GlobalTheory.ThK.EvMaps.incM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:22:46.172515+00:00
-- url     : https://prove2.me/submissions/5ac09ec3-55c4-4e56-85aa-e57b47bbfcbe

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenIntertwinerModelsStatement
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlaneStatement
import Definitions.hex_1f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelTwoPlanesStatement
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTwoPlanesStatement
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroCone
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvMaps
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThK.EvMaps
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) :
    incM F (1 : Matrix (Fin n) (Fin n) E) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
end GlobalTheory.ThK.EvMaps
