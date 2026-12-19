-- Prove2me | solution 1 for GlobalTheory.ThKNZ.om_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:37:37.798491+00:00
-- url     : https://prove2.me/submissions/c86053a6-305d-486d-ad80-bb765712da8e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_6a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermsVanishStatement
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermConeStatement
import Definitions.hex_46.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermConeStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticNonvanishingStatement
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_77.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerPropertiesStatement
import Definitions.hex_28.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaRelevantStatement
import Definitions.hex_13.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaRelevantSoStatement
import Definitions.hex_4f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCmStatement
import Definitions.hex_2f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactorStatement
import Definitions.hex_f5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEigenFactorStatement
import Definitions.hex_34.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKNZ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKNZ
theorem _root_.solution {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) : om (1, 1) = 1 := by
  rw [← Prod.one_eq_mk, map_one]
end GlobalTheory.ThKNZ
