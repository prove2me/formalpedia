-- Prove2me | solution 1 for GlobalTheory.KerConjMean.conjTopK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:30.759482+00:00
-- url     : https://prove2.me/submissions/30bae1dd-51fe-4e8c-827b-26a2db96cd5f

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_d3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientModelTopClassesMapStatement
import Definitions.hex_2d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianGrowthConjTorsionTranslatesVacuumStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBoundStatement
import Definitions.hex_58.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyParameterSizesTestChoicesStatement
import Definitions.hex_52.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTopBoundOfInputs
import Theorems.hex_c8.hex_9d.Thm_GlobalTheory_KerConjMean_main_of
import Theorems.hex_7c.hex_2a.Thm_GlobalTheory_T_coefficient_model_top_classes_map
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_T_eventually_parameterSizes_testChoices
import Theorems.hex_e8.hex_66.Thm_GlobalTheory_T_exists_const_jetOperatorNorm_cauchyBound
import Theorems.hex_b5.hex_4a.Thm_GlobalTheory_T_gaussianGrowth_conj_torsionTranslates_vacuum
import Theorems.hex_a6.hex_74.Thm_PI_EagonNorthcottZ_main_of
import Theorems.hex_b3.hex_fa.Thm_PI_SSU_main_of
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
noncomputable section
open GlobalTheory GlobalTheory.KerConjMean
namespace GlobalTheory.KerConjMean
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → ∀ C1 : ℝ, 0 < C1 → BigC fun _ ch C b => ConjTopAt ch C b C1 :=
  main_of GlobalTheory.T.coefficient_model_top_classes_map GlobalTheory.T.gaussianGrowth_conj_torsionTranslates_vacuum GlobalTheory.T.exists_const_jetOperatorNorm_cauchyBound GlobalTheory.T.eventually_parameterSizes_testChoices
end GlobalTheory.KerConjMean
