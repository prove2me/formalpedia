-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SD.chiW_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:08:39.616355+00:00
-- url     : https://prove2.me/submissions/dece9b7e-0a4c-4f46-a49a-f680d075dbaf

import Definitions.hex_71.hex_ed.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocForm
import Definitions.hex_f9.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Imports
import Definitions.hex_85.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepMVal
import Definitions.hex_b8.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ChiWPf
import Definitions.hex_4e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryMultiplicativeEqArgPowStatement
import Definitions.hex_6a.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocOpMMLaw
import Theorems.hex_ff.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_mul
import Theorems.hex_36.hex_20.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_cont
import Theorems.hex_ce.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_norm
import Theorems.hex_e5.hex_77.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_pos
import Theorems.hex_43.hex_f7.Thm_GlobalTheory_T_continuous_unitary_multiplicative_eq_arg_pow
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.SD
theorem _root_.solution (w : InfinitePlace F) : ∃ k : ℤ, ∀ z : ℂ, z ≠ 0 → d.chiW w z = (z / (‖z‖ : ℂ)) ^ k :=
  GlobalTheory.T.continuous_unitary_multiplicative_eq_arg_pow (d.chiW w) (d.chiW_mul w) (d.chiW_cont w) (d.chiW_norm w) (d.chiW_pos w)
end PositivityTheory.SiegelWeilFormula.SD
