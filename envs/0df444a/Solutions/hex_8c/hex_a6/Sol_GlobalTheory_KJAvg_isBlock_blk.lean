-- Prove2me | solution 1 for GlobalTheory.KJAvg.isBlock_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:11.149175+00:00
-- url     : https://prove2.me/submissions/75d10a9c-a403-4e06-824d-9a1bac4ffdb8

import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BranchingMultiplicityOneUnitaryFamiliesStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneousStatement
import Definitions.hex_77.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAverageTranslateEqSmulBranchingMap
import Theorems.hex_f5.hex_b7.Thm_GlobalTheory_KJAvg_blk_castSucc
import Theorems.hex_76.hex_dd.Thm_GlobalTheory_KJAvg_blk_castSucc_last
import Theorems.hex_06.hex_35.Thm_GlobalTheory_KJAvg_blk_last
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ec.hex_61.Thm_Formalism_FourierDecayAlt_P_LastBlockReversal_blk_last
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.KJAvg
open GlobalTheory.BranchFormula
namespace GlobalTheory.KJAvg
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : IsBlock (rfl : n + 1 = n + 1) (blk A) A 1 := by
  refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
  · exact blk_castSucc A a b
  · exact blk_castSucc_last A a
  · exact blk_last A
end GlobalTheory.KJAvg
