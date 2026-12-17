-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.LeviH.adelicConjTranspose_blockMatrixTwoByTwoFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:25:29.450616+00:00
-- url     : https://prove2.me/submissions/7bff3932-5bc9-4f39-b22a-e2eacd125803

import Definitions.hex_8c.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenOf
import Definitions.hex_c9.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCellA
import Definitions.hex_7d.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AdelicConjTransposeBlockMatrixTwoByTwoFin
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_StdUnn_Frame_blockMatrixTwoByTwoFin_transpose
import Theorems.hex_f3.hex_65.Thm_GlobalTheory_StdUnn_Frame_block_matrix_map
import Theorems.hex_9e.hex_fc.Thm_PositivityTheory_Rg_Sw_Glob_LocCellA_blockMatrixTwoByTwoFin_transpose
import Theorems.hex_76.hex_87.Thm_PositivityTheory_Rg_Sw_Glob_LocCellA_block_matrix_map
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LeviH
variable {D : D7}
namespace PositivityTheory.Rg.Sw.Glob.LeviH
theorem _root_.solution {n : ℕ} (a d : Mx D n n) : adj (blk4 a 0 0 d) = blk4 (adj a) 0 0 (adj d) := by
  unfold adj
  rw [GlobalTheory.StdUnn.Frame.block_matrix_map, GlobalTheory.StdUnn.Frame.blockMatrixTwoByTwoFin_transpose, Matrix.map_zero _ (map_zero (cA D)),
    Matrix.transpose_zero]
end PositivityTheory.Rg.Sw.Glob.LeviH
