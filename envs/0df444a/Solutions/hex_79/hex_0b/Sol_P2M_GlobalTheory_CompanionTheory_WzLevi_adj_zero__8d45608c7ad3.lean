-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_WzLevi_adj_zero__8d45608c7ad3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:22.033218+00:00
-- url     : https://prove2.me/submissions/7ec90864-ca6a-4b5e-928d-2d4af0a09e4e

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompChar
import Definitions.hex_54.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivariance
import Theorems.hex_c9.hex_15.Thm_GlobalTheory_CompanionTheory_IwaAd_levi_mem_P
import Theorems.hex_12.hex_0b.Thm_GlobalTheory_CompanionTheory_PcB_blockMatrix_multiply
import Theorems.hex_33.hex_86.Thm_GlobalTheory_CompanionTheory_PcB_blockMatrix_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_2c.hex_60.Thm_GlobalTheory_SplitOnto_adj_add
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_StdUnn_Frame_block_matrix_one
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_StdUnn_Frame_submatrix_fromBlocks_mul
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_StdUnn_Model_block_matrix_one
import Theorems.hex_56.hex_51.Thm_GlobalTheory_StdUnn_Model_submatrix_fromBlocks_mul
import Theorems.hex_04.hex_72.Thm_GlobalTheory_UnitarySplit_adj_add
import Theorems.hex_5c.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_PcB_blockMatrix_add__fe23357eb903
import Theorems.hex_f1.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_PcB_mat_mul__6cc775ba4caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_add



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WzLevi
open GlobalTheory.StdUnn.Model (submatrix_fromBlocks_mul block_matrix_one)
open GlobalTheory.CompanionTheory.PcB (blockMatrix_multiply blockMatrix_add' blockMatrix_one mat_mul')
open GlobalTheory.CompanionTheory.IwaAd (levi_mem_P adj_mul_adj_inv adj_inv_mul_adj)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.WzLevi
theorem _root_.solution {k l : ℕ} : adj (0 : Mx D k l) = 0 := by
  have h := adj_add (0 : Mx D k l) 0
  rw [add_zero] at h
  exact left_eq_add.1 h
end GlobalTheory.CompanionTheory.WzLevi
