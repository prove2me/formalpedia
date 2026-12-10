-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeightNu.lower_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T12:18:36.045487+00:00
-- url     : https://prove2.me/submissions/27114442-afef-4923-b4ef-17379a2c6c32

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompChar
import Definitions.hex_13.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylUnipotentIwasawaHeight
import Theorems.hex_33.hex_a4.Thm_GlobalTheory_CompanionTheory_HeightNu_exists_blocks
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_CompanionTheory_HeightNu_absA_det_ad
import Theorems.hex_bf.hex_82.Thm_GlobalTheory_CompanionTheory_HeightNu_levi_unip_blocks
import Theorems.hex_10.hex_0c.Thm_GlobalTheory_CompanionTheory_HeightNu_mat_w_nb
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_af.hex_81.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SectionRingIso_exists_mul
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_StdUnn_Frame_submatrix_fromBlocks_mul
import Theorems.hex_a5.hex_b5.Thm_GlobalTheory_StdUnn_Gen_mat_mul
import Theorems.hex_bc.hex_7c.Thm_GlobalTheory_StdUnn_Iwasawa_exists_mul
import Theorems.hex_64.hex_b1.Thm_GlobalTheory_StdUnn_LeftInvSect_exists_blkA
import Theorems.hex_e7.hex_ba.Thm_GlobalTheory_StdUnn_LeftInvSect_mat_mul
import Theorems.hex_97.hex_7a.Thm_GlobalTheory_StdUnn_Model_blockMatrixTwoByTwoFin_injective
import Theorems.hex_56.hex_51.Thm_GlobalTheory_StdUnn_Model_submatrix_fromBlocks_mul
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeightNu
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
namespace GlobalTheory.CompanionTheory.HeightNu
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (H : G D n → ℝ≥0), IsHeight H → ∀ (nb : hermA D n → G D n), IsNMap nb → ∀ w : G D n, mat w = blk4 0 1 (-1) 0 → ∀ c : hermA D n, ∃ (d : GL (Fin n) (AE D)) (k : G D n) (k₁ k₂ k₃ k₄ : Mx D n n), k ∈ K D n ∧ mat k = blk4 k₁ k₂ k₃ k₄ ∧ d.1 * k₃ = -1 ∧ d.1 * k₄ = -c.1 ∧ (H (w * nb c))⁻¹ = absA D (Matrix.GeneralLinearGroup.det d) := by
  intro D n H hH nb hnb w hw c
  obtain ⟨p, hp, k, hk, e⟩ := GlobalTheory.StdUnn.Iwasawa.exists_mul D n (w * nb c)
  obtain ⟨a, ha⟩ := exists_blkA hp
  obtain ⟨b, hmp⟩ := levi_unip_blocks hp a ha
  obtain ⟨k₁, k₂, k₃, k₄, hk4⟩ := exists_blocks (mat k)
  have h2 := mat_w_nb hnb hw c
  rw [e, mat_mul, hmp, hk4, submatrix_fromBlocks_mul] at h2
  obtain ⟨-, -, h3, h4⟩ := blockMatrixTwoByTwoFin_injective h2
  rw [Matrix.zero_mul, zero_add] at h3 h4
  refine ⟨ad a, k, k₁, k₂, k₃, k₄, hk, hk4, h3, h4, ?_⟩
  rw [e, hH p hp a ha k hk, absA_det_ad]
end GlobalTheory.CompanionTheory.HeightNu
