-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HandIAdd.whitTAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:45.367072+00:00
-- url     : https://prove2.me/submissions/28eb5867-7a41-4836-870f-7da1508a6898

import Definitions.hex_73.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SphericalBigCell_IsLocallyConstantFinprod
import Definitions.hex_67.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SphericalBigCell_HeightInt
import Definitions.hex_13.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfTsumEnormLtTop
import Definitions.hex_56.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvSubtypeSum
import Definitions.hex_a4.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralContinuous
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_04.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartz
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_87.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacOfMemSchwartzA
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompChar
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
import Definitions.hex_4d.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SphericalBigCell_IfrBAddOfWeilThetaConvergence
import Theorems.hex_b5.hex_85.Thm_PositivityTheory_PfSWUS_HandIAdd_mem_schwartzA_of_isMonoFock
import Theorems.hex_c7.hex_3b.Thm_PositivityTheory_PfSWUS_HandIAdd_whitT_finset_sum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_74.hex_e1.Thm_GlobalTheory_ResAniso_VacSchwartz_realPar_ne_zero
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_d9.hex_9f.Thm_PositivityTheory_PfSWUS_HUnfold_unfold
import Theorems.hex_d9.hex_04.Thm_PositivityTheory_PfSWUS_HandIAdd_integrable_npow_height
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HandIAdd
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.IwaAd
variable {D : D7}
namespace PositivityTheory.PfSWUS.HandIAdd
theorem _root_.solution : WhitTAdd := by
  intro D n V ψ χ θ μ ω H l s ν Φ hS hR lam 𝓖 nb hCD w hw β hβ a g N φs hφs
  have hl : ∀ τ, l τ ≠ 0 := GlobalTheory.ResAniso.VacSchwartz.realPar_ne_zero D θ hS.hθ ψ hS.hψ l hS.hl
  have hmem : ∀ j, φs j ∈ schwartzA θ V.rank n := fun j => mem_schwartzA_of_isMonoFock hl hS.hs (hφs j)
  obtain ⟨𝓕, hμ⟩ := hS.hμ
  refine ⟨((V.rank : ℝ) + n) / 2, fun z hz => ?_⟩
  have hre : (z - s0 V n - (n : ℂ) / 2).re = z.re - (V.rank : ℝ) / 2 := by
    have e : z - s0 V n - (n : ℂ) / 2 = z - (((V.rank : ℝ) / 2 : ℝ) : ℂ) := by
      unfold s0; push_cast; ring
    rw [e, Complex.sub_re, Complex.ofReal_re]
  have hs' : (n : ℝ) / 2 < (z - s0 V n - (n : ℂ) / 2).re := by rw [hre]; linarith
  have hint0 := integrable_npow_height hS.hψ hS.hH hCD hw β hβ hs' g
  have hexp : z - s0 V n - (n : ℂ) / 2 + (n : ℂ) / 2 = z - s0 V n := by ring
  rw [hexp] at hint0
  exact whitT_finset_sum hS.hψ hS.hθ hμ lam nb w H _ g z hint0 φs hmem
end PositivityTheory.PfSWUS.HandIAdd
