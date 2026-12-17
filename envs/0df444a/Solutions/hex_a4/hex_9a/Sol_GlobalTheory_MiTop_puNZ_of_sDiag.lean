-- Prove2me | solution 1 for GlobalTheory.MiTop.puNZ_of_sDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:52:07.408183+00:00
-- url     : https://prove2.me/submissions/d63c56cb-34ea-427c-9597-2cec9d62a33e

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_61.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueDOfTruePack
import Definitions.hex_6b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamShareOfFreeT
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamBigOfRamShare
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HdNumbers
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagCorollary
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeWindow
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiveLeHalfKfk
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerPuLeHsDev
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConstantsExistForBundleStatement
import Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembersStatement
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonvanishingFromTruePack
import Theorems.hex_bd.hex_48.Thm_GlobalTheory_MiTop_puNZ_at
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_b8.hex_53.Thm_GlobalTheory_Core_Rk_diag_corollary
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_Core_Rk_hd_numbers
import Theorems.hex_26.hex_2a.Thm_GlobalTheory_Core_Rk_levelPrime_window
import Theorems.hex_bb.hex_be.Thm_GlobalTheory_Core_Rk_ramBig_of_ramShare
import Theorems.hex_b8.hex_2b.Thm_GlobalTheory_Core_Rk_ramShare_of_trueD
import Theorems.hex_43.hex_41.Thm_GlobalTheory_Core_Rk_two_eDiag_lt
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MiTop
open GlobalTheory.Core.Rk
namespace GlobalTheory.MiTop
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) {C C' Cl Cg cb Cu cT CT : ℝ} (hC : 1 ≤ C) (hCG : C + 1 ≤ large₂.CGam) (hD : TrueD D)
    (hH : GlobalTheory.Core.Rk.HD D large₂.sc.L C' Cl Cg cb Cu cT CT) (hmu : ∀ u, RankMu D u) (hS : ∀ u, SDiag D u large₂.sc.L C) : PuNZ D := by
  intro u
  obtain ⟨hm, hT, hd, -⟩ := hd_numbers D u _ C' Cl Cg cb Cu cT CT hH
  have hG : Real.log (D.mem u).A.GamP = large₂.CGam * mfL D large₂.sc.L := by rw [large₂.Gam_eq u]; unfold mfL; ring
  have hw : 1 + 2 * C * mfL D large₂.sc.L ≤ 2 * Real.log (D.mem u).A.GamP := by rw [hG]; nlinarith
  have hCm : 5 ≤ C * mfL D large₂.sc.L := by nlinarith
  have hdiag := diag_corollary.2.1 D u _ C (by linarith) (hS u) ((levelPrime_window D u).2.2 _ C (hmu u) hw)
  have hf : D.R.f ≠ 0 := by
    intro h0
    unfold mfL at hm
    rw [h0] at hm
    norm_num at hm
  have hR := ramBig_of_ramShare D u (ramShare_of_trueD D u hD) hd (by omega)
  have h2 := two_eDiag_lt D u _ C hCm hT
  have h0 : 0 ≤ eDiag D large₂.sc.L C := by unfold eDiag; positivity
  exact puNZ_at D u _ _ hdiag hR (by linarith) hd
end GlobalTheory.MiTop
