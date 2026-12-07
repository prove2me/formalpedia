-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_isSmModOn_constAlong_e9ab363d3aba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:57:51.993601+00:00
-- url     : https://prove2.me/submissions/0e4518dd-5ff9-4213-b6f3-1fa0ad767833

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_0f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlagStatement
import Definitions.hex_63.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedRealLineDerivUnitaryAdelicStatement
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealOneParamProductChartAdelicUnitaryStatement
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivRealOneParamProductLevelStatement
import Definitions.hex_89.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFamiStatement
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermModerateGrowthInherited
import Theorems.hex_1a.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_isSmModOn_constTermOn_054e82bce7d8
import Theorems.hex_7a.hex_59.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_parFlag_le_of_subset_c3babc72df45
import Theorems.hex_3f.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_top_mono_77e3b980fb37
import Theorems.hex_41.hex_a1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_lt_top_iff_c15228afcdd2
import Theorems.hex_ba.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_leftGrp_eq_d61b8eefe899
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_Vol_cmData_isCMExt_and_gram_isHermND
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_TieStd_stdPar_eq_flag
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstMod
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConstMod
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E), GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ S T : Finset (Fin m), S ⊆ T → T.Nonempty → ∀ φ c : GA D V → ℂ, IsSmModOn D.sp.cm.sig V.gram (leftSub V X Y S : Set (GA D V)) φ → IsConstAlong D.sp.cm.sig V.gram X T φ c → IsSmModOn D.sp.cm.sig V.gram (leftSub V X Y T : Set (GA D V)) c ∧ ∀ l : List (ℝ → GA D V), (∀ γ ∈ l, GlobalTheory.SiegelSet.IsRealLine D.sp.cm.sig V.gram γ) → IsConstAlong D.sp.cm.sig V.gram X T (l.foldr GlobalTheory.SiegelSet.lineDer φ) (l.foldr GlobalTheory.SiegelSet.lineDer c) := by
  intro D V m X Y hW S T hST _ φ c hφ hc
  obtain ⟨h, hJ'⟩ := GlobalTheory.Mem.Vol.cmData_isCMExt_and_gram_isHermND D.host.F D.host.E D.sp.cm
  have hJ := hJ' V
  obtain ⟨hu, -, -⟩ := GlobalTheory.TieStd.stdPar_eq_flag _ _ D.sp.cm.sig h _ V.gram hJ m X Y hW T (top T) (top_le T) (lt_top_iff T)
    (fun i : Fin (top T) => (T.filter (· < Fin.castLE (top_le T) i)).card) fun _ => rfl
  have hC := GlobalTheory.UAut.isIsoCols_of_isWittFrame hW (GlobalTheory.SiegelSet.sigma_sigma h) hJ (top_le T)
  have hc' : GlobalTheory.UAut.IsConstTermOn D.sp.cm.sig V.gram (GlobalTheory.UAut.unipFlag D.sp.cm.sig V.gram (X.submatrix id (Fin.castLE (top_le T)))
      (fun i : Fin (top T) => (T.filter (· < Fin.castLE (top_le T) i)).card)) φ c := hu ▸ hc
  have hΓ : ((GlobalTheory.AdelicU.ratPts D.sp.cm.sig V.gram ⊓ GlobalTheory.UAut.parFlag D.sp.cm.sig V.gram (X.submatrix id (Fin.castLE (top_le T)))
      (fun i : Fin (top T) => (T.filter (· < Fin.castLE (top_le T) i)).card) : Subgroup (GA D V)) : Set (GA D V)) ⊆
      (leftSub V X Y S : Set (GA D V)) := by
    intro p hp
    have e := leftGrp_eq h hJ hW S
    have : p ∈ GlobalTheory.UAut.leftGrp D.sp.cm.sig V.gram (X.submatrix id (Fin.castLE (top_le S)))
        (fun i : Fin (top S) => (S.filter (· < Fin.castLE (top_le S) i)).card) :=
      Subgroup.mem_sup_right ⟨hp.1, parFlag_le_of_subset X hST (top_le S) (top_le T) (top_mono hST) (lt_top_iff S) hp.2⟩
    rw [e] at this
    exact this
  obtain ⟨r1, r2⟩ := isSmModOn_constTermOn h hJ _ hC hΓ hφ hc'
  refine ⟨?_, fun l hl => ?_⟩
  · have e : (leftSub V X Y T : Subgroup (GA D V)) = GlobalTheory.UAut.leftGrp D.sp.cm.sig V.gram (X.submatrix id (Fin.castLE (top_le T)))
        (fun i : Fin (top T) => (T.filter (· < Fin.castLE (top_le T) i)).card) := (leftGrp_eq h hJ hW T).symm
    rw [e]
    exact r1
  · have := r2 l hl
    rw [← hu] at this
    exact this
end GlobalTheory.CompanionTheory.Hypotheses₂.ConstMod
