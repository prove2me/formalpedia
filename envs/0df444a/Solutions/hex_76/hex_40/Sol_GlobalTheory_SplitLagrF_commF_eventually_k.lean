-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.commF_eventually_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:45.928708+00:00
-- url     : https://prove2.me/submissions/6b049c64-195f-44c0-aa00-0af2bd52f0bd

import Definitions.hex_90.hex_55.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralCompAddEquiv
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_b1.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsFinsetAnnLeK
import Definitions.hex_19.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ProfHeisLiftK
import Definitions.hex_4c.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_CommFEventuallyK
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_9a.hex_17.Thm_GlobalTheory_HeisKeepF_continuous_symplOHF_left
import Theorems.hex_a0.hex_bf.Thm_GlobalTheory_HeisKeepF_continuous_symplOHF_right
import Theorems.hex_8d.hex_63.Thm_GlobalTheory_HeisKeepF_symplOHF_smul_left
import Theorems.hex_c5.hex_49.Thm_GlobalTheory_HeisKeepF_symplOHF_smul_right
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_HeisKeepF_symplOHF_zero_left
import Theorems.hex_d1.hex_76.Thm_GlobalTheory_HeisKeepF_symplOHF_zero_right
import Theorems.hex_27.hex_65.Thm_GlobalTheory_HeisLineDiffF_symplOHF_zero_right
import Theorems.hex_e5.hex_01.Thm_GlobalTheory_HeisThetaF_continuous_symplOHF_left
import Theorems.hex_2f.hex_23.Thm_GlobalTheory_HeisThetaF_continuous_symplOHF_right
import Theorems.hex_db.hex_ca.Thm_GlobalTheory_HeisThetaF_exists_openAddSubgroup_psi_fin
import Theorems.hex_29.hex_a6.Thm_GlobalTheory_HeisThetaF_fstA_mul_idem
import Theorems.hex_a0.hex_13.Thm_GlobalTheory_HeisThetaF_smul_eq_zero_of_map_infPartF
import Theorems.hex_1f.hex_17.Thm_GlobalTheory_HeisThetaF_symplOHF_smul_left
import Theorems.hex_86.hex_41.Thm_GlobalTheory_HeisThetaF_symplOHF_smul_right
import Theorems.hex_37.hex_2d.Thm_GlobalTheory_HeisThetaF_symplOHF_zero_left
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_HeisThetaF_symplOHF_zero_right
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_ea.hex_6f.Thm_GlobalTheory_SplitVacF_fin_of_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_14.hex_35.Thm_GlobalTheory_StepData_TypeDatum_isOpen
import Theorems.hex_bd.hex_fb.Thm_GlobalTheory_ThetaLineSmoothF_symplOHF_zero_left
import Theorems.hex_cb.hex_2a.Thm_GlobalTheory_ThetaLineSmoothF_symplOHF_zero_right
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a2.hex_f6.Thm_PI_VolStabSW_HasDens_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
variable {B : Base F E}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution (hB : _root_.UpperTheory.TP.W.GoodK σ B) {e : AEF F E} (he : IsSplitIdemF σ e) (g : WOF F E nS nT) :
    ∀ᶠ y : conjHalf σ e nS nT in nhds 0, commF σ JS JT ξ₀ B.ψ g y = 1 := by
  have hψ : Continuous B.ψ := hB.std.1
  obtain ⟨K, hK⟩ := GlobalTheory.HeisThetaF.exists_openAddSubgroup_psi_fin B.ψ hψ
  let φ : WOF F E nS nT → AF F := fun u => symplOHF σ JS JT ξ₀ g u - symplOHF σ JS JT ξ₀ u g
  have hφ : Continuous φ :=
    (GlobalTheory.HeisThetaF.continuous_symplOHF_right g).sub (GlobalTheory.HeisThetaF.continuous_symplOHF_left g)
  let ρ : conjHalf σ e nS nT → Af F := fun u => (φ u.1).2
  have hρ : Continuous ρ := continuous_snd.comp (hφ.comp continuous_subtype_val)
  have h0 : ρ 0 = 0 := by
    show (symplOHF σ JS JT ξ₀ g 0 - symplOHF σ JS JT ξ₀ 0 g).2 = 0
    rw [GlobalTheory.HeisThetaF.symplOHF_zero_left, GlobalTheory.HeisThetaF.symplOHF_zero_right, sub_zero]
    rfl
  have hn : ρ ⁻¹' (K : Set (Af F)) ∈ nhds (0 : conjHalf σ e nS nT) :=
    (K.isOpen.preimage hρ).mem_nhds (by rw [Set.mem_preimage, h0]; exact K.zero_mem)
  filter_upwards [hn] with u hu
  have h1 : pairA F 1 0 • u.1 = 0 :=
    GlobalTheory.HeisThetaF.smul_eq_zero_of_map_infPartF (GlobalTheory.SplitVacF.fin_of_mem he u.2)
  have hfst : fstA F (φ u.1) = 0 := by
    rw [← GlobalTheory.HeisThetaF.fstA_mul_idem]
    show fstA F (pairA F 1 0 * (symplOHF σ JS JT ξ₀ g u.1 - symplOHF σ JS JT ξ₀ u.1 g)) = 0
    rw [mul_sub, ← GlobalTheory.HeisThetaF.symplOHF_smul_left (pairA F 1 0) u.1 g,
      ← GlobalTheory.HeisThetaF.symplOHF_smul_right (pairA F 1 0) g u.1, h1, GlobalTheory.HeisThetaF.symplOHF_zero_left,
      GlobalTheory.HeisThetaF.symplOHF_zero_right, sub_zero, map_zero]
  have hφu : φ u.1 = pairA F 0 (ρ u) := Prod.ext hfst rfl
  show B.ψ (φ u.1) = 1
  rw [hφu]
  exact hK _ hu
end GlobalTheory.SplitLagrF
