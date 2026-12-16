-- Prove2me | solution 1 for GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_pureA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:40.440508+00:00
-- url     : https://prove2.me/submissions/e2ada1dd-0c4b-4042-8168-4d94e63ce08d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamily
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.ThetaKernelDeriv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {M : Model σ Y W} {χY χW : Chr F E} {om : Rep σ Y W}
  {r s r' s' : ℕ}
namespace GlobalTheory.ThetaKernelDeriv
theorem _root_.solution (hB : ThetaBasic) (hP : IsPair B M χY χW om r s r' s')
    {φ : (Fin n × Fin d → Af F) → ℂ} (hφ : φ ∈ SB (Fin n × Fin d → Af F)) (f : ℝ → SInf F (Fin n × Fin d))
    (f₁ : SInf F (Fin n × Fin d)) (hf : Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 f₁)) (g : UA σ Y.J)
    (h : UA σ W.J) :
    HasDerivAt (fun t : ℝ => theta om (pureA F (f t) φ) g h) (theta om (pureA F f₁ φ) g h) 0 := by
  have hc : Continuous (thetaLinAt hP hφ g h) := (hB F E σ B n d Y W M χY χW om r s r' s' hP).2 φ hφ g h
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t : ℝ, slope (fun t : ℝ => theta om (pureA F (f t) φ) g h) 0 t = thetaLinAt hP hφ g h (t⁻¹ • (f t - f 0)) := by
    intro t
    rw [slope_def_module, map_smul, map_sub, sub_zero]
    rfl
  rw [show slope (fun t : ℝ => theta om (pureA F (f t) φ) g h) 0 = fun t => thetaLinAt hP hφ g h (t⁻¹ • (f t - f 0)) from funext e]
  exact (hc.tendsto f₁).comp hf
end GlobalTheory.ThetaKernelDeriv
