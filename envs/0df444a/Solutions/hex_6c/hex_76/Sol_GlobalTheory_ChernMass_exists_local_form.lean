-- Prove2me | solution 1 for GlobalTheory.ChernMass.exists_local_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:06:08.447612+00:00
-- url     : https://prove2.me/submissions/6e1ced5b-45e8-49a1-9a02-228a0bde4831

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOrderFactorisationStatement
import Definitions.hex_1c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicSectionLocalOrderStatement
import Definitions.hex_1b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsOffOpenFinite
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurve
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_95.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOrderSum
import Theorems.hex_90.hex_62.Thm_GlobalTheory_ChernMass_sec_f_ne_zero
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_91.hex_1d.Thm_GlobalTheory_AlgChart_toV_finChart
import Theorems.hex_b8.hex_1e.Thm_GlobalTheory_AnRead_isCompatChart_finAtlas
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_96.hex_7c.Thm_GlobalTheory_T_local_section_order_factorisation
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_87.hex_e0.Thm_GlobalTheory_secOrd_eq
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernMass
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.ChernMass
theorem _root_.solution [IsIntegral X] (hX : IsArithVar p 1) (R : AnRead p σ 1)
    [CompactSpace (CxPts p σ)] {L : LB X} (φ : Weight p σ L) (s : L.Sec)
    (hs : genericPoint X ∈ nonzeroLocus s) (x : CxPts p σ) :
    ∃ ψ : OpenPartialHomeomorph (CxPts p σ) (Fin 1 → ℂ), IsCompatChart R.finAtlas ψ ∧ x ∈ ψ.source ∧
      ∃ u : (Fin 1 → ℂ) → ℂ, (∀ᶠ v in 𝓝 (ψ x), DifferentiableAt ℂ u v) ∧ u (ψ x) ≠ 0 ∧
        ∀ᶠ v in 𝓝 (ψ x), φ.locSec (secVal p σ s) x (ψ.symm v) =
          u v * (v 0 - ψ x 0) ^ secOrd φ.isLB s x.pt := by
  obtain ⟨a, ha⟩ := R.cover x
  set c := R.chart a
  have hW : x.pt ∈ L.U (pick φ.isLB x) := mem_ptsIn.1 (mem_pick φ.isLB x)
  obtain ⟨u, hu, hu0, he⟩ := GlobalTheory.T.local_section_order_factorisation k X p hX σ c _ (s.f (pick φ.isLB x))
    (sec_f_ne_zero hs hW) x ha hW
  have hc : Tendsto (FinChart.toV 1) (𝓝 (c.finChart x)) (𝓝 (c.e x)) :=
    (FinChart.toV 1).continuous.tendsto' _ _ (c.toV_finChart x)
  refine ⟨c.finChart, R.isCompatChart_finAtlas c, ha, u ∘ (EuclideanSpace.equiv (Fin 1) ℂ).symm,
    ?_, hu0, ?_⟩
  · filter_upwards [hc.eventually hu] with v hv
    exact DifferentiableAt.comp v hv (EuclideanSpace.equiv (Fin 1) ℂ).symm.differentiableAt
  · filter_upwards [hc.eventually he] with v hv
    rw [secOrd_eq φ.isLB s hW]
    exact hv
end GlobalTheory.ChernMass
