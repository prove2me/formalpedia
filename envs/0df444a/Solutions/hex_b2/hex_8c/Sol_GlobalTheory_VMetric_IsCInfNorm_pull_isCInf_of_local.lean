-- Prove2me | solution 1 for GlobalTheory.VMetric.IsCInfNorm.pull_isCInf_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:16:27.510574+00:00
-- url     : https://prove2.me/submissions/aca99681-164d-44f9-a8cf-1698b863f516

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_c2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapEqOfMemPtsIn
import Theorems.hex_e2.hex_29.Thm_GlobalTheory_CxPts_VInfAt_of_isOpenImmersion
import Theorems.hex_17.hex_0c.Thm_GlobalTheory_CxPts_exists_map_eq_of_mem_ptsIn
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory
namespace GlobalTheory
namespace VMetric.IsCInfNorm
theorem _root_.solution {k : Type} [CommRing k] {X Y : Scheme.{0}}
    {p : X ⟶ Sp k} {E : X.Modules} {r : ℕ} {h : VMetric p E r} (H : h.IsCInfNorm) (ρ : Y ⟶ X)
    (hl : ∀ (σ : k →+* ℂ) (y : CxPts (ρ ≫ p) σ), ∃ U : Y.Opens, y ∈ ptsIn (ρ ≫ p) σ U ∧
      SmoothOfRelativeDimension 1 (U.ι ≫ ρ ≫ p)) : (h.pull ρ rfl).IsCInf := by
  intro σ
  refine Met.isCInf_of_exists fun y => ?_
  obtain ⟨U, hy, hs⟩ := hl σ y
  have hj : U.ι ≫ ρ ≫ p = (U.ι ≫ ρ) ≫ p := (Category.assoc _ _ _).symm
  obtain ⟨z, rfl⟩ := exists_map_eq_of_mem_ptsIn hj hy
  have hsm : SmoothOfRelativeDimension 1 ((U.ι ≫ ρ) ≫ p) := hj ▸ hs
  have e (w : CxPts ((U.ι ≫ ρ) ≫ p) σ) : PtsOver.map ρ rfl _ (PtsOver.map U.ι hj _ w) =
      PtsOver.map (U.ι ≫ ρ) rfl _ w := Subtype.ext (Category.assoc _ _ _)
  have hc := (h.met σ).isVB.mem_pick (PtsOver.map (U.ι ≫ ρ) rfl _ z)
  generalize (h.met σ).isVB.pick (PtsOver.map (U.ι ≫ ρ) rfl _ z) = c at hc
  have hc' : PtsOver.map ρ rfl _ (PtsOver.map U.ι hj _ z) ∈ ptsIn p σ c.U := (e z).symm ▸ hc
  refine ⟨Chart.pull c (h.met σ).isVB ρ, hc', fun a b => ?_⟩
  refine VInfAt.of_isOpenImmersion U.ι hj ?_
  refine (H U.toScheme (U.ι ≫ ρ) hsm σ (Chart.pull c (h.met σ).isVB (U.ι ≫ ρ)) z hc a b).congr ?_
  filter_upwards [(isOpen_ptsIn ((U.ι ≫ ρ) ⁻¹ᵁ c.U)).mem_nhds hc] with w hw
  have hw' : PtsOver.map (U.ι ≫ ρ) rfl _ w ∈ ptsIn p σ c.U := hw
  have e₁ := (h.met σ).pull_G ρ rfl c (z := PtsOver.map U.ι hj _ w) ((e w).symm ▸ hw')
  have e₂ := (h.met σ).pull_G (U.ι ≫ ρ) rfl c hw'
  rw [e w] at e₁
  exact congrFun (congrFun (e₁.trans e₂.symm) a) b
end VMetric.IsCInfNorm
end GlobalTheory
