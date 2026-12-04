-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.RA.isFrameAt_of_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:35.02334+00:00
-- url     : https://prove2.me/submissions/20b2a31c-7b14-44e1-9b43-775954414a85

import Mathlib
import Definitions.hex_33.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameLocalBound
import Definitions.hex_dc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangularStatement
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_28.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPoint
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_BcExAll
import Definitions.hex_e6.hex_5a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchA
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_3d.Thm_GlobalTheory_T_flag_equal_change_lower_triangular
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open AlgebraicGeometry CategoryTheory
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.RA
open GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.FrameValue
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {L : Type} [AddCommGroup L] [Module Ω L]
namespace PositivityTheory.UnitarySelfGeneration.RA
theorem _root_.solution (V : Lat ξ L) (p : Cpt ξ) {r : ℕ} (b b₀ : Fin r → L) (T : Matrix (Fin r) (Fin r) Ω)
    (hfl : ∀ i : ℕ, flagStep Ω b i = flagStep Ω b₀ i) (hb : V.IsFrameAt b p) (hT : ∀ i, b i = ∑ j, T i j • b₀ j)
    (h1 : ∀ i j, T i j ∈ regAt ξ p) (h2 : ∀ i, T i i ≠ 0 ∧ (T i i)⁻¹ ∈ regAt ξ p) : V.IsFrameAt b₀ p := by
  obtain ⟨hi, htri⟩ := GlobalTheory.T.flag_equal_change_lower_triangular Ω L r b b₀ T hb.1 hfl hT
  refine ⟨hi, hb.2.trans (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))⟩
  · rintro _ ⟨i, rfl⟩
    rw [hT]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (⟨T i j, h1 i j⟩ : regAt ξ p) (Submodule.subset_span ⟨j, rfl⟩)
  · have key : ∀ n : ℕ, ∀ i : Fin r, (i : ℕ) = n → b₀ i ∈ Submodule.span (regAt ξ p) (Set.range b) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi'
        have e : b₀ i = (T i i)⁻¹ • (b i - ∑ j ∈ Finset.univ.erase i, T i j • b₀ j) := by
          rw [hT i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right, smul_smul,
            inv_mul_cancel₀ (h2 i).1, one_smul]
        rw [e]
        refine Submodule.smul_mem _ (⟨_, (h2 i).2⟩ : regAt ξ p) (Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.sum_mem _ fun j hj => ?_))
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
        · exact Submodule.smul_mem _ (⟨T i j, h1 i j⟩ : regAt ξ p) (ih j (hi' ▸ h) j rfl)
        · rw [htri i j h, zero_smul]
          exact Submodule.zero_mem _
    rintro _ ⟨i, rfl⟩
    exact key i i rfl
end PositivityTheory.UnitarySelfGeneration.RA
