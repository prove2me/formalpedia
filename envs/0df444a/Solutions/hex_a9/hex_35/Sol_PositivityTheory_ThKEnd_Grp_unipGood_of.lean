-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.unipGood_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:30.770791+00:00
-- url     : https://prove2.me/submissions/1ac8dc3c-9afd-4bb9-b8a6-eb074caa132e

import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Theorems.hex_53.hex_c8.Thm_PositivityTheory_ThKEnd_Grp_fd_ne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_37.hex_1c.Thm_GlobalTheory_RationalUnitaryDomains_isDiscreteWithDomains_of_discrete
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_69.hex_8d.Thm_GlobalTheory_UnitaryAdelicTop_lcsc_UA
import Theorems.hex_2c.hex_07.Thm_PositivityTheory_ThKEnd_Grp_fd_fin
import Theorems.hex_68.hex_89.Thm_PositivityTheory_ThKEnd_Grp_right_of_fd
import Theorems.hex_3a.hex_80.Thm_PositivityTheory_ThKF_countable_ratU
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ}
variable {W : Spc F E d} {U : Submodule E (Fin d → E)} {e f : Matrix (Fin d) (Fin d) E}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution {J : Matrix (Fin d) (Fin d) E} [DiscreteTopology (ratU σ J)] {N : Subgroup (UA σ J)}
    (hc : IsClosed (N : Set (UA σ J))) (cov : ∃ C : Set N, IsCompact C ∧ ∀ u : N, ∃ γ : N, γ.1 ∈ ratU σ J ∧ γ * u ∈ C) :
    UnipGood N := by
  obtain ⟨-, h1, h2, h3⟩ := GlobalTheory.UnitaryAdelicTop.lcsc_UA F E σ d J
  haveI := PositivityTheory.ThKF.countable_ratU σ J
  haveI lc : LocallyCompactSpace N := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let j : (ratU σ J).subgroupOf N → ratU σ J := fun γ => ⟨γ.1.1, γ.2⟩
  have ji : Function.Injective j := fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  haveI cnt : Countable ((ratU σ J).subgroupOf N) := ji.countable
  haveI : DiscreteTopology ((ratU σ J).subgroupOf N) := DiscreteTopology.of_continuous_injective
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) ji
  have dom := (GlobalTheory.RationalUnitaryDomains.isDiscreteWithDomains_of_discrete ((ratU σ J).subgroupOf N)).2.2
  obtain ⟨C, hC, hcov⟩ := cov
  have fin : ∀ (μ : Measure N) (𝓕 : Set N), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ J).subgroupOf N) 𝓕 μ →
      μ 𝓕 ≠ 0 ∧ μ 𝓕 < ⊤ := fun μ 𝓕 _ h => ⟨fd_ne μ h, fd_fin hC hcov μ h⟩
  refine ⟨hc, lc, inferInstance, cnt, ⟨C, hC, hcov⟩, ?_, dom, fun μ hμ => ?_, fin⟩
  · obtain ⟨𝓕, -, h⟩ := dom Measure.haar inferInstance
    obtain ⟨h0, h1⟩ := fin _ _ inferInstance h
    exact ⟨(Measure.haar 𝓕)⁻¹ • Measure.haar, 𝓕,
      Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 h1.ne) (ENNReal.inv_ne_top.2 h0),
      h.mono Measure.smul_absolutelyContinuous, by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1.ne]⟩
  · obtain ⟨𝓕, hm, h⟩ := dom μ hμ
    exact right_of_fd μ hm h (fin _ _ hμ h).2
end PositivityTheory.ThKEnd.Grp
