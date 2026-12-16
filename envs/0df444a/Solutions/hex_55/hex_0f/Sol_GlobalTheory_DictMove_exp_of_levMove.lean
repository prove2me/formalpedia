-- Prove2me | solution 1 for GlobalTheory.DictMove.exp_of_levMove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:57.283484+00:00
-- url     : https://prove2.me/submissions/69125818-8e58-46b0-a890-329d95f2d22d

import Mathlib
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_63.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMove
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointExpEqOfIsometry
import Definitions.hex_1e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArithmeticCMKnownTheoremsProof
import Definitions.hex_a1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CongruenceActionMemFrameOrbit
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEqNsmulOfDvdPairing
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGroupOfCongruent
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a2.hex_5c.Thm_GlobalTheory_ArcCM_known_holds
import Theorems.hex_96.hex_ed.Thm_GlobalTheory_ArcCM_point_exp_eq_of_isometry
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_e2.hex_06.Thm_GlobalTheory_LevelCusp_exists_isometry_of_sabMap
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_UnifPoint_div_eq_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DictMove
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l}
namespace GlobalTheory.DictMove
theorem _root_.solution {σ' : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (F : FamilyUnif Xo σ' ty)
    (hr : 1 ≤ Dw.p + Dw.q) (hσ : σ' (baseKA l).ρ = H.rt0) (hty : IsTypeFn H Dw.p Dw.q ty) (hA : l.A = 1)
    {ρ : Xo.X ⟶ Xo.X} {ν : SABMap Xo.univ.t Xo.univ.t ρ} {s s' : Dw.La →ₗ[𝓞 E] Dw.La} (hν : IsLevMove ρ ν s s')
    {i j : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)} {P' : (F.Di j).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (F.Di i) ty P) (hP' : IsPeriod (F.Di j) ty P') (gam : (F.Di i).La ≃ₗ[𝓞 E] (F.Di j).La)
    (hEF : ∀ a b, (F.Di j).EF (gam a) (gam b) = (F.Di i).EF a b)
    (hM : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), ∃ x, gam (F.t i (s a)) = F.t j a + l.M • x)
    (h : ∀ a, P' (gam a) = P a) :
    F.u i P ≫ ρ = F.u j P' ∧ ∀ z, (F.ex j P' z).left = (F.ex i P z).left ≫ ν.φ := by
  have hM0 : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨m, P₁, hP₁, hu⟩ := F.onto (F.u i P ≫ ρ) (by rw [Category.assoc, hν.1, F.over_σ i P hP])
  obtain ⟨g₁, h₁, e₁, hh₁, hex⟩ := GlobalTheory.LevelCusp.exists_isometry_of_sabMap F ν hP hP₁ hu.symm
  have t₁ : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), ∃ x, g₁ (F.t i (s a)) = F.t m a + l.M • x := fun a ha => by
    refine (GlobalTheory.UnifPoint.div_eq_iff hP₁.2.1 (F.ex_add m P₁ hP₁) (F.ex_ker m P₁ hP₁) hM0 _ _).1 ?_
    apply Over.OverMorphism.ext
    rw [hh₁, ← map_smul h₁, hex, ← F.ex_eta m P₁ hP₁ a ha,
      ← F.ex_eta i P hP _ (GlobalTheory.LevStab.map_mem_smul_top _ _ ha)]
    change (F.u i P ≫ (Xo.univ.eta (s a)).left) ≫ ν.φ = F.u m P₁ ≫ (Xo.univ.eta a).left
    rw [Category.assoc, hν.2.1, ← Category.assoc, hu]
  obtain ⟨k₁, k₂⟩ := GlobalTheory.ArcCM.point_exp_eq_of_isometry GlobalTheory.ArcCM.known_holds E H Dw l Xo σ' g ty F j m P' P₁
    (gam.symm.trans g₁) h₁ hr hσ hty hA hP' hP₁
    (fun u v => by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e₁, ← hEF, gam.apply_symm_apply,
      gam.apply_symm_apply])
    (fun a ha => by
      obtain ⟨x, hx⟩ := hM a ha
      obtain ⟨y, hy⟩ := t₁ a ha
      refine ⟨y - g₁ (gam.symm x), ?_⟩
      rw [LinearEquiv.trans_apply, eq_sub_of_add_eq hx.symm, map_sub, map_sub, gam.symm_apply_apply, hy, map_nsmul,
        map_nsmul, smul_sub, add_sub_assoc])
    (fun u => by rw [LinearEquiv.trans_apply, hh₁, ← h, gam.apply_symm_apply])
  exact ⟨hu.symm.trans k₁.symm, fun z => (k₂ z).symm.trans (hex z)⟩
end GlobalTheory.DictMove
