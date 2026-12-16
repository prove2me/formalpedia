-- Prove2me | solution 1 for GlobalTheory.ThKAdmAut.isRealLine_transp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:50:38.142046+00:00
-- url     : https://prove2.me/submissions/1a74a96c-6df6-4b3a-95db-33f1950ae9da

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_bc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDualStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowthStatement
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_ThKAdmAut_rank_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b0.hex_86.Thm_GlobalTheory_AdelicU_mem_infPts_iff_forall
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1c.hex_da.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_toGAd_mem_infPts
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_ThK_OneParamLie_lie_of_archMat_eq_exp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open GlobalTheory GlobalTheory.ThKAdmAut
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThKAdm GlobalTheory.ThK.SquareIntegrability GlobalTheory.SiegelSet GlobalTheory.Orb GlobalTheory.Dec GlobalTheory.Count
open Formalism.MainNotions.S (AutInst uMat)
open scoped ContDiff NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
  {B : Base F E} {W : Spc F E d} {L : Subgroup (UA σ W.J)} {I : AutInst} {g : ℕ} {e : I.GA →* UA σ W.J}
namespace GlobalTheory.ThKAdmAut
theorem _root_.solution (hcm : IsCMExt F E σ) (hσ : ∀ x, σ (σ x) = x) {c : E} (hc : c ≠ 0) (h : IsTransp B W L I g e)
    {γ : ℝ → I.Ginf} (hγ : IsLine I γ) :
    IsRealLine σ (c • W.J.map σ) fun t => toGAd hσ W.J hc (e (γ t, 1)) := by
  obtain rfl := rank_eq h
  obtain ⟨ι, Q, Q', hQ, hfr⟩ := h.frame
  obtain ⟨v, Y, hY⟩ := hγ
  have ha : ∀ (x : I.Ginf) u, archMat σ (c • W.J.map σ) (B.emb (ι u))
      (projArch σ _ (ι u) (toGAd hσ W.J hc (e (x, 1)))) = Q u * uMat (x u) * Q' u := fun x u => hfr x u
  have hZ : ∀ t : ℝ, archMat σ (c • W.J.map σ) (B.emb (ι v))
      (projArch σ _ (ι v) (toGAd hσ W.J hc (e (γ t, 1)))) = NormedSpace.exp (t • (Q v * Y * Q' v)) := fun t => by
    have hi : (Q v)⁻¹ = Q' v := Matrix.inv_eq_left_inv (hQ v).1
    rw [ha, (hY t).1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hi,
      Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (hQ v).2)]
  refine ⟨ι v, B.emb (ι v), Q v * Y * Q' v,
    GlobalTheory.ThK.OneParamLie.lie_of_archMat_eq_exp F E σ hcm _ _ _ _ _ _ hZ, fun t => ⟨_, ?_, hZ t⟩⟩
  refine GAd_ext σ _ (fun w => ?_) fun u => ?_
  · obtain ⟨u, rfl⟩ := ι.surjective w
    by_cases e₁ : u = v
    · subst e₁; rw [projArch_embArch_self]
    · rw [projArch_embArch_ne σ _ (fun h' => e₁ (ι.injective h'))]
      apply (archEquiv (c • W.J.map σ) hcm (B.emb (ι u))).injective
      apply Subtype.ext; apply Units.ext
      rw [← archMat_eq_archEquiv, ← archMat_eq_archEquiv, ha, map_one, (hY t).2 u e₁]
      exact (congrArg (· * Q' u) (Matrix.mul_one (Q u))).trans (hQ u).2
  · rw [proj_embArch]
    exact mem_infPts_iff_forall.1 (GlobalTheory.ThK.FiniteLevelDerivatives.toGAd_mem_infPts hσ W hc (h.real _)) u
end GlobalTheory.ThKAdmAut
