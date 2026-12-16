-- Prove2me | solution 1 for GlobalTheory.Mum.Rescale.txT_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:55:05.451854+00:00
-- url     : https://prove2.me/submissions/28a23aa9-5bcb-4bd7-a306-3a3ecff0ae69

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_a2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesTermsRescaleByGeneratorMultiple
import Theorems.hex_45.hex_eb.Thm_GlobalTheory_Mum_Rescale_sF_scal
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_cd.hex_6f.Thm_GlobalTheory_Ex_Arch_AbVal_rg_ne_zero
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Ex_FamVal_th_eq
import Theorems.hex_6a.hex_0b.Thm_GlobalTheory_Ex_GtValues_pt_unique
import Theorems.hex_db.hex_ff.Thm_GlobalTheory_Ex_NumOf_pt_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_3f.hex_36.Thm_GlobalTheory_Mum_SamePol_refl
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c9.hex_a4.Thm_GlobalTheory_ZM_FamOf_pt_unique
import Theorems.hex_9f.hex_c1.Thm_GlobalTheory_ZM_FamilyScheme_pt_unique
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Rescale
namespace GlobalTheory.Mum.Rescale
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R), D.PsiEven → D.TauBimult → ∀ (F : Type) [Field F]
    [Algebra (FractionRing R) F] (N : GlobalTheory.Ex.NumD F) (ν : GlobalTheory.Ex.NumOf D F N) (th : H0 D.P.L 1) (r : R),
    (∀ j, ν.th.f j = resTop _ (scal D.P.A.hom r) * th.f j) →
    (∀ s : H0 D.P.L 1, ∃ r' : R, ∀ j, s.f j = resTop _ (scal D.P.A.hom r') * th.f j) →
    ∃ (N' : GlobalTheory.Ex.NumD F) (ν' : GlobalTheory.Ex.NumOf D F N') (e : N'.X ≃+ N.X), ν'.th = th ∧
      ∀ (m : ℕ) (p : QkPt D F (m ^ 2)) (q : N.QT (m ^ 2)) (q' : N'.QT (m ^ 2)), ν.QPt p q → ν'.QPt p q' →
        ∀ χ, N.txT m q (e χ) = algebraMap (FractionRing R) F (algebraMap R _ r) * N'.txT m q' χ := by
  intro R _ _ D _ _ F _ _ N ν th r h1 h2
  have hrg := GlobalTheory.Ex.Arch.AbVal.rg_ne_zero ν
  have key : ∀ x, GlobalTheory.Ex.sF ν.th (ν.eA x).left ν.J =
      algebraMap (FractionRing R) F (algebraMap R _ r) * GlobalTheory.Ex.sF th (ν.eA x).left ν.J :=
    fun x => sF_scal D ν.th th r h1 (ν.eA x) ν.J
  let N' : GlobalTheory.Ex.NumD F := { N with th := fun x => GlobalTheory.Ex.sF th (ν.eA x).left ν.J / ν.rg }
  let ν' : GlobalTheory.Ex.NumOf D F N' :=
    { ν with th := th, th_gen := h2, th_eq := fun x => div_mul_cancel₀ _ hrg }
  have hth : ∀ x, N.th x = algebraMap (FractionRing R) F (algebraMap R _ r) * N'.th x := fun x => by
    show N.th x = _ * (GlobalTheory.Ex.sF th (ν.eA x).left ν.J / ν.rg)
    rw [mul_div_assoc', ← key, eq_div_iff hrg]
    exact ν.th_eq x
  refine ⟨N', ν', AddEquiv.refl _, rfl, ?_⟩
  intro m p q q' hq hq' χ
  let φ : N'.Gt →* N.Gt :=
    { toFun := fun g => ⟨g.b, g.s, g.mult⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hb : φ q'.1.2 = q.1.2 := ν.pt_unique (show ν.Pt p.g (φ q'.1.2) from hq'.2) hq.2
  have hb1 : q'.1.2.b = q.1.2.b := congrArg GlobalTheory.Ex.NumD.Gt.b hb
  have hs1 : q'.1.2.s = q.1.2.s := congrArg GlobalTheory.Ex.NumD.Gt.s hb
  have hpm : φ (q'.1.2 ^ m) = q.1.2 ^ m := (map_pow φ _ m).trans (congrArg (· ^ m) hb)
  have hpb : (q'.1.2 ^ m).b = (q.1.2 ^ m).b := congrArg GlobalTheory.Ex.NumD.Gt.b hpm
  have hps : (q'.1.2 ^ m).s = (q.1.2 ^ m).s := congrArg GlobalTheory.Ex.NumD.Gt.s hpm
  have hy : q'.1.1.toAdd = q.1.1.toAdd := ν.eX.injective (hq'.1.trans hq.1.symm)
  have lhs : N.txT m q (AddEquiv.refl N'.X χ) = ((N.wS (m ^ 2) q.1.2.b (N.ψ q.1.1.toAdd) (q.1.2.s q.1.1.toAdd) /
      GlobalTheory.Ex.mulq N.θ N.σ m q.1.2.b : Fˣ) : F) * (((N.ψ χ * (q.1.2 ^ m).s χ : Fˣ) : F) * N.th (N.c χ * (q.1.2 ^ m).b)) := rfl
  have rhs : N'.txT m q' χ = ((N.wS (m ^ 2) q'.1.2.b (N.ψ q'.1.1.toAdd) (q'.1.2.s q'.1.1.toAdd) /
      GlobalTheory.Ex.mulq N.θ N.σ m q'.1.2.b : Fˣ) : F) * (((N.ψ χ * (q'.1.2 ^ m).s χ : Fˣ) : F) * N'.th (N.c χ * (q'.1.2 ^ m).b)) := rfl
  rw [lhs, rhs, hy, hb1, hs1, hpb, hps, hth]
  ring
end GlobalTheory.Mum.Rescale
