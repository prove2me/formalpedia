-- Prove2me | solution 1 for GlobalTheory.SecondChernDegreeSum.step_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:00:05.282804+00:00
-- url     : https://prove2.me/submissions/7b502f1e-7101-473f-8fe1-4ad2288d64c8

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_SecondChernDegreeSum_quot_bcMeas_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_7a.hex_52.Thm_GlobalTheory_Met_form_restrict
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_T_determinant_metric_isometric
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.SecondChernDegreeSum
open Limits VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
namespace GlobalTheory.SecondChernDegreeSum
theorem _root_.solution {E E' E'' T : X.Modules} {N N' m : ℕ} {g : VMetric p E N} {g' : VMetric p E' N'}
    (G : g.IsCInf) (G' : g'.IsCInf) (w : E' ⟶ E) (w' : E'' ⟶ E)
    (hw : ∀ σ (U : X.Opens) (a b : Γ(E', U)), ∀ y ∈ ptsIn p σ U,
      (g.met σ).form (w.app U a) (w.app U b) y = (g'.met σ).form a b y)
    (hw' : ∀ σ (U : X.Opens) (a : Γ(E', U)) (t : Γ(E'', U)), ∀ y ∈ ptsIn p σ U,
      (g.met σ).form (w.app U a) (w'.app U t) y = 0)
    (fl : Vert.Flag E N) (fl' : Vert.Flag E' N') (i : Fin N) (j : Fin N') (hT : IsVB T m)
    (hm : (i : ℕ) = j + m) (u₁ : fl'.F j.castSucc ⟶ fl.F i.castSucc) (u₂ : fl'.F j.succ ⟶ fl.F i.succ)
    (v : T ⟶ fl.F i.castSucc) (τ : T ⟶ E'') (e₁ : u₁ ≫ fl.ι _ = fl'.ι _ ≫ w)
    (e₂ : u₂ ≫ fl.ι _ = fl'.ι _ ≫ w) (e₃ : v ≫ fl.ι _ = τ ≫ w') (i₁ : IsIso (biprod.desc u₁ v))
    (i₂ : IsIso (biprod.desc u₂ (v ≫ fl.step i))) :
    (grLB fl' j G').Isometric (grLB fl i G) ∧ ∀ σ,
      ((g.stepMet fl i).met σ).bcMeas (stepSeq_shortExact fl i) (fl.isVB i.castSucc) (fl.isVB_gr i) =
      ((g'.stepMet fl' j).met σ).bcMeas (stepSeq_shortExact fl' j) (fl'.isVB j.castSucc)
        (fl'.isVB_gr j) := by
  have e₄ : (v ≫ fl.step i) ≫ fl.ι _ = τ ≫ w' := by rw [Category.assoc, fl.step_ι, e₃]
  obtain ⟨⟨φ, hφ⟩, hb⟩ := quot_bcMeas_eq (S := stepSeq fl i) (S' := stepSeq fl' j) (u₁ := u₁)
    (u₂ := u₂) (v := v)
    (stepSeq_shortExact fl i) (stepSeq_shortExact fl' j) (fl.isVB i.castSucc) (fl.isVB_gr i)
    (fl'.isVB j.castSucc) (fl'.isVB_gr j) hT hm
    ((cancel_mono (fl.ι i.succ)).1 (by
      change (u₁ ≫ fl.step i) ≫ _ = (fl'.step j ≫ u₂) ≫ _
      rw [Category.assoc, Category.assoc, fl.step_ι, e₁, e₂, fl'.step_ι_assoc])) i₁ i₂
    (h := g.stepMet fl i) (h' := g'.stepMet fl' j) (G.restrict _ _) (G'.restrict _ _)
    (fun σ U a b y hy => by
      refine (Met.form_restrict (g.met σ) (fl.isSubbundle i.succ) (fl.isVB i.succ) _ _ hy).trans
        (Eq.trans ?_ (Met.form_restrict (g'.met σ) (fl'.isSubbundle j.succ) (fl'.isVB j.succ) _ _
          hy).symm)
      exact (congrArg₂ (fun s t => (g.met σ).form s t y) congr(($e₂).app U a)
        congr(($e₂).app U b)).trans (hw σ U _ _ y hy))
    (fun σ U a t y hy => by
      refine (Met.form_restrict (g.met σ) (fl.isSubbundle i.succ) (fl.isVB i.succ) _ _ hy).trans ?_
      exact (congrArg₂ (fun s t => (g.met σ).form s t y) congr(($e₂).app U a)
        congr(($e₄).app U t)).trans (hw' σ U _ _ y hy))
  exact ⟨GlobalTheory.T.determinant_metric_isometric k X p _ _ 1 _ _ φ _ _ hφ, hb⟩
end GlobalTheory.SecondChernDegreeSum
