-- Prove2me | solution 1 for GlobalTheory.Mum.PowData.ExpandPf.expand_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:02:40.246039+00:00
-- url     : https://prove2.me/submissions/a1ab5c81-c017-49cf-9903-2c00f328916f

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionExpansionGeneratorOfTauBimult
import Theorems.hex_5d.hex_68.Thm_GlobalTheory_Mum_PowData_ExpandPf_formEq_add
import Theorems.hex_2d.hex_6c.Thm_GlobalTheory_Mum_PowData_ExpandPf_comp_prod_cP
import Theorems.hex_b5.hex_78.Thm_GlobalTheory_Mum_PowData_ExpandPf_val_tau_add_right
import Theorems.hex_72.hex_68.Thm_GlobalTheory_Mum_PowData_ExpandPf_sum_add_smul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_2d.hex_28.Thm_GlobalTheory_CoordToExt_Refines_exists_gen
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_FieldDescentGen_exists_gen
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_28.hex_0c.Thm_GlobalTheory_FrameUnif_ThetaPtEx_exists_gen
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_01.hex_42.Thm_GlobalTheory_KS_DlogPol_exists_gen
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_57.hex_17.Thm_GlobalTheory_MulFiniteAny_exists_gen
import Theorems.hex_c5.hex_eb.Thm_GlobalTheory_Mum_Two_IsPart_exists_gen
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0b.hex_99.Thm_GlobalTheory_ThetaBundleSym_exists_gen
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c7.hex_2a.Thm_GlobalTheory_WeightGen_HasGen_exists_gen
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowData GlobalTheory.Mum.PowData.ExpandPf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {K : Type} [Fintype K] {T : Over (Sp R)}
  (x : T ⟶ D.P.A) (y : K → (T ⟶ D.P.A))
namespace GlobalTheory.Mum.PowData.ExpandPf
theorem _root_.solution (hB : D.TauBimult) {w w' : K → ℤ} (h₁ : Expand D w x y) (h₂ : Expand D w' x y) :
    Expand D (w + w') x y := by
  obtain ⟨κ, hκ, hv⟩ := h₁
  obtain ⟨κ', hκ', hv'⟩ := h₂
  obtain ⟨κ₂, hκ₂, hv₂⟩ := exists_gen D.P.isLB
    (φ' := Sum.elim (lamPts x (∏ i, y i ^ (w + w') i)) (fun k : K × Fin 4 => lamPts x (y k.1) k.2))
    (ε' := Sum.elim Oε (fun k : K × Fin 4 => -((w + w') k.1 * Oε k.2)))
    (fun U _ h => by
      exact ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (Fintype.prod_sum_type _) rfl)).trans
        (formEq_add x y w w' h).symm)
    (LB.mulGen D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ κ κ')
      (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t (lift (∏ i, y i ^ w i) (lift (∏ i, y i ^ w' i) x)).left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ hκ hκ') (DVR.pullGen_isGen _ _ _ _ D.cub.isGen _))
  refine ⟨κ₂, hκ₂, fun p a b hx hy z J hJ => ?_⟩
  have c := val_cub D.cub p hJ (∏ i, y i ^ w i) (∏ i, y i ^ w' i) x
  rw [comp_prod_cP y hy w, comp_prod_cP y hy w', hx] at c
  have e := val_tau_add_right hB a (∑ i, w i • b i) (∑ i, w' i • b i) hJ
  have e₁ := hv p a b hx hy z J hJ
  have e₂ := hv' p a b hx hy z J hJ
  have hm : val κ₂ p.left z J = val κ p.left z J * val κ' p.left z J *
      cubV D.cub z J (DVR.cP D (TK R) (∑ i, w i • b i)) (DVR.cP D (TK R) (∑ i, w' i • b i)) (DVR.cP D (TK R) a) :=
    (hv₂ _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_mul hJ _ _ _) c))
  rw [hm, sum_add_smul]
  have hp : ∏ i, val (D.tau a (b i)) (𝟙 _) z J ^ (w + w') i =
      (∏ i, val (D.tau a (b i)) (𝟙 _) z J ^ w i) * ∏ i, val (D.tau a (b i)) (𝟙 _) z J ^ w' i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add]
  rw [hp, ← e₁, ← e₂]
  calc _ = (val (D.tau a (∑ i, w i • b i + ∑ i, w' i • b i)) (𝟙 _) z J *
          cubV D.cub z J (DVR.cP D (TK R) (∑ i, w i • b i)) (DVR.cP D (TK R) (∑ i, w' i • b i)) (DVR.cP D (TK R) a)) *
          val κ p.left z J * val κ' p.left z J := by ac_rfl
    _ = _ := by rw [e]; ac_rfl
end GlobalTheory.Mum.PowData.ExpandPf
