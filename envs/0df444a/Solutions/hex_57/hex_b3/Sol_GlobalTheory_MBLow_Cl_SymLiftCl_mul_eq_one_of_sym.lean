-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.SymLiftCl.mul_eq_one_of_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:01.900438+00:00
-- url     : https://prove2.me/submissions/f9ce2875-d13f-4a25-a780-376e94353846

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEntireMulEqZero
import Definitions.hex_c3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymmetricLiftTorsionPointActionOnTheta
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_InVVwIffOfNotTorsion
import Definitions.hex_43.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymLiftTorsionPointClassicalAction
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_MBLow_Cl_SymLiftCl_Reads_cval
import Theorems.hex_de.hex_8d.Thm_GlobalTheory_MBLow_Cl_SymLiftCl_exAt_neg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_29.hex_6a.Thm_GlobalTheory_CM_HermWeil_ex_zero
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_ca.hex_77.Thm_GlobalTheory_KS_TangentAt_ex_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_42.hex_b9.Thm_GlobalTheory_OriginValue_ex_zero
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_PowUnif_ex_zero
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_SharpObj_ex_zero
import Theorems.hex_8b.hex_b3.Thm_GlobalTheory_SymLiftFrame_cval_corr_one
import Theorems.hex_9f.hex_15.Thm_GlobalTheory_SymLiftFrame_cval_ne_zero
import Theorems.hex_50.hex_1e.Thm_GlobalTheory_SymLiftFrame_cval_symGen
import Theorems.hex_75.hex_66.Thm_GlobalTheory_SymLiftFrame_exists_choice
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_77.hex_0f.Thm_GlobalTheory_ThetaClassical_ex_zero
import Theorems.hex_d9.hex_e7.Thm_GlobalTheory_ThetaFn_exAt_translPt
import Theorems.hex_b6.hex_05.Thm_GlobalTheory_ThetaFn_exAt_translT
import Theorems.hex_af.hex_0a.Thm_GlobalTheory_Toroidal_TorModel_n3
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.SymLiftCl
open GlobalTheory.ThetaFn GlobalTheory.SymLiftFrame GlobalTheory.CubeValues GlobalTheory.SymmetricSemicharacter
variable {g : ℕ}
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {u : HolUnif A L g}
variable {T : Over (Sp ℂ)} {p : 𝟙_ (Over (Sp ℂ)) ⟶ T}
variable {J : (Sp ℂ ⟶ A.left) → L.ι}
variable {k : ℤ} {Θ : ThetaGrp A L k T} {x : Fin g → ℂ} {r : (Fin g → ℂ) → ℂ}
namespace GlobalTheory.MBLow.Cl.SymLiftCl
theorem _root_.solution (hL : L.IsLB) (hx : p ≫ Θ.pt = u.ex x) (hr : Reads u p Θ.φ (fun z => z + x) r)
    {nu : LB.Gen (negLB A L k T)} {d : ℂ} (hν : Reads u p nu (fun z => -z) fun _ => d)
    (h : LB.Gen.Corr L _ _ _ _ (symGen A L k Θ nu) (LB.oneGen L)) : r (-x) * r 0 = 1 := by
  obtain ⟨J, hJ⟩ := exists_choice hL
  have hneg : ∀ z, u.ex (-z) = (u.ex z)⁻¹ := fun z => by
    rw [eq_inv_iff_mul_eq_one, ← u.ex_add, neg_add_cancel, ex_zero]
  have t1 : exAt u p 0 ≫ (translT A Θ.pt⁻¹).left = exAt u p (-x) := by
    rw [exAt_translT u (x := -x) (by rw [GrpObj.comp_inv, hx, hneg]), zero_add]
  have t2 : exAt u p 0 ≫ (negT A T).left = exAt u p 0 := by
    refine (Over.comp_left _ _ _ _ _).symm.trans (congrArg CommaMorphism.left ?_)
    rw [negT, comp_lift, lift_fst, lift_snd_assoc, ← Hom.inv_def, ← hneg, neg_zero]
  have h1 := (cval_symGen hJ Θ nu (exAt u p 0)).symm.trans (cval_corr_one hJ h (exAt u p 0))
  rw [t1, t2] at h1
  have e1 : cval (L := L) Θ.φ (exAt u p (-x)) J * u.fr (J (u.ex (-x + x)).left) (-x + x) ^ k = _ :=
    hr.cval hJ (exAt_translPt u hx) (-x)
  have e2 : cval (L := L) Θ.φ (exAt u p 0) J * u.fr (J (u.ex (0 + x)).left) (0 + x) ^ k = _ :=
    hr.cval hJ (exAt_translPt u hx) 0
  have e3 : cval (L := L) nu (exAt u p 0) J * u.fr (J (u.ex (-0)).left) (-0) ^ k = d * _ := hν.cval hJ exAt_neg 0
  have e4 : cval (L := L) nu (exAt u p (-x)) J * u.fr (J (u.ex (- -x)).left) (- -x) ^ k = d * _ :=
    hν.cval hJ exAt_neg (-x)
  rw [neg_add_cancel] at e1
  rw [zero_add] at e2
  rw [neg_zero] at e3
  rw [neg_neg] at e4
  have n0 := zpow_ne_zero k (u.fr_ne _ _ (hJ (u.ex 0).left))
  have n1 := zpow_ne_zero k (u.fr_ne _ _ (hJ (u.ex (-x)).left))
  have n2 : cval (L := L) nu (exAt u p (-x)) J ≠ 0 := cval_ne_zero hJ _ _
  have n3 : cval (L := L) nu (exAt u p 0) J ≠ 0 := cval_ne_zero hJ _ _
  have e6 := mul_right_cancel₀ n0 e3
  rw [e6] at h1 n3
  generalize cval (L := L) nu (exAt u p (-x)) J = v at *
  rw [← _root_.mul_assoc, mul_inv_eq_one₀ n2] at h1
  refine mul_right_cancel₀ (mul_ne_zero n3 (mul_ne_zero n0 n1)) ?_
  linear_combination u.fr (J (u.ex 0).left) 0 ^ k * e4 +
    u.fr (J (u.ex 0).left) 0 ^ k * u.fr (J (u.ex x).left) x ^ k * h1 -
    d * (cval (L := L) Θ.φ (exAt u p 0) J * u.fr (J (u.ex x).left) x ^ k) * e1 -
    d * (r (-x) * u.fr (J (u.ex (-x)).left) (-x) ^ k) * e2
end GlobalTheory.MBLow.Cl.SymLiftCl
