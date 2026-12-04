-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.exists_symLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:24.392852+00:00
-- url     : https://prove2.me/submissions/8926ef55-be1c-4075-9312-677782880ab1

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_15.hex_4a.Thm_GlobalTheory_ThetaInValues_reg_gen
import Theorems.hex_bc.hex_85.Thm_GlobalTheory_ThetaInValues_reg_sym
import Theorems.hex_76.hex_84.Thm_GlobalTheory_ThetaInValues_corr_one
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_ThetaInValues_form_sym
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_ThetaInValues_prod_cubN_wS
import Theorems.hex_12.hex_4d.Thm_GlobalTheory_ThetaInValues_cubN_wS_sym
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_ed.hex_cf.Thm_GlobalTheory_ThetaInValues_sym_eq
import Theorems.hex_55.hex_fe.Thm_GlobalTheory_ThetaInValues_exists_theta
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_c8.hex_c1.Thm_GlobalTheory_GlobalLift_val_powGen
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_GlobalLift_val_symGen
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_8e.hex_0d.Thm_GlobalTheory_KerPow_exists_theta
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8f.hex_7a.Thm_GlobalTheory_SymLiftOdd_form_pow
import Theorems.hex_22.hex_b7.Thm_GlobalTheory_SymLiftOdd_powGen_isGen
import Theorems.hex_5f.hex_c4.Thm_GlobalTheory_SymLiftOdd_val_powGen
import Theorems.hex_45.hex_a2.Thm_GlobalTheory_SymLiftOdd_val_symGen
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_ThetaCompare_pt_negT
import Theorems.hex_f1.hex_d8.Thm_GlobalTheory_ThetaCompare_pt_translT
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_ThetaDeform_corr_one
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_WeilCube_exists_theta
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
open ThetaCompare CommPairing
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (y : (TF (R := R) F).left)
namespace GlobalTheory.ThetaInValues
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} (hk : Odd k) {κ : ℤ} (hκ : κ = k) {b : N.A} (hb : b ^ k = 1) :
    ∃ U : ThetaGrp D.P.A D.P.L κ (TF (R := R) F), SymLift D.P.A D.P.L κ k (ν.eA b) U ∧
      ∀ x, tval U (ptSecT D.P.A (ν.eA x)).left y ν.J = sU y (cubN N.θ k 1 b x * N.wS k b 1 1) := by
  have : Subsingleton (TF (R := R) F).left := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  have hJ := good ν y
  obtain ⟨U, e, v⟩ := exists_theta ν y hκ hb (N.wS k b 1 1)
  obtain ⟨n, hn, w⟩ := reg_gen D.P.isLB hJ ((reg_sym hJ D.sym D.sym_gen).pow hJ k).inv (snd _ D.P.A)
    (snd _ D.P.A ≫ (GrpObj.inv : D.P.A ⟶ D.P.A)) κ (-κ) (fun U _ h => by
      rw [hκ, show snd _ D.P.A ≫ (GrpObj.inv : D.P.A ⟶ D.P.A) = (snd _ D.P.A)⁻¹ from rfl]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow]
      module)
  have w' : ∀ x, GlobalLift.nval (k := κ) n (ptSecT D.P.A (ν.eA x)).left y ν.J = sU y (N.σ x ^ k)⁻¹ := fun x =>
    (w _).trans (by rw [sym_eq, map_inv, map_pow])
  refine ⟨U, ⟨e, corr_one hG D.P.isAb D.P.isLB hJ (SymLiftOdd.form_pow (by rw [e, ← map_pow, hb, map_one]))
    (SymLiftOdd.powGen_isGen U k) ?_, n, hn, form_sym D.P.isAb U hn hG D.P.isLB hJ ?_⟩, v⟩
  · rw [GlobalLift.val_powGen _ _ _ hJ, ← (sU y).map_one, ← prod_cubN_wS N.toNumB hk hb, map_prod, Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pt_translT, e, _root_.mul_one, ← map_pow, v]
  · refine (GlobalLift.val_symGen U n _ hJ).trans ?_
    rw [pt_translT, pt_negT, e, _root_.mul_one, inv_one, ← map_inv, ← map_one ν.eA, v, v,
      w', w']
    refine Eq.trans ?_ ((congrArg (sU y) (cubN_wS_sym N.toNumB hk hb)).trans (map_one _))
    simp only [N.σ_one, N.cub.N_one, one_pow, inv_one, map_one, _root_.mul_one, _root_.one_mul, map_mul, map_inv, inv_inv]
end GlobalTheory.ThetaInValues
