-- Prove2me | solution 1 for GlobalTheory.CM.TenExp.exists_hermForm_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:59:12.236023+00:00
-- url     : https://prove2.me/submissions/ba6a8306-d578-4350-8f26-d1a56d66eaf6

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDiagonalCoordinates
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHermFormCurve
import Theorems.hex_2f.hex_f7.Thm_GlobalTheory_CM_TenExp_lift_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_PureType_eq_const
import Theorems.hex_1f.hex_63.Thm_GlobalTheory_PureType_hermForm_of_isQuadLattice
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_exists_linear_lift_of_isMonHom_polAV
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenExp
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.CM.TenExp
theorem _root_.solution (hT : ThetaUnifAV) (P : Out.PolAV (Sp ℂ)) (hg : P.g = 1) (u₀ : HolUnif P.A P.L P.g)
    {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) (hΛ : PureType.IsQuadLattice u₀.Λ d c) :
    ∃ (u : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u.Λ → ℂ)
      (G : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P.g → ℂ)), u.IsAH Hm χ ∧ (∀ z, u.ex (G z) = u₀.ex z) ∧
      ∀ z w : ℂ, hermForm Hm (G fun _ => c * z) (G fun _ => c * w) = 2 * z * starRingEnd ℂ w / Real.sqrt d := by
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨u, Hm, χ, Ef, hAH, -, -, -, -, -, hE, hb, -⟩ := hT P rig hrig
  obtain ⟨G, hG⟩ := exists_linear_lift_of_isMonHom_polAV P P P.L P.L u₀ u (𝟙 _) inferInstance
  simp only [Category.comp_id] at hG
  let i₀ : Fin P.g := ⟨0, by omega⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ z : ℂ, (G fun _ => z) = fun _ => κ * z := ⟨G (fun _ => 1) i₀, fun z => by
    have e : (fun _ => z : Fin P.g → ℂ) = z • fun _ => (1 : ℂ) := by funext i; simp
    rw [e, map_smul, PureType.eq_const hg (G _) i₀]
    funext i
    simp [mul_comm]⟩
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    have : (LinearMap.id : (Fin P.g → ℂ) →ₗ[ℂ] _) = 0 := lift_unique u₀ fun z => by
      rw [LinearMap.id_apply, LinearMap.zero_apply, ← hG, ← hG, map_zero, PureType.eq_const hg z i₀, hκ]
      simp only [zero_mul]
      rfl
    exact one_ne_zero (congrFun (DFunLike.congr_fun this 1) i₀)
  have hΛ' : PureType.IsQuadLattice u.Λ d (κ * c) := fun z => by
    have e : z = G fun _ => κ⁻¹ * z i₀ := by
      rw [hκ, mul_inv_cancel_left₀ hκ0]
      exact PureType.eq_const hg z i₀
    rw [← u.ker, e, hG, u₀.ker, hΛ, hκ]
    refine exists₂_congr fun m n => ⟨fun h => ?_, fun h => ?_⟩
    · rw [congrFun h i₀, _root_.mul_assoc]
    · funext _
      exact mul_left_cancel₀ hκ0 ((congrFun h i₀).trans (_root_.mul_assoc _ _ _))
  refine ⟨u, Hm, χ, G, hAH, hG, fun z w => ?_⟩
  rw [hκ, hκ, ← PureType.hermForm_of_isQuadLattice hg hd (mul_ne_zero hκ0 hc) hΛ' hAH.1 hAH.2.1 hE hb.2]
  simp only [_root_.mul_assoc]
end GlobalTheory.CM.TenExp
