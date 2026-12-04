-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.pt_of_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:58.799693+00:00
-- url     : https://prove2.me/submissions/cf96b44c-2e14-437a-98ed-d80aa1f19fce

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_95.hex_84.Thm_PositivityTheory_HtPt_Ce_toFirst_eq
import Theorems.hex_91.hex_cb.Thm_PositivityTheory_HtPt_Ce_C_mul_X_eq_zero
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_36.hex_c2.Thm_PositivityTheory_HtPt_Cb_mulp_V
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_03.hex_49.Thm_PositivityTheory_HtPt_Cd_germ_univ
import Theorems.hex_29.hex_e8.Thm_PositivityTheory_HtPt_Ce_aug_mk
import Theorems.hex_ee.hex_48.Thm_PositivityTheory_HtPt_Ce_exists_low
import Theorems.hex_85.hex_c4.Thm_PositivityTheory_HtPt_Ce_pow_coord
import Theorems.hex_08.hex_24.Thm_PositivityTheory_HtPt_Ce_substP_X
import Theorems.hex_98.hex_75.Thm_PositivityTheory_HtPt_Ce_trTo_mk
import Theorems.hex_a6.hex_f2.Thm_PositivityTheory_HtPt_Ce_x_trTo
import Theorems.hex_b9.hex_f3.Thm_PositivityTheory_HtPt_Ce_x_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0) (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 1 ≤ p) (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d) (w : Fin d → k), homAt x (jetAug : Jet k Unit p →ₐ[k] k) ≫ (homAt x (jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X ()) ≫ g.x p : overAt x (Jet k Unit p) ⟶ t.G) = 1 ∧ ((hw g.B p).mulVec (fun i => w i ^ p) = 0 → (homAt x (jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X ()) ≫ g.x p : overAt x (Jet k Unit p) ⟶ t.G) ^ p = 1) ∧ (homAt x (toFirst k p hp) ≫ (homAt x (jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X ()) ≫ g.x p : overAt x (Jet k Unit p) ⟶ t.G) = 1 → w = 0) := by
  intro E _ _ _ H _ hstar X0 t k _ p _ _ hp x d g w
  set χ : Jet k (Fin 1 × Fin d) p →ₐ[k] Jet k Unit p :=
    jetSubstP p fun q : Fin 1 × Fin d => MvPolynomial.C (w q.2) * MvPolynomial.X () with hχ
  have hX : ∀ q, χ (Ideal.Quotient.mk _ (MvPolynomial.X q)) =
      Ideal.Quotient.mk _ (MvPolynomial.C (w q.2) * MvPolynomial.X ()) := fun q => by
    rw [hχ, substP_X]
    simp
  have h0 : ∀ q, (jetAug : Jet k Unit p →ₐ[k] k) (χ (Ideal.Quotient.mk _ (MvPolynomial.X q))) = 0 := fun q => by
    rw [hX, aug_mk]
    simp
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [← Category.assoc, homAt_comp]
    exact x_zero g _ h0
  · obtain ⟨ψ, h1, h2⟩ := pow_coord g p (by omega) (PositivityTheory.HtPt.Cb.mulp_V k p d _ g.B) χ
    rw [h1]
    refine x_zero g _ fun q => ?_
    have hq := congrFun h q.2
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hq
    have : ∀ j, algebraMap k (Jet k Unit p) (hw g.B p q.2 j) *
        χ (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), j))) ^ p =
        algebraMap k (Jet k Unit p) (hw g.B p q.2 j * w j ^ p) * Ideal.Quotient.mk _ (MvPolynomial.X ()) ^ p := by
      intro j
      rw [hX, map_mul, map_mul, map_pow, mul_pow, _root_.mul_assoc]
      rfl
    rw [h2, Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, ← map_sum, hq, map_zero, zero_mul]
  · obtain ⟨χ', a1, a2⟩ := exists_low hp χ h0
    rw [toFirst_eq, ← Category.assoc, homAt_comp, ← a2, ← homAt_comp, Category.assoc, x_trTo] at h
    obtain ⟨χ₀, -, hu⟩ := (PositivityTheory.HtPt.Cd.germ_univ E H hstar X0 t k x d g).2 Unit 1 1 (MonObj.comp_one _)
    have e1 := hu χ' ⟨a1, h.symm⟩
    have e2 := hu ((Algebra.ofId k _).comp jetAug) ⟨fun q => by
      rw [AlgHom.comp_apply, aug_mk]; simp, (x_zero g _ fun q => by rw [AlgHom.comp_apply, aug_mk]; simp).symm⟩
    funext j
    have e3 := congrArg (fun φ => φ (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), j)))) a2
    simp only [AlgHom.comp_apply, trTo_mk, hX] at e3
    rw [e1, ← e2, AlgHom.comp_apply, aug_mk] at e3
    exact C_mul_X_eq_zero _ (by rw [← e3]; simp)
end PositivityTheory.HtPt.Ce
