-- Prove2me | solution 1 for GlobalTheory.CM.PureTriple.exists_isHomFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:49:46.691246+00:00
-- url     : https://prove2.me/submissions/59333577-958c-4cc6-92c9-43293dc188d8

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_59.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplexStatement
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_8b.hex_84.Thm_GlobalTheory_CMCurveTest_isDiff_scaleVec
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_1e.hex_6e.Thm_GlobalTheory_CM_LieChar_isTangent_comp
import Theorems.hex_da.hex_3b.Thm_GlobalTheory_ComplexPoints_over_hom_ext_of_complexPoints
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_PureType_eq_const
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_PureType_hermForm_line
import Theorems.hex_1f.hex_63.Thm_GlobalTheory_PureType_hermForm_of_isQuadLattice
import Theorems.hex_21.hex_39.Thm_GlobalTheory_PureType_isTangent_scaleVec
import Theorems.hex_08.hex_8b.Thm_GlobalTheory_PureType_period_rt_smul
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_exists_hom_of_linear_scaling_hermForm
import Theorems.hex_9e.hex_b1.Thm_GlobalTheory_isReduced_of_smooth_complex
import Theorems.hex_57.hex_c4.Thm_GlobalTheory_lbIso_pow_of_hermForm_pull_eq
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.PureTriple
open GlobalTheory.PointUnif GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.PureTriple
theorem _root_.solution (T : PAT H (Sp ℂ)) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    (u : HolUnif T.pol.A T.pol.L T.pol.g) {Hm : Matrix (Fin T.pol.g) (Fin T.pol.g) ℂ} {χ : u.Λ → ℂ}
    (hAH : u.IsAH Hm χ) (hD : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v)
    (hθ : ∀ (k : ℕ) s, ∃! θ, u.IsThetaFn Hm χ k θ ∧ u.IsFnPow k s θ)
    {D : Datum H} {Pe : D.La →+ (Fin g → ℂ)} (F : (Fin g → ℂ) ≃ₗ[ℂ] (Fin T.pol.g → ℂ)) (hP : IsPeriod D ty Pe)
    (hF : ∀ z, F z ∈ u.Λ ↔ z ∈ Pe.range) (hE : ∀ a b, (hermForm Hm (F (Pe a)) (F (Pe b))).im = D.EF a b)
    (hact : ∀ (s : 𝓞 E) z, u.ex (F fun k => ty k (s : E) * z k) = u.ex (F z) ≫ T.t.act.act s)
    {PC : Out.PolAV (Sp ℂ)} (u₀ : HolUnif PC.A PC.L PC.g) {c : ℂ}
    (hg : PC.g = 1) (hu : IsThetaUnif u₀) (hc : c ≠ 0) (hΛ : IsQuadLattice u₀.Λ H.d c) {ρ : ℂ}
    (hρ : ρ ^ 2 = -(H.d : ℂ)) (L : Submodule (𝓞 E) D.La) (hLρ : ∀ a : L, (a : D.La) ∈ lat hP ρ) :
    ∃ φ : L → (PC.A ⟶ T.t.G), (∀ v, IsTangent v → IsHomFamily T.t PC.A PC.L v L ρ Set.univ φ) ∧
      ∀ a z, (u₀.ex fun _ => c * z) ≫ φ a = u.ex (F (z • Pe a)) := by
  obtain ⟨Hm₀, χ₀, Ef, hAH₀, hD₀, -, hθ₀, hE₀, hb⟩ := hu
  let i₀ : Fin PC.g := ⟨0, by omega⟩
  let G : L → (Fin PC.g → ℂ) →ₗ[ℂ] (Fin T.pol.g → ℂ) := fun a =>
    F.toLinearMap ∘ₗ LinearMap.toSpanSingleton ℂ _ (Pe a) ∘ₗ (c⁻¹ • LinearMap.proj i₀)
  have hG : ∀ a z, G a (fun _ => c * z) = F (z • Pe a) := fun a z => by
    simp [G, inv_mul_cancel_left₀ hc]
  have hall : ∀ x : Fin PC.g → ℂ, ∃ z, x = fun _ => c * z := fun x =>
    ⟨c⁻¹ * x i₀, by rw [mul_inv_cancel_left₀ hc]; exact eq_const hg x i₀⟩
  have hline := fun a : L => hermForm_line hP F hAH.1 hAH.2.1 hE hρ ⟨a, hLρ a⟩
  have hGΛ : ∀ a, ∀ x ∈ u₀.Λ, G a x ∈ u.Λ := fun a x hx => by
    obtain ⟨p, q, rfl⟩ := (hΛ x).1 hx
    rw [hG, hF]
    exact (hline a).1 p q
  have hGH : ∀ a x y, hermForm Hm (G a x) (G a y) =
      ((D.EF (H.w0 • (a : D.La)) a).natAbs : ℂ) * hermForm Hm₀ x y := fun a x y => by
    obtain ⟨z, rfl⟩ := hall x
    obtain ⟨w, rfl⟩ := hall y
    rw [hG, hG, (hline a).2, hermForm_of_isQuadLattice hg H.d_prime.pos hc hΛ hAH₀.1 hAH₀.2.1 hE₀ hb.2]
  choose φ hφ hφe using fun a => exists_hom_of_linear_scaling_hermForm PC T.pol u₀ u Hm₀ χ₀ Hm χ hAH₀ hAH
    (fun k => (hθ₀ k).2) hθ (G a) _ (hGΛ a) (hGH a)
  have hφz : ∀ a z, (u₀.ex fun _ => c * z) ≫ φ a = u.ex (F (z • Pe a)) := fun a z => by rw [← hφe, hG]
  have ext : ∀ f f' : PC.A ⟶ T.pol.A, (∀ z, (u₀.ex fun _ => c * z) ≫ f = (u₀.ex fun _ => c * z) ≫ f') → f = f' := by
    intro f f' h
    have hs : Smooth PC.A.hom := PC.isAb.smooth
    have hp : IsProper T.pol.A.hom := T.pol.isAb.proper
    have hr : IsReduced PC.A.left := isReduced_of_smooth_complex _ PC.A.hom hs
    refine ComplexPoints.over_hom_ext_of_complexPoints fun x => ?_
    obtain ⟨x, rfl⟩ := u₀.ex_onto x
    obtain ⟨z, rfl⟩ := hall x
    exact h z
  have hlin : ∀ (s : 𝓞 E) a, φ (s • a) = φ a ≫ T.t.act.act s := fun s a => ext _ _ fun z => by
    rw [← Category.assoc, hφz, hφz, ← hact]
    congr 2
    funext k
    simp only [Submodule.coe_smul, Pi.smul_apply, hP.1, smul_eq_mul]
    ring
  refine ⟨φ, fun v hv => ⟨hφ, fun a b => ext _ _ fun z => ?_, hlin, fun a => ?_, fun a _ => ?_⟩, hφz⟩
  · rw [MonObj.comp_mul, hφz, hφz, hφz, ← u.ex_add, ← map_add, ← smul_add, ← map_add]
    rfl
  · obtain ⟨w, hw, -⟩ := hD₀ v hv
    have := hφ a
    have := hφ (H.rt • a)
    have h₁ := HomLinear.isDiff_comp u₀ u (φ a) (G a) (hφe a) hv hw
    have h₂ := HomLinear.isDiff_comp u₀ u (φ (H.rt • a)) (G _) (hφe _) hv hw
    have e : G (H.rt • a) w = ρ • G a w := by
      obtain ⟨z, rfl⟩ := hall w
      rw [hG, hG, ← map_smul F ρ, smul_comm ρ z, ← period_rt_smul hP (hLρ a)]
      rfl
    rw [e] at h₂
    refine ⟨![CMCurveTest.scaleVec ρ (v ≫ φ a)], fun j => by fin_cases j; rfl, ?_⟩
    rw [← hlin]
    simpa using (hD _).unique ⟨HomLinear.isTangent_comp _ hv, h₂⟩
      ⟨isTangent_scaleVec ρ (HomLinear.isTangent_comp _ hv), CMCurveTest.isDiff_scaleVec u h₁ ρ⟩
  · exact lbIso_pow_of_hermForm_pull_eq PC T.pol u₀ u Hm₀ χ₀ Hm χ hAH₀ hAH (fun k => (hθ₀ k).2) hθ
      (G a) _ (hGΛ a) (hGH a) (φ a) (hφe a)
end GlobalTheory.CM.PureTriple
