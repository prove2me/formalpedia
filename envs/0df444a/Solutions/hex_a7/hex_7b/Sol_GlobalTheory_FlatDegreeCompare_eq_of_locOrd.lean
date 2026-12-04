-- Prove2me | solution 1 for GlobalTheory.FlatDegreeCompare.eq_of_locOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:16:29.68139+00:00
-- url     : https://prove2.me/submissions/1c25afa8-5aa0-4e16-984b-0970461634e9

import Mathlib
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicDegreeTameRamification
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_HomExtendsOverDVRHolds
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSpaceBasisExistsStatement
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBasisChangeDeterminantStatement
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Theorems.hex_2e.hex_bf.Thm_GlobalTheory_FlatDegreeCompare_Indep_of_basis
import Theorems.hex_ab.hex_1f.Thm_GlobalTheory_FlatDegreeCompare_comb_comb
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_FlatDegreeCompare_lattice_iff
import Theorems.hex_83.hex_ff.Thm_GlobalTheory_FlatDegreeCompare_exists_frame
import Theorems.hex_33.hex_b3.Thm_GlobalTheory_FlatDegreeCompare_Indep_vecMul_eq_zero
import Theorems.hex_36.hex_ca.Thm_GlobalTheory_FlatDegreeCompare_Integral_of_models
import Theorems.hex_af.hex_c8.Thm_GlobalTheory_FlatDegreeCompare_vecMul_map_eq_zero
import Theorems.hex_88.hex_a4.Thm_GlobalTheory_FlatDegreeCompare_mem_latticeCoords
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_CM_EllComp_isVecOver_cancel
import Theorems.hex_1b.hex_cc.Thm_GlobalTheory_CM_EllComp_isVecOver_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_06.hex_86.Thm_GlobalTheory_PolPull_isCommMonObj_of_isGrpPullback
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d2.hex_f7.Thm_GlobalTheory_T_integral_basis_change_determinant
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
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
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM Matrix
open GlobalTheory GlobalTheory.FlatDegreeCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {k : Type} [Field k] [NumberField k]
  {t : SAB H (Sp k)} {m : ℕ} {x : Fin m → (epsR k ⟶ t.G)} {𝔭 : HeightOneSpectrum (𝓞 k)}
namespace GlobalTheory.FlatDegreeCompare
theorem _root_.solution (hx : Indep x) {a : k} (h : AdelicDegreeTameRamification.IsLocalGen t x 𝔭 a) {r : ℝ}
    (hr : EigenvectorLieDegree.IsLocOrd t.G x 𝔭 r) : r = (WithZero.log (𝔭.valuation k a) : ℤ) := by
  obtain ⟨G₀, _, φ₀, M₀, hG₀, hφ₀, hL, rfl, hM₀⟩ := h
  obtain ⟨V, K, _, _, _, _, _, _, em, ε, G, _, A, _, φ, ψ, x', u, u', M, ν, hε, hv, hG, hφ, hψ, hx', hu, hb, hM, hν,
    rfl⟩ := hr
  have := hG₀.comm
  have := hG.comm
  have := PolPull.isCommMonObj_of_isGrpPullback hψ
  have hin : ∀ z : AdelicDegreeTameRamification.valRing k 𝔭, ∃ y : V, algebraMap V K y = em z := fun z =>
    IsDiscreteValuationRing.exists_lift_of_le_one (by rw [hv]; exact pow_le_one' z.2 _)
  let eV := RingEquiv.ofBijective (algebraMap V K).rangeRestrict
    ⟨fun a b e => IsFractionRing.injective V K (congrArg Subtype.val e), (algebraMap V K).rangeRestrict_surjective⟩
  let g := (em.comp (algebraMap (AdelicDegreeTameRamification.valRing k 𝔭) k)).codRestrict (algebraMap V K).range hin
  obtain ⟨f, hf⟩ : ∃ f : AdelicDegreeTameRamification.valRing k 𝔭 →+* V, ∀ z, algebraMap V K (f z) = em (algebraMap _ k z) :=
    ⟨eV.symm.toRingHom.comp g, fun z => congrArg Subtype.val (eV.apply_symm_apply (g z))⟩
  have hf' : (algebraMap V K).comp f = em.comp (algebraMap _ k) := RingHom.ext hf
  obtain ⟨n, e, e₀, P, he, he₀, h, hP⟩ := exists_frame hG₀ hφ₀ hx.1
  have hinj := hx.vecMul_eq_zero he₀.1 hP
  obtain ⟨G₁, _, χ, h', hG₁⟩ : ∃ (G₁ : Over (Sp V)) (_ : GrpObj G₁) (χ : G₁.left ⟶ G₀.left),
      IsGrpPullback G₁ G₀ (spMap f) χ ∧ IsSemiAbelian G₁ :=
    ⟨_, _, _, isGrpPullback_pullback G₀ (spMap f), IsSemiAbelian.pullback _ G₀ hG₀⟩
  have := hG₁.comm
  have := hG₀.smooth
  have := hG₁.smooth
  have n' : IsGrpPullback A G₀ (spMap (algebraMap V K) ≫ spMap f) (ψ ≫ φ₀) :=
    (hψ.comp hφ₀).congr (by rw [spMap_comp_spMap, spMap_comp_spMap, hf']) rfl
  have w : (ψ ≫ φ₀) ≫ G₀.hom = (A.hom ≫ spMap (algebraMap V K)) ≫ spMap f :=
    n'.1.w.trans (Category.assoc _ _ _).symm
  have q := h'.1.lift_fst _ _ w
  have hφ₁ := h'.cancel (n'.congr rfl q.symm) (h'.1.lift_snd _ _ w)
  choose e₁ h₁ _ using fun j => existsUnique_isVecOver h'.1 (e j)
  have he₁ := Chart.isLieBasis_baseChange f h' he h₁
  choose e' h₂ _ using fun j => existsUnique_isVecOver hψ.1 (e₀ j)
  have h₃ := fun j => EllComp.isVecOver_cancel h'.1 hφ₁.1 (h₁ j)
    (by rw [q, hf']; exact EllComp.isVecOver_comp (h j) (h₂ j))
  have he' := Chart.isLieBasis_baseChange _ hφ₁ he₁ h₃
  have hP' : ∀ i, IsLieComb (P.map em i) e' (x' i) := fun i =>
    (lieComb_baseChange _ _ em t.G A ψ hψ n e₀ (x i) (P i) e' (x' i) h₂ (hP i)).1 (hx' i)
  have tx : ∀ i, IsTangent (x' i) := fun i => (hx' i).isTangent hψ (hx.1 i)
  have ix : ∀ c c' w, IsLieComb c x' w → IsLieComb c' x' w → c = c' := fun c c' w a b => by
    rw [comb_comb he'.1 hP'] at a b
    refine sub_eq_zero.1 (vecMul_map_eq_zero em hinj _ ?_)
    rw [Matrix.sub_vecMul, (Indep.of_basis he').2 _ _ w a b, sub_self]
  choose C hC using fun i => (hu i).2.2
  let C' : Matrix (Fin m) (Fin m) K := C
  have hC' : ∀ i, IsLieComb (C' i) x' (u' i) := hC
  obtain ⟨s, hs⟩ := GlobalTheory.T.integral_basis_change_determinant _ k V K f em hf m n P M₀ C' hinj hM₀
    (fun c => (lattice_iff hφ₀ he he₀ h hP c).symm.trans ((mem_latticeCoords c).symm.trans (hL c))) fun c => by
      rw [← lattice_iff hφ₁ he₁ he' h₃ hP' c]
      constructor
      · rintro ⟨z, hz, hi⟩
        obtain ⟨y, hy, hy'⟩ := hi.of_models hG₁ hG hφ₁ hφ
        obtain ⟨b, hb, -⟩ := hb y z hy hy' ⟨c, hz⟩
        exact ⟨b, ix _ _ z hz ((comb_comb tx hC' _ _).1
          ((lieComb_baseChange _ _ _ G A φ hφ m u y b u' z (fun i => (hu i).2.1) hb).1 hy'))⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨a₁, a₂, -⟩ := LieComb.lieComb_algebra _ G m u fun i => (hu i).1
        obtain ⟨y, hy⟩ := (a₁ b).exists
        obtain ⟨z, hz, -⟩ := existsUnique_isVecOver hφ.1 y
        exact ⟨z, (comb_comb tx hC' _ _).1
          ((lieComb_baseChange _ _ _ G A φ hφ m u y b u' z (fun i => (hu i).2.1) hy).1 hz),
          Integral.of_models hG hG₁ hφ hφ₁ ⟨y, a₂ _ _ hy, hz⟩⟩
  have hMC : M * C' = 1 := by
    ext i j
    have := ix _ _ _ ((comb_comb tx hC' _ _).1 (hM i)) ((LieComb.lieComb_algebra _ _ m x' tx).2.2.2.1 i)
    exact (congrFun this j).trans (by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  have d := congrArg (fun N => (IsDiscreteValuationRing.maximalIdeal V).valuation K (Matrix.det N)) hMC
  have hs1 : (IsDiscreteValuationRing.maximalIdeal V).valuation K (algebraMap V K s) = 1 :=
    ((IsDiscreteValuationRing.maximalIdeal V).valuation_eq_one_iff_notMem).2
      (IsLocalRing.notMem_maximalIdeal.2 s.isUnit)
  have h0 : 𝔭.valuation k M₀.det ≠ 0 := by simpa using hM₀
  simp only [Matrix.det_mul, Matrix.det_one, map_mul, map_one, hs, hs1, hν, hv, _root_.one_mul] at d
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_eq_one] at d
  have hν' : ν = ε * WithZero.log (𝔭.valuation k M₀.det) := by
    rw [nsmul_eq_mul] at d; omega
  have : (ε : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hε.ne'
  rw [hν']; push_cast; field_simp
end GlobalTheory.FlatDegreeCompare
