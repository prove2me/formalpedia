-- Prove2me | solution 1 for GlobalTheory.AbelianPartNorm.norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:52:00.490537+00:00
-- url     : https://prove2.me/submissions/91dac029-9e8c-48bc-940c-c15f027e75c0

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianPartSectionNormSqEqThetaData
import Theorems.hex_97.hex_04.Thm_GlobalTheory_AbelianPartNorm_exists_unif
import Theorems.hex_f7.hex_66.Thm_GlobalTheory_AbelianPartNorm_thetaCharOff_eq
import Theorems.hex_d6.hex_b0.Thm_GlobalTheory_AbelianPartNorm_mean_eq
import Theorems.hex_78.hex_ab.Thm_GlobalTheory_AbelianPartNorm_exists_lift_frame
import Theorems.hex_ae.hex_81.Thm_GlobalTheory_AbelianPartNorm_fn_automorphy
import Theorems.hex_1d.hex_e1.Thm_GlobalTheory_AHWeil_tangent_and_weil_of_isAH
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_d8.hex_69.Thm_GlobalTheory_ThetaSquareIntegrable_mulVec_period
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open GlobalTheory GlobalTheory.AbelianPartNorm
namespace GlobalTheory.AbelianPartNorm
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) (th : a.D₀.P.L.Sec) (Θ : ThetaDat Ha th) (w : ℂ) (v : ℝ), Ha.T < w.im → Arch.IsThNormAt a.D₀.P a.D₀.rig th (RingHom.id ℂ) v → v = ‖Θ.κ‖ ^ 2 * (Real.sqrt (2 ^ (g - Θ.S.card) * ((((Θ.τ w).map Complex.im).submatrix (fun k : {k // k ∉ Θ.S} => k.1) (fun k : {k // k ∉ Θ.S} => k.1)).det)))⁻¹ := by
  intro _ _ E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha th Θ w v hw hv
  classical
  obtain ⟨n, u, Hm, χl, θ, Fd, hAH, hrig, hfn, hFd, rfl⟩ := exists_unif hv
  have hj : (Out.TF (R := ℂ) ℂ).hom = 𝟙 (Sp ℂ) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact Spec.map_id _
  let j : 𝟙_ (Over (Sp ℂ)) ⟶ Out.TF (R := ℂ) ℂ := Over.homMk (𝟙 (Sp ℂ)) ((Category.id_comp _).trans hj)
  let G : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ a.D₀.P.A) := fun z =>
    Over.homMk (Ha.ex₀ z).b.left ((Over.w _).trans hj)
  have hG : ∀ z, G z = j ≫ (Ha.ex₀ z).b := fun z => Over.OverMorphism.ext (Category.id_comp _).symm
  have hG1 : ∀ z, (Ha.ex₀ z).b = Out.DegPre.zeroF a.D₀ ℂ → G z = 1 := fun z hz => by
    rw [hG, hz]
    exact MonObj.comp_one j
  obtain ⟨F, ρ, Fs, Fk, F0, ρd, ρn, ρ0, hρ⟩ := exists_lift_frame a.D₀ u hAH hrig hfn G
    (fun z z' => by
      rw [hG, hG, hG, (Ha.add z z').1]
      exact MonObj.comp_mul j _ _) Ha.hol_b
    (fun p => by
      obtain ⟨x, hx⟩ := GlobalTheory.TorusExt.exists_lift (D := a.D₀) (F := ℂ) (toUnit _ ≫ p)
      obtain ⟨z, rfl⟩ := Ha.onto x
      refine ⟨z, ?_⟩
      rw [hG, hx, ← Category.assoc, toUnit_unique (j ≫ toUnit _) (𝟙 _), Category.id_comp]) (Θ.onB w hw)
  obtain ⟨hs, hp⟩ := Θ.pos w hw
  have hm := GlobalTheory.ThetaSquareIntegrable.mulVec_period (Ha.Pw w) Θ.bas Θ.h (Θ.τ w) (Θ.per w)
  have hh : IsUnit Θ.h.det := by
    have : Θ.h * (Matrix.of fun i k => Ha.Pw w (Θ.bas (Pi.single (.inl k) 1)) i) = 1 := by
      ext i k
      have := congrFun (Θ.per w k).1 i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using this
    exact Matrix.isUnit_det_of_right_inverse this
  have hi1 : ∀ z, Θ.h⁻¹ *ᵥ (Θ.h *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hh, Matrix.one_mulVec]
  have hi2 : ∀ z, Θ.h *ᵥ (Θ.h⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hh, Matrix.one_mulVec]
  have hP : ∀ t, F (Ha.Pw w t) = F (Ha.P₀ t) := fun t => by
    rw [Ha.Pw_eq, map_add, map_smul, F0 _ fun s => hG1 _ (Ha.shift s t).1, smul_zero, add_zero]
  have hS : ∀ k ∈ Θ.S, F (Θ.h⁻¹ *ᵥ Pi.single k 1) = 0 := fun k hk => by
    rw [← (Θ.per w k).1, hi1, hP]
    have h1 := (Ha.riemann _).1 ((Θ.orth (Pi.single (.inl k) 1)).2 ⟨fun k' => by simp, fun k' hk' => by
      have : k' ≠ k := fun e => hk' (e ▸ hk)
      simp [this]⟩)
    exact F0 _ fun s => hG1 _ (h1.2 s).choose_spec.1.1
  let e : Fin (g - Θ.S.card) ≃ {k // k ∉ Θ.S} := (Fintype.equivFinOfCardEq (by simp)).symm
  let ext : (Fin (g - Θ.S.card) → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
    { toFun := fun x k => if h : k ∈ Θ.S then 0 else x (e.symm ⟨k, h⟩)
      map_add' := fun x y => funext fun k => by by_cases h : k ∈ Θ.S <;> simp [h]
      map_smul' := fun s x => funext fun k => by by_cases h : k ∈ Θ.S <;> simp [h] }
  have hext : ∀ x i, ext x (e i).1 = x i := fun x i => by simp [ext, (e i).2]
  let L := Θ.h⁻¹.mulVecLin ∘ₗ ext
  let F' := F ∘ₗ L
  have hF' : ∀ y, F' (fun i => y (e i).1) = F (Θ.h⁻¹ *ᵥ y) := fun y => by
    have h1 : y = ext (fun i => y (e i).1) + ∑ k ∈ Θ.S, y k • Pi.single k 1 := by
      funext k
      by_cases h : k ∈ Θ.S <;> simp [ext, h, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1]
    rw [Matrix.mulVec_add, map_add, Matrix.mulVec_sum, map_sum, Finset.sum_eq_zero fun k hk => by
      rw [Matrix.mulVec_smul, map_smul, hS k hk, smul_zero], add_zero]
    rfl
  have hinj : Function.Injective fun i => (e i).1 := Subtype.val_injective.comp e.injective
  obtain ⟨Ef, hEf, -⟩ := GlobalTheory.AHWeil.tangent_and_weil_of_isAH GlobalTheory.thetaUnifAV_all a.D₀.P n u Hm χl hAH
  have hd := u.discrete
  have key := mean_eq (τ := (Θ.τ w).submatrix (fun i => (e i).1) (fun i => (e i).1)) (c₁ := fun i => Θ.c₁ (e i).1)
    (c₂ := fun i => Θ.c₂ (e i).1) (hs.submatrix _) (hp.submatrix hinj) (fun i => Θ.half₁ _) (fun i => Θ.half₂ _)
    Θ.κ_ne hAH.1 (fun x y => ⟨Ef x y, hEf x y⟩) hAH.2.2.1 (fn_automorphy a.D₀.P.isLB u hAH hfn) F'
    (fun y => by
      obtain ⟨z, rfl⟩ := Fs y
      exact ⟨_, (hF' (Θ.h *ᵥ z)).trans (by rw [hi1])⟩)
    (fun p q => by
      let t : Fin g ⊕ Fin g → ℤ := Sum.elim (fun k => if h : k ∈ Θ.S then 0 else p (e.symm ⟨k, h⟩))
        (fun k => if h : k ∈ Θ.S then 0 else q (e.symm ⟨k, h⟩))
      have h1 : Ha.y (Θ.bas t) = 0 := (Θ.ker t).2 fun k hk => by simp [t, hk]
      have h2 := Fk _ (hG1 _ ((Ha.ker _).2 ⟨_, h1, rfl⟩).1)
      rw [← hP, ← hi1 (Ha.Pw w _), ← hF', hm] at h2
      convert h2 using 2
      funext i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      congr 1
      · simp [t, (e i).2]
      · rw [← Finset.sum_compl_add_sum Θ.S, Finset.sum_eq_zero (s := Θ.S) fun k hk => by simp [t, hk], add_zero,
          Finset.sum_subtype (p := fun k => k ∉ Θ.S) Θ.Sᶜ (by simp), ← e.sum_comp]
        exact Finset.sum_congr rfl fun k _ => by simp [t, (e k).2])
    (ρ := fun x => ρ (L x)) (ρd.comp L.toContinuousLinearMap.differentiable) (fun x => ρn _)
    (by simp only [map_zero, ρ0])
    (fun x => by
      have h1 := hρ (L x)
      have h2 : Θ.h *ᵥ L x = ext x := hi2 _
      simp only [h2] at h1
      rw [thetaCharOff_eq Θ.S e _ _ _ _ Θ.c₁_S] at h1
      simp only [hext] at h1
      exact h1) hFd
  refine key.trans ?_
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl
end GlobalTheory.AbelianPartNorm
