-- Prove2me | solution 2 for GlobalTheory.SharpGood.goodClass_sharpClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:59:38.15148+00:00
-- url     : https://prove2.me/submissions/b7f333b9-ba3a-4e32-a0a0-626b9485519e

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodThetaClassOfLatticeFamiliesStatement
import Definitions.hex_c7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpClassPrimitiveIsoClosedStatement
import Definitions.hex_fa.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsEighthPowerEvenUnimodularBundleStatement
import Definitions.hex_1f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerThetaObjectOfUniformisationStatement
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinates
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_c9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOpenPosDefOfContinuous
import Definitions.hex_27.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGoodThetaComplexClassE8Sharp
import Theorems.hex_d6.hex_dc.Thm_GlobalTheory_SharpGood_exists_hom_representatives
import Theorems.hex_63.hex_b2.Thm_GlobalTheory_SharpGood_exp_sum_eq
import Theorems.hex_e2.hex_1b.Thm_GlobalTheory_SharpGood_exists_tensor_form
import Theorems.hex_de.hex_f7.Thm_GlobalTheory_SharpGood_tensor_form_adjoint
import Theorems.hex_b6.hex_58.Thm_GlobalTheory_SharpGood_nonempty_index_equiv
import Theorems.hex_ae.hex_06.Thm_GlobalTheory_SharpGood_action_on_basis
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f5.hex_28.Thm_GlobalTheory_T_eighthPower_theta_object_of_uniformisation
import Theorems.hex_f0.hex_9e.Thm_GlobalTheory_T_exists_periods_eighthPower_evenUnimodularBundle
import Theorems.hex_39.hex_3b.Thm_GlobalTheory_T_goodThetaClass_of_lattice_families
import Theorems.hex_5f.hex_82.Thm_GlobalTheory_T_sharpClass_prim_and_closed_under_tMap
import Theorems.hex_04.hex_74.Thm_GlobalTheory_TensorSiegel_tensor_siegel_lattices
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ce.hex_12.Thm_GlobalTheory_TorusTransfer_exists_siegel_coordinates
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_6f.hex_d5.Thm_GlobalTheory_UnifTransport_transport_uniformisation
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_3b.hex_8a.Thm_GlobalTheory_exists_siegel_coordinates
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.laurentEval_single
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
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SharpGood
namespace GlobalTheory.SharpGood
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ThetaUnifAV → ∀ (h g : ℕ) (W : Matrix (Fin 8) (Fin 8) ℤ) (J : Type) [Finite J] (a : J → Matrix (Fin 8) (Fin 8) ℤ) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))), IsE8 W → IsSharpBasis W bas → (W + W.transpose) * a w = W → (W + W.transpose) * a w' = W.transpose → (∀ u v, ∃ j, a j = Matrix.single u v 1) → ∃ (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ : ℕ), ∀ n : ℕ, n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ N' : ℕ, N' = n ^ j → ∀ (o : Type) [CommRing o] (b : TBase o (N' ^ 2)) (em : o →+* ℂ), GoodClass em (SharpClass (b := b) W a bas em) Mat κ w w' (h * (h + 1) / 2) := by
  intro L₁ L₂ hgen hunif h g W J _ a w w' bas hE hbas hw hw' _
  classical
  obtain ⟨σ⟩ := nonempty_index_equiv bas
  obtain ⟨EF, hEF⟩ := exists_tensor_form h (W + W.transpose)
  have hGs : (W + W.transpose).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  obtain ⟨hbij, hdom, hinj, hκ⟩ :=
    GlobalTheory.TensorSiegel.tensor_siegel_lattices h g (W + W.transpose) σ EF hGs hE.1 hE.2 hEF
  choose κ₀ hκ₀ using hκ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, ∀ j, κ₀ (a j) ≤ κ :=
    (Set.finite_range fun j => κ₀ (a j)).bddAbove.imp fun κ hκ j => hκ ⟨j, rfl⟩
  obtain ⟨B, τ, hBo, hBc, hτd, hτ, hτs⟩ := GlobalTheory.exists_siegel_coordinates h
  have hQ : ∀ bb, ∃ (Q : (Fin 8 → (Fin h ⊕ Fin h → ℤ)) →+ (Fin g → ℂ))
      (Hm : Matrix (Fin g) (Fin g) ℂ), bb ∈ B →
      (∀ x u i, Q x (σ (u, i)) = (τ bb).mulVec (fun i' => (x u (.inl i') : ℂ)) i + (x u (.inr i) : ℂ)) ∧
      (Function.Injective Q ∧ DiscreteTopology (Q).range ∧ Submodule.span ℝ (Set.range Q) = ⊤ ∧
        (Hm).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) ∧
        ∀ x y, (hermForm Hm (Q x) (Q y)).im = EF x y) := by
    intro bb
    by_cases hb : bb ∈ B
    · obtain ⟨Q, Hm, hh⟩ := hdom (τ bb) (hτ bb hb)
      exact ⟨Q, Hm, fun _ => hh⟩
    · exact ⟨0, 0, fun hb' => absurd hb' hb⟩
  choose Q Hm hQ using hQ
  have hsum : a w + a w' = 1 := by
    have hu : IsUnit (W + W.transpose) := by
      rw [Matrix.isUnit_iff_isUnit_det, hE.2]; exact isUnit_one
    apply hu.mul_left_cancel
    rw [_root_.mul_add, hw, hw', _root_.mul_one]
  have hadj : (a w).transpose * (W + W.transpose) = (W + W.transpose) * a w' := by
    rw [hw']
    conv_rhs => rw [← hw]
    rw [Matrix.transpose_mul, hGs.eq]
  refine ⟨fun j => Matrix.of fun i' i =>
    bas.symm (fun u => ∑ v, a j u v • bas (Pi.single i 1) v) i', κ, fun n hn hodd => ?_⟩
  obtain ⟨j₀, hj₀⟩ := GlobalTheory.T.goodThetaClass_of_lattice_families L₁ L₂ hgen hunif g J (fun j => Matrix.of fun i' i =>
    bas.symm (fun u => ∑ v, a j u v • bas (Pi.single i 1) v) i') κ n w w' hn hodd
  refine ⟨j₀, fun j hj N' hN o _ b em => ?_⟩
  have hk : N' ^ 2 ≠ 0 := by
    rw [hN]; exact pow_ne_zero _ (pow_ne_zero _ hn.ne_zero)
  have hζ : em (b.ζ : o) ≠ 0 := (b.ζ.isUnit.map em).ne_zero
  obtain ⟨r, ms, hms, hrep⟩ := exists_hom_representatives (ν := Fin h ⊕ Fin h) (N' ^ 2) hk
    (fun m => ∀ x y, Complex.exp (-(2 * Real.pi * Complex.I) * (omegaStd (m x) (m y) : ℂ)
      / ((N' ^ 2 : ℕ) : ℂ)) = em (b.ζ : o) ^ omegaStd x y)
  refine hj₀ j hj N' hN o b em _ _ r (fun _ => Fin 8 → (Fin h ⊕ Fin h → ℤ)) (fun _ => EF)
    (fun p i u => ms p (bas (Pi.single i 1) u)) (fun _ j x u => ∑ v, a j u v • x v)
    (fun _ => B) (fun _ => Q) (fun _ => Hm) ?_ ?_ ?_ ?_
  · exact fun t t' ht hm => (GlobalTheory.T.sharpClass_prim_and_closed_under_tMap hgen o g _ J b em w w' h W a bas t ht).2 t' hm
  · exact fun t ht => (GlobalTheory.T.sharpClass_prim_and_closed_under_tMap hgen o g _ J b em w w' h W a bas t ht).1 hE hw hw'
  · intro p
    refine ⟨hbij, hBo, hBc.isPreconnected, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      refine differentiableOn_pi.2 fun c => ?_
      obtain ⟨⟨u, i⟩, rfl⟩ := σ.surjective c
      refine DifferentiableOn.congr
        (f := fun bb => ∑ i', τ bb i i' * (x u (.inl i') : ℂ) + (x u (.inr i) : ℂ)) ?_ ?_
      · refine Differentiable.differentiableOn ?_
        exact (Differentiable.fun_sum fun i' _ => (hτd i i').mul_const _).add_const _
      · intro bb hb
        exact (hQ bb hb).1 x u i
    · intro x
      funext u
      have h1 : ∀ v, a w u v + a w' u v = (1 : Matrix (Fin 8) (Fin 8) ℤ) u v := fun v => by
        rw [← hsum]; rfl
      show ∑ v, a w u v • x v + ∑ v, a w' u v • x v = x u
      rw [← Finset.sum_add_distrib]
      simp only [← add_smul, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · intro x y
      rw [hEF, hEF]
      exact tensor_form_adjoint _ _ _ hadj x y
    · intro i₁ i₂
      rw [hEF, ← hbas i₁ i₂]
      exact exp_sum_eq _ _ hζ _ _ _ fun u v => hms p _ _
    · intro j₁ i₁
      refine ⟨0, ?_⟩
      rw [smul_zero, add_zero]
      exact action_on_basis bas (a j₁) (ms p) i₁
    · intro bb hb
      exact ⟨(hQ bb hb).2, fun j₁ =>
        hκ₀ (a j₁) κ (hκ j₁) (τ bb) (Q bb) (Hm bb) (hτ bb hb) (hQ bb hb).1 (hQ bb hb).2⟩
    · intro bb hb z' hz' he
      have h1 := hinj (τ bb) (τ z') (Q bb) (Q z') (hQ bb hb).1 (hQ z' hz').1 he
      exact (hτs (τ bb) (hτ bb hb).1 (hτ bb hb).2).unique ⟨hb, rfl⟩ ⟨hz', h1.symm⟩
    · intro bb hb t hu _
      exact GlobalTheory.T.eighthPower_theta_object_of_uniformisation L₁ L₂ hgen hunif o g _ J b em w w' h W a bas σ EF hE hbas hw hw' hEF t
        (τ bb) (ms p) (Q bb) (Hm bb) (hτ bb hb) (hms p) (hQ bb hb).1 (hQ bb hb).2 hu
  · intro t ht
    obtain ⟨τ₀, m, Q₀, H₀, hτ₀, hm, hQ₀, hpol, hu⟩ :=
      GlobalTheory.T.exists_periods_eighthPower_evenUnimodularBundle L₁ L₂ hgen hunif o g _ J b em w w' h W a bas σ EF hE hbas hw hw' hEF t ht
    obtain ⟨bb, ⟨hb, rfl⟩, -⟩ := hτs τ₀ hτ₀.1 hτ₀.2
    obtain ⟨p, hp⟩ := hrep m hm
    choose y hy using hp
    refine ⟨p, bb, hb, ?_⟩
    refine GlobalTheory.UnifTransport.transport_uniformisation o g _ J b em w w' t _ EF
      (fun i u => m (bas (Pi.single i 1) u)) (fun j x u => ∑ v, a j u v • x v) Q₀ H₀ _ EF
      (fun i u => ms p (bas (Pi.single i 1) u)) (fun j x u => ∑ v, a j u v • x v) (Q bb) (Hm bb)
      (AddEquiv.refl _) (LinearEquiv.refl _ _) hpol (hQ bb hb).2 ?_ (fun _ _ => rfl)
      (fun _ _ => rfl) ?_ hu
    · intro x
      funext c
      obtain ⟨⟨u, i⟩, rfl⟩ := σ.surjective c
      exact ((hQ bb hb).1 x u i).trans (hQ₀ x u i).symm
    · intro i
      exact ⟨fun u => y (bas (Pi.single i 1) u), funext fun u => hy _⟩
end GlobalTheory.SharpGood
