-- Prove2me | solution 1 for GlobalTheory.SharpGood.goodClass_sharpClass
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:13:59.978398+00:00
-- url     : https://prove2.me/submissions/224ef4b5-4498-40bf-9454-8c95d4bda6d3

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
import Theorems.hex_ae.hex_06.Thm_GlobalTheory_SharpGood_action_on_basis
import Theorems.hex_d6.hex_dc.Thm_GlobalTheory_SharpGood_exists_hom_representatives
import Theorems.hex_e2.hex_1b.Thm_GlobalTheory_SharpGood_exists_tensor_form
import Theorems.hex_63.hex_b2.Thm_GlobalTheory_SharpGood_exp_sum_eq
import Theorems.hex_b6.hex_58.Thm_GlobalTheory_SharpGood_nonempty_index_equiv
import Theorems.hex_de.hex_f7.Thm_GlobalTheory_SharpGood_tensor_form_adjoint
import Theorems.hex_f5.hex_28.Thm_GlobalTheory_T_eighthPower_theta_object_of_uniformisation
import Theorems.hex_f0.hex_9e.Thm_GlobalTheory_T_exists_periods_eighthPower_evenUnimodularBundle
import Theorems.hex_39.hex_3b.Thm_GlobalTheory_T_goodThetaClass_of_lattice_families
import Theorems.hex_5f.hex_82.Thm_GlobalTheory_T_sharpClass_prim_and_closed_under_tMap
import Theorems.hex_04.hex_74.Thm_GlobalTheory_TensorSiegel_tensor_siegel_lattices
import Theorems.hex_6f.hex_d5.Thm_GlobalTheory_UnifTransport_transport_uniformisation
import Theorems.hex_3b.hex_8a.Thm_GlobalTheory_exists_siegel_coordinates
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SharpGood
theorem solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ThetaUnifAV → ∀ (h g : ℕ) (W : Matrix (Fin 8) (Fin 8) ℤ) (J : Type) [Finite J] (a : J → Matrix (Fin 8) (Fin 8) ℤ) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))), IsE8 W → IsSharpBasis W bas → (W + W.transpose) * a w = W → (W + W.transpose) * a w' = W.transpose → (∀ u v, ∃ j, a j = Matrix.single u v 1) → ∃ (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ : ℕ), ∀ n : ℕ, n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ N' : ℕ, N' = n ^ j → ∀ (o : Type) [CommRing o] (b : TBase o (N' ^ 2)) (em : o →+* ℂ), GoodClass em (SharpClass (b := b) W a bas em) Mat κ w w' (h * (h + 1) / 2) := by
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
