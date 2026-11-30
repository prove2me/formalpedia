-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstApprox.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:55:30.494488+00:00
-- url     : https://prove2.me/submissions/186e149a-17df-418e-b031-e2a9ed118a94

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_02.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFiniteAlgebraJacobsonRadical
import Definitions.hex_86.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensor
import Definitions.hex_90.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicAlgebraHilbertNinety
import Theorems.hex_8a.hex_d9.Thm_GlobalTheory_CompanionTheory_FirstApprox_res_fixed
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_CompanionTheory_FirstApprox_res_compare
import Theorems.hex_6b.hex_de.Thm_GlobalTheory_CompanionTheory_JacUnit_main
import Theorems.hex_06.hex_65.Thm_GlobalTheory_CompanionTheory_LocalFinite_map_maximalIdeal_le_jacobson_and_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.FirstApprox
private theorem tensorProduct_congr_refl_pow_tmul_lemma {O O' κ : Type} [CommRing O] [CommRing O']
    [Algebra O O'] [CommRing κ] [Algebra O κ] (τ : O' ≃ₐ[O] O') (j : ℕ) (k : κ) (x : O') :
    (Algebra.TensorProduct.congr (AlgEquiv.refl : κ ≃ₐ[κ] κ) τ ^ j) (k ⊗ₜ[O] x) =
      k ⊗ₜ[O] (τ ^ j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply,
      Algebra.TensorProduct.congr_apply]
    exact Algebra.TensorProduct.map_tmul ..
end GlobalTheory.CompanionTheory.FirstApprox
end

set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstApprox
namespace GlobalTheory.CompanionTheory.FirstApprox
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.N1 → ∀ (O O' R : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)] [CommRing O'] [Algebra O O'] [Module.Finite O O'] [Module.Free O O'] [CommRing R] [Algebra O R] [Module.Finite O R] (ℓ : ℕ) (τ : O' ≃ₐ[O] O'), 0 < ℓ → τ ^ ℓ = 1 → (∀ z : O', τ z = z → z ∈ Set.range (algebraMap O O')) → (∃ x y : Fin ℓ → O', ∀ j < ℓ, ∑ i, x i * (τ ^ j) (y i) = if j = 0 then 1 else 0) → (∃ a : O', ∑ j ∈ Finset.range ℓ, (τ ^ j) a = 1) → ∀ r : Rˣ, ∃ s : (O' ⊗[O] R)ˣ, (∏ j ∈ Finset.range ℓ, Algebra.TensorProduct.map ((τ ^ j : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O R) (s : O' ⊗[O] R)) - (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) (r : R) ∈ Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) (⊥ : Ideal R).jacobson := by
  intro hNI O O' R _ _ _ _ _ _ _ _ _ _ _ _ ℓ τ hℓ hτ hfix hdual htr r
  obtain ⟨J, hJ⟩ : ∃ J : Ideal R, J = (⊥ : Ideal R).jacobson := ⟨_, rfl⟩
  have hmJ : Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) ≤ J :=
    hJ ▸ (GlobalTheory.CompanionTheory.LocalFinite.map_maximalIdeal_le_jacobson_and_pow_le O R).1
  letI : Algebra (IsLocalRing.ResidueField O) (R ⧸ J) :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal O) (algebraMap O (R ⧸ J)) fun c hc => by
      first
        | exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmJ (Ideal.mem_map_of_mem _ hc))
        | (rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
           exact hmJ (Ideal.mem_map_of_mem _ hc))).toAlgebra
  haveI : IsScalarTower O (IsLocalRing.ResidueField O) (R ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  haveI : Module.Finite O (R ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O J).toLinearMap (Ideal.Quotient.mkₐ_surjective O J)
  haveI : Module.Finite (IsLocalRing.ResidueField O) (R ⧸ J) :=
    Module.Finite.of_restrictScalars_finite O _ _
  have hrad : J.IsRadical := by
    rw [hJ]
    exact Ideal.radical_le_jacobson.trans Ideal.jacobson_idem.le
  haveI : IsReduced (R ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp hrad
  haveI : Module.Finite (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O ⊗[O] O') :=
    Module.Finite.base_change O _ O'
  have hres : Function.Surjective (algebraMap O (IsLocalRing.ResidueField O)) :=
    IsLocalRing.residue_surjective
  obtain ⟨x, y, hxy⟩ := hdual
  have hτ' : Algebra.TensorProduct.congr
      (AlgEquiv.refl : IsLocalRing.ResidueField O ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O)
      τ ^ ℓ = 1 := by
    refine AlgEquiv.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul k w => rw [tensorProduct_congr_refl_pow_tmul_lemma, hτ]; rfl
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hfix' : ∀ z : IsLocalRing.ResidueField O ⊗[O] O',
      Algebra.TensorProduct.congr
        (AlgEquiv.refl : IsLocalRing.ResidueField O ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O)
        τ z = z →
      z ∈ Set.range (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O ⊗[O] O')) :=
    fun z hz => GlobalTheory.CompanionTheory.FirstApprox.res_fixed O O'
      (IsLocalRing.ResidueField O) ℓ τ hres hℓ hτ hfix htr z hz
  have hdual' : ∃ x' y' : Fin ℓ → IsLocalRing.ResidueField O ⊗[O] O', ∀ j < ℓ,
      ∑ i, x' i * (Algebra.TensorProduct.congr
        (AlgEquiv.refl : IsLocalRing.ResidueField O ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O)
        τ ^ j) (y' i) = if j = 0 then 1 else 0 := by
    refine ⟨fun i => 1 ⊗ₜ[O] x i, fun i => 1 ⊗ₜ[O] y i, fun j hj => ?_⟩
    simp only [tensorProduct_congr_refl_pow_tmul_lemma, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [← TensorProduct.tmul_sum, hxy j hj]
    split_ifs
    · exact (Algebra.TensorProduct.one_def).symm
    · exact TensorProduct.tmul_zero _ _
  obtain ⟨sb, hsb⟩ := hNI (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O ⊗[O] O') (R ⧸ J) ℓ
    (Algebra.TensorProduct.congr
      (AlgEquiv.refl : IsLocalRing.ResidueField O ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O) τ)
    hℓ hτ' hfix' hdual' (Units.map (Ideal.Quotient.mk J).toMonoidHom r)
  obtain ⟨ψ, hψs, hψk, hψi, hψe⟩ := GlobalTheory.CompanionTheory.FirstApprox.res_compare O O' R
    (IsLocalRing.ResidueField O) (R ⧸ J) (Ideal.Quotient.mkₐ O J) (Ideal.Quotient.mkₐ_surjective O J)
  have hkerπ : RingHom.ker (Ideal.Quotient.mkₐ O J) = J := by
    ext w
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hkerπ] at hψk
  obtain ⟨s0, hs0⟩ := hψs ↑sb
  obtain ⟨t0, ht0⟩ := hψs ↑(sb⁻¹)
  have hunit : IsUnit s0 := by
    have h1 : s0 * t0 - 1 ∈ Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) J :=
      hψk (by rw [RingHom.mem_ker, map_sub, map_mul, hs0, ht0, Units.mul_inv, map_one, sub_self])
    have h2 : IsUnit (1 + (s0 * t0 - 1)) :=
      GlobalTheory.CompanionTheory.JacUnit.main O O' R _ (by rw [← hJ]; exact h1)
    rw [show (1 : O' ⊗[O] R) + (s0 * t0 - 1) = s0 * t0 by ring] at h2
    exact isUnit_of_mul_isUnit_left h2
  have hmap : ∀ j : ℕ, Algebra.TensorProduct.map (AlgHom.id (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O))
      ((τ ^ j : O' ≃ₐ[O] O').toAlgHom) =
      (Algebra.TensorProduct.congr
        (AlgEquiv.refl : IsLocalRing.ResidueField O ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O)
        τ ^ j).toAlgHom := by
    intro j
    refine AlgHom.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul k w =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_eq_coe,
        AlgEquiv.coe_algHom, tensorProduct_congr_refl_pow_tmul_lemma]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec, ← hJ]
  refine hψk ?_
  rw [RingHom.mem_ker, map_sub, map_prod]
  simp_rw [hψe]
  rw [hψi, hs0, sub_eq_zero]
  refine Eq.trans ?_ (hsb.trans ?_)
  · refine Finset.prod_congr rfl fun j _ => ?_
    exact congrArg (fun g : (IsLocalRing.ResidueField O ⊗[O] O') →ₐ[IsLocalRing.ResidueField O]
        (IsLocalRing.ResidueField O ⊗[O] O') =>
      Algebra.TensorProduct.map g (AlgHom.id (IsLocalRing.ResidueField O) (R ⧸ J)) (sb : _)) (hmap j)
  · first
      | rfl
      | simp [Units.coe_map]
end GlobalTheory.CompanionTheory.FirstApprox
