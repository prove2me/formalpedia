-- Prove2me | solution 1 for GlobalTheory.AdaptedBasis.exists_adapted_basis_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:17.890296+00:00
-- url     : https://prove2.me/submissions/b1424e36-447c-4411-a1f1-6fb5146b6c17

import Mathlib
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplement
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_AdaptedBasis_exists_basis_baseChange_of_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.AdaptedBasis
namespace GlobalTheory.AdaptedBasis
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (g : ℕ) (P : Submodule R M),
    (∃ N : Submodule R M, IsCompl P N) → Module.Finite R M → Module.Projective R M →
    (∀ q : PrimeSpectrum R, Module.rankAtStalk M q = 2 * g) →
    Module.Finite R P → Module.Projective R P → (∀ q : PrimeSpectrum R, Module.rankAtStalk P q = g) →
    ∀ q : PrimeSpectrum R, ∃ r : R, r ∈ q.asIdeal.primeCompl ∧
      ∀ (R' : Type) [CommRing R'] [Algebra R R'] [IsLocalization.Away r R']
        (M' : Type*) [AddCommGroup M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
        (f : M →ₗ[R] M'), IsLocalizedModule (Submonoid.powers r) f →
        ∃ c : Module.Basis (Fin (2 * g)) R' M',
          Submodule.span R' (f '' P) = Submodule.span R' (c '' {j | (j : ℕ) < g}) := by
  intro R _ M _ _ g P ⟨N, hN⟩ hM hMp hMr hP hPp hPr q
  let e := Submodule.prodEquivOfIsCompl P N hN
  let π : M →ₗ[R] N := LinearMap.snd R P N ∘ₗ e.symm.toLinearMap
  have hπ : π ∘ₗ N.subtype = LinearMap.id := by
    ext x
    simp [π, e]
  haveI : Module.Projective R N := Module.Projective.of_split N.subtype π hπ
  haveI : Module.Finite R N :=
    Module.Finite.of_surjective π fun x => ⟨x, LinearMap.congr_fun hπ x⟩
  have hNr : Module.rankAtStalk N q = g := by
    have h1 := congrFun (Module.rankAtStalk_eq_of_equiv e) q
    rw [Module.rankAtStalk_prod, Pi.add_apply, hMr, hPr] at h1
    omega
  obtain ⟨r₁, hr₁, H₁⟩ := exists_basis_baseChange_of_isUnit R P g q (hPr q)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_basis_baseChange_of_isUnit R N g q hNr
  refine ⟨r₁ * r₂, mul_mem hr₁ hr₂, fun R' _ _ _ M' _ _ _ _ f hf => ?_⟩
  have hu : IsUnit (algebraMap R R' r₁ * algebraMap R R' r₂) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r₁ * r₂)
  obtain ⟨b₁⟩ := H₁ R' (isUnit_of_mul_isUnit_left hu)
  obtain ⟨b₂⟩ := H₂ R' (isUnit_of_mul_isUnit_right hu)
  have hbc : IsBaseChange R' f :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers (r₁ * r₂)) R' f).1 hf
  let E : ((R' ⊗[R] P) × (R' ⊗[R] N)) ≃ₗ[R'] M' :=
    (TensorProduct.prodRight R R' R' P N).symm ≪≫ₗ
      (e.baseChange R R' _ _) ≪≫ₗ hbc.equiv
  let ι : R' ⊗[R] P →ₗ[R'] M' := E.toLinearMap ∘ₗ LinearMap.inl R' _ _
  have hι (x : P) : ι (1 ⊗ₜ x) = f x := by
    have : (TensorProduct.prodRight R R' R' P N).symm ((1 : R') ⊗ₜ[R] x, 0) =
        (1 : R') ⊗ₜ[R] (x, (0 : N)) := by
      rw [LinearEquiv.symm_apply_eq]
      simp
    simp [ι, E, this, e]
  let σ : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  refine ⟨((b₁.prod b₂).map E).reindex σ, ?_⟩
  have h1 : Submodule.span R' (f '' P) = LinearMap.range ι := by
    rw [LinearMap.range_eq_map, ← Submodule.baseChange_top (A := R'), Submodule.baseChange_eq_span,
      Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨1 ⊗ₜ ⟨x, hx⟩, ⟨⟨x, hx⟩, trivial, rfl⟩, hι _⟩
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨x, x.2, (hι x).symm⟩
  rw [h1, LinearMap.range_eq_map, ← b₁.span_eq, Submodule.map_span]
  congr 1
  have h2 (i : Fin g) : (((b₁.prod b₂).map E).reindex σ) (σ (Sum.inl i)) = ι (b₁ i) := by
    simp [ι]
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨σ (Sum.inl i), by simp [σ], h2 i⟩
  · rintro ⟨j, hj, rfl⟩
    have : j = σ (Sum.inl ⟨j, hj⟩) := by
      ext
      simp [σ]
    exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, by rw [← h2, ← this]⟩
end GlobalTheory.AdaptedBasis
