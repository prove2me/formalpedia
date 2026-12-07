-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.exists_originData
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:24.527753+00:00
-- url     : https://prove2.me/submissions/e862fbc1-4006-48d5-8c9a-aa58f9f2b93b

import Mathlib
import Theorems.hex_ec.hex_c5.Thm_WeilConjectures_PoincareDuality_AcycLocal_indModel_adjoinRoot
import Theorems.hex_dd.hex_f9.Thm_WeilConjectures_PoincareDuality_AcycLocal_kc_data
import Theorems.hex_4c.hex_52.Thm_WeilConjectures_PoincareDuality_Normalization_finiteNormalization_of_ringEquiv
import Theorems.hex_0f.hex_d4.Thm_WeilConjectures_PoincareDuality_Normalization_finite_integralClosure_of_indEtale
import Theorems.hex_64.hex_15.Thm_WeilConjectures_PoincareDuality_Normalization_indEtaleQuot_of_indEtale
import Theorems.hex_f1.hex_f8.Thm_WeilConjectures_PoincareDuality_Normalization_indEtale_osh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.exists_originData`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

end Core

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD IndEtaleQuot.noeth IndEtaleQuot.prime

theorem finiteNormalization_of_indEtaleQuot {B : Type} [CommRing B] [IsDomain B]
    (M : IndEtaleQuot B) : FiniteNormalization B :=
  finiteNormalization_of_ringEquiv M.e
    (finite_integralClosure_of_indEtale M.finC M.indEtale M.q M.liesOver)

end WeilConjectures.PoincareDuality.Normalization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section Descent

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X)

end Descent

section Radicial

variable {A : Type}
  [CommRing A]
  (B : Type)
  [CommRing B]
  [Algebra A B]
  {K : Type}
  [Field K]
  (K₁ : Type)
  [Field K₁]
  [Algebra K K₁]

end Radicial

section Origin

theorem finiteNormalization_of_indModel_quot {B : Type} [CommRing B] (hB : IndModel B)
    (q : Ideal B) [q.IsPrime] : FiniteNormalization (B ⧸ q) := by
  obtain ⟨hBn, k, hk, R₀, hR₀, hkR₀, hft, hR₀B, hind⟩ := hB
  obtain ⟨M⟩ := indEtaleQuot_of_indEtale (k := k) hind q
  exact finiteNormalization_of_indEtaleQuot M

theorem finiteNormalization_of_indModel_finite {B : Type} [CommRing B] (hB : IndModel B)
    (D : Type) [CommRing D] [IsDomain D] [Algebra B D] [Module.Finite B D] :
    FiniteNormalization D := by
  classical
  haveI : Algebra.IsIntegral B D := Algebra.IsIntegral.of_finite B D
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := D)
  have key : ∀ t : Finset D, ∃ (B' : Type) (_ : CommRing B') (_ : IndModel B') (j : B →+* B')
      (h : B' →+* D), h.comp j = algebraMap B D ∧ ∀ x ∈ t, x ∈ h.range := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨B, inferInstance, hB, RingHom.id B, algebraMap B D, rfl,
        fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
    | insert x t hxt ih =>
      obtain ⟨B', _, hB', j, h, hj, ht⟩ := ih
      obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := B) x
      have hg : (p.map j).eval₂ h x = 0 := by rw [Polynomial.eval₂_map, hj]; exact hp
      refine ⟨AdjoinRoot (p.map j), inferInstance, indModel_adjoinRoot hB' _ (hpm.map j),
        (AdjoinRoot.of _).comp j, AdjoinRoot.lift h x hg, ?_, fun y hy ↦ ?_⟩
      · refine RingHom.ext fun b ↦ ?_
        rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.lift_of, ← RingHom.comp_apply, hj]
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact ⟨AdjoinRoot.root _, AdjoinRoot.lift_root hg⟩
        · obtain ⟨z, hz⟩ := ht y hy
          exact ⟨AdjoinRoot.of _ z, by rw [AdjoinRoot.lift_of, hz]⟩
  obtain ⟨B', _, hB', j, h, hj, hs'⟩ := key s
  have hsurj : Function.Surjective h := by
    intro y
    have hy : y ∈ Submodule.span B (s : Set D) := by rw [hs]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx => exact hs' x hx
    | zero => exact ⟨0, map_zero h⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | smul b x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨j b * a, by rw [map_mul, ← RingHom.comp_apply, hj, ha, Algebra.smul_def]⟩
  haveI : (RingHom.ker h).IsPrime := RingHom.ker_isPrime h
  exact finiteNormalization_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
    (finiteNormalization_of_indModel_quot hB' _)

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {A : Type}
  [CommRing A]
  [HenselianLocalRing A]
  [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A)
  (hℓ : IsUnit (ℓ : A))
  {K : Type}
  [Field K]
  [IsSepClosed K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

omit [Fact ℓ.Prime] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] in
include hA in

theorem finiteNormalization_finite_A1 (g : Polynomial A) (hg : g.Monic) (D : Type) [CommRing D]
    [IsDomain D] [Algebra (A1 g) D] [Module.Finite (A1 g) D] : FiniteNormalization D := by
  obtain ⟨S₀, k, hk, hkp, σ, hσ, Ω', hΩ', hΩs, s, ⟨e⟩⟩ := hA
  obtain ⟨R₀, hR₀, hkR₀, hft, hR₀A, hind⟩ := indEtale_osh σ s e
  exact finiteNormalization_of_indModel_finite
    (indModel_adjoinRoot ⟨inferInstance, k, hk, R₀, hR₀, hkR₀, hft, hR₀A, hind⟩ g hg) D

omit [Fact ℓ.Prime] in
include hA hℓ ha₁ ha₂ hK in

/-- Data for the reduction to the origin -/
theorem _root_.solution :
    ∃ (A₁ : Type) (_ : CommRing A₁) (_ : HenselianLocalRing A₁)
      (_ : IsSepClosed (ResidueField A₁)) (_ : IsNoetherianRing A₁) (K₁ : Type) (_ : Field K₁)
      (_ : IsSepClosed K₁) (_ : Algebra K K₁) (_ : IsPurelyInseparable K K₁) (t₁ : A₁ →+* K₁)
      (_ : IsAlgOver t₁) (_ : (ℓ : K₁) ≠ 0) (_ : IsUnit (ℓ : A₁))
      (_ : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra A₁ D] [Module.Finite A₁ D],
        FiniteNormalization D),
      letI := (tBase A₁ (maximalIdeal A₁)).toAlgebra; letI := t₁.toAlgebra
      letI : Algebra A (OSh a) := (baseOSh a).toAlgebra; letI : Algebra A K := (baseK t).hom.toAlgebra
      letI : Algebra A K₁ := ((algebraMap K K₁).comp (baseK t).hom).toAlgebra
      ∃ (χ : OSh a ⊗[A] K →+* THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁)
        (lam : THens A₁ (maximalIdeal A₁) ⊗[A₁] K₁ →+* OSh a ⊗[A] K₁),
        ∀ x, lam (χ x) = tensorRight (OSh a) (baseK t).hom K₁ x := by
  haveI hPm : (Px a).IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp ha₁
  have hPc : (Px a).comap Polynomial.C = maximalIdeal A := by
    have h := congrArg (fun x : Spec (.of A) ↦ (x : PrimeSpectrum A).asIdeal) ha₂
    exact h
  obtain ⟨g, hg, hH, hN, hR, K₁, hK₁, hKK, hKf, φ₁, -, hφ₁alg, χ, lam, hlam⟩ :=
    kc_data a hPc (baseK t).hom hK
  haveI : Algebra.IsAlgebraic K K₁ := Algebra.IsAlgebraic.of_finite K K₁
  haveI : IsSepClosed K₁ := Algebra.IsAlgebraic.isSepClosed (F := K)
  have hℓK : (ℓ : K) ≠ 0 := by
    have := hℓ.map (baseK t).hom
    rw [map_natCast] at this
    exact this.ne_zero
  have hℓ₁ : (ℓ : K₁) ≠ 0 := by
    rw [← map_natCast (algebraMap K K₁)]; exact (map_ne_zero _).2 hℓK
  exact ⟨A1 g, inferInstance, hH, hR, hN, K₁, hK₁, inferInstance, hKK, inferInstance, φ₁, hφ₁alg,
    hℓ₁, (by simpa using hℓ.map (algebraMap A (A1 g))),
    fun D _ _ _ _ ↦ finiteNormalization_finite_A1 hA g hg D, χ, lam, hlam⟩

end Origin

end WeilConjectures.PoincareDuality.AcycLocal
end

end
