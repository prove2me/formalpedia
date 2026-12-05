-- Prove2me | solution 1 for WeilConjectures.Etale.torsor_components_isGalois
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:21.01116+00:00
-- url     : https://prove2.me/submissions/ec00736a-dc7f-4cf0-89fb-3086e79b9f7b

import Mathlib
import Theorems.hex_f3.hex_72.Thm_WeilConjectures_Etale_etale_quotient_minimalPrime
import Theorems.hex_7e.hex_b7.Thm_WeilConjectures_Etale_isGalois_and_card_eq_of_simplyTransitive
import Theorems.hex_16.hex_11.Thm_WeilConjectures_Etale_minimalPrimes_of_finite_etale
import Theorems.hex_4c.hex_30.Thm_WeilConjectures_Etale_torsor_ring_simplyTransitive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.torsor_components_isGalois`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped nonZeroDivisors

namespace WeilConjectures.Etale

/-- Components of a finite étale torsor over a normal domain are Galois -/
theorem _root_.solution (S : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [IsNoetherianRing S] {M : Type*} [AddCommGroup M] [Finite M]
    (P : FEtTorsor (Spec (.of S)) M) :
    letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
    Module.Finite S Γ(P.E, ⊤) ∧ Algebra.Etale S Γ(P.E, ⊤) ∧
      (minimalPrimes Γ(P.E, ⊤)).Finite ∧ IsReduced Γ(P.E, ⊤) ∧
      (∀ q ∈ minimalPrimes Γ(P.E, ⊤), ∀ q' ∈ minimalPrimes Γ(P.E, ⊤), q ≠ q' → q ⊔ q' = ⊤) ∧
      ∀ q ∈ minimalPrimes Γ(P.E, ⊤),
        Algebra.Etale S (Γ(P.E, ⊤) ⧸ q) ∧ Module.Finite S (Γ(P.E, ⊤) ⧸ q) ∧
        ∀ (K L : Type) [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
          [Algebra (Γ(P.E, ⊤) ⧸ q) L] [IsFractionRing (Γ(P.E, ⊤) ⧸ q) L] [Algebra S L]
          [IsScalarTower S (Γ(P.E, ⊤) ⧸ q) L] [Algebra K L] [IsScalarTower S K L],
          IsGalois K L ∧ FiniteDimensional K L ∧ Module.finrank K L ∣ Nat.card M := by
  letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
  obtain ⟨hfin, het, -⟩ :=
    torsor_ring_simplyTransitive P (AlgebraicClosure (FractionRing S)) (algebraMap S _)
  haveI : Module.Finite S Γ(P.E, ⊤) := hfin
  haveI : Algebra.Etale S Γ(P.E, ⊤) := het
  obtain ⟨hmf, hred, hcop, -⟩ := minimalPrimes_of_finite_etale S Γ(P.E, ⊤)
  refine ⟨hfin, het, hmf, hred, hcop, fun q hq ↦ ?_⟩
  obtain ⟨het', hfin'⟩ := etale_quotient_minimalPrime S Γ(P.E, ⊤) q hq
  refine ⟨het', hfin', fun K L _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  haveI : q.IsPrime := hq.1.1
  haveI : Module.Finite S (Γ(P.E, ⊤) ⧸ q) := hfin'
  haveI : Algebra.Etale S (Γ(P.E, ⊤) ⧸ q) := het'
  haveI : FaithfulSMul S (Γ(P.E, ⊤) ⧸ q) := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  haveI : Algebra.IsIntegral S (Γ(P.E, ⊤) ⧸ q) := inferInstance
  haveI : Module.Finite K L :=
    Module.Finite.of_isLocalization S (Γ(P.E, ⊤) ⧸ q) (Rₚ := K) (Sₚ := L) S⁰
  haveI : Algebra.IsSeparable K L := by
    haveI : Algebra.FormallyUnramified (Γ(P.E, ⊤) ⧸ q) L :=
      Algebra.FormallyUnramified.of_isLocalization (Γ(P.E, ⊤) ⧸ q)⁰
    haveI : Algebra.FormallyUnramified S L :=
      Algebra.FormallyUnramified.comp S (Γ(P.E, ⊤) ⧸ q) L
    haveI : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_restrictScalars S K L
    exact Algebra.FormallyUnramified.isSeparable K L

  haveI : IsScalarTower S K (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun s ↦ by
    rw [IsScalarTower.algebraMap_apply S L (AlgebraicClosure L),
      IsScalarTower.algebraMap_apply S K L, ← IsScalarTower.algebraMap_apply K L]
  have hinjΩ : Function.Injective (algebraMap S (AlgebraicClosure L)) := by
    rw [IsScalarTower.algebraMap_eq S K (AlgebraicClosure L)]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective S K)

  let σ : M → Γ(P.E, ⊤) → Γ(P.E, ⊤) := fun m x ↦ torsorRingAut P m x
  have hσ0 : ∀ x, σ 0 x = x := fun x ↦ by
    change (P.act 0).appTop.hom x = x
    rw [P.act_zero]
    rfl
  have hσadd : ∀ a b x, σ (a + b) x = σ a (σ b x) := fun a b x ↦ by
    change (P.act (a + b)).appTop.hom x = (P.act a).appTop.hom ((P.act b).appTop.hom x)
    rw [P.act_add, Scheme.Hom.comp_appTop]
    rfl

  have key : ∀ φ ψ : Γ(P.E, ⊤) →+* AlgebraicClosure L,
      (∀ s, φ (algebraMap S _ s) = algebraMap S (AlgebraicClosure L) s) →
      (∀ s, ψ (algebraMap S _ s) = algebraMap S (AlgebraicClosure L) s) →
      ∃! m : M, ∀ x, ψ x = φ (σ m x) := by
    intro φ ψ hφ hψ
    obtain ⟨-, -, h3⟩ := torsor_ring_simplyTransitive P (AlgebraicClosure L)
      (algebraMap S (AlgebraicClosure L))
    letI : Algebra S (AlgebraicClosure L) := (algebraMap S (AlgebraicClosure L)).toAlgebra
    obtain ⟨m, hm, huniq⟩ := h3 ⟨φ, fun s ↦ hφ s⟩ ⟨ψ, fun s ↦ hψ s⟩
    exact ⟨m, fun x ↦ AlgHom.congr_fun hm x,
      fun m' hm' ↦ huniq m' (AlgHom.ext fun x ↦ hm' x)⟩

  let H : AddSubgroup M :=
    { carrier := {m | ∀ x, x ∈ q ↔ σ m x ∈ q}
      zero_mem' := fun x ↦ by rw [hσ0]
      add_mem' := fun {a b} ha hb x ↦ by
        change _ ↔ σ (a + b) x ∈ q
        rw [hσadd]
        exact (hb x).trans (ha _)
      neg_mem' := fun {a} ha x ↦ by
        change _ ↔ σ (-a) x ∈ q
        have := ha (σ (-a) x)
        rw [← hσadd, add_neg_cancel, hσ0] at this
        exact this.symm }
  have hmap : ∀ m ∈ H, q = q.map ((torsorRingAut P m : Γ(P.E, ⊤) ≃ₐ[S] Γ(P.E, ⊤)) :
      Γ(P.E, ⊤) →+* Γ(P.E, ⊤)) := by
    intro m hm
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hm x).mp hx)
    have h1 : σ (-m) x ∈ q := by
      refine (hm (σ (-m) x)).mpr ?_
      rw [← hσadd, add_neg_cancel, hσ0]
      exact hx
    have h2 : x = σ m (σ (-m) x) := by rw [← hσadd, add_neg_cancel, hσ0]
    rw [h2]
    exact Ideal.mem_map_of_mem _ h1
  let τ : Multiplicative H →* ((Γ(P.E, ⊤) ⧸ q) ≃ₐ[S] (Γ(P.E, ⊤) ⧸ q)) :=
    { toFun := fun g ↦ Ideal.quotientEquivAlg q q (torsorRingAut P (Multiplicative.toAdd g).1)
        (hmap _ (Multiplicative.toAdd g).2)
      map_one' := by
        ext y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk q (σ 0 x) = Ideal.Quotient.mk q x
        rw [hσ0]
      map_mul' := fun a b ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk q (σ ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1) x) =
          Ideal.Quotient.mk q (σ (Multiplicative.toAdd a).1 (σ (Multiplicative.toAdd b).1 x))
        rw [hσadd] }
  have hτ : ∀ g x, τ g (Ideal.Quotient.mk q x) =
      Ideal.Quotient.mk q (σ (Multiplicative.toAdd g).1 x) := fun _ _ ↦ rfl

  let φ₀ : (Γ(P.E, ⊤) ⧸ q) →ₐ[S] AlgebraicClosure L :=
    (IsScalarTower.toAlgHom S L (AlgebraicClosure L)).comp
      (IsScalarTower.toAlgHom S (Γ(P.E, ⊤) ⧸ q) L)

  have hker : ∀ (χ : (Γ(P.E, ⊤) ⧸ q) →ₐ[S] AlgebraicClosure L) (y : Γ(P.E, ⊤) ⧸ q),
      χ y = 0 ↔ y = 0 := by
    intro χ y
    have hb : (RingHom.ker (χ : (Γ(P.E, ⊤) ⧸ q) →+* AlgebraicClosure L)).comap
        (algebraMap S (Γ(P.E, ⊤) ⧸ q)) = ⊥ := by
      refine le_bot_iff.mp fun s hs ↦ ?_
      rw [Ideal.mem_comap, RingHom.mem_ker] at hs
      rw [Ideal.mem_bot]
      refine hinjΩ ?_
      rw [map_zero, ← hs]
      exact (χ.commutes s).symm
    have := Ideal.eq_bot_of_comap_eq_bot hb
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
    have hy : y ∈ RingHom.ker (χ : (Γ(P.E, ⊤) ⧸ q) →+* AlgebraicClosure L) := h
    rwa [this, Ideal.mem_bot] at hy
  have hkerD : ∀ (χ : (Γ(P.E, ⊤) ⧸ q) →ₐ[S] AlgebraicClosure L) (x : Γ(P.E, ⊤)),
      χ (Ideal.Quotient.mk q x) = 0 ↔ x ∈ q := fun χ x ↦
    (hker χ _).trans Ideal.Quotient.eq_zero_iff_mem
  have hcomm : ∀ (χ : (Γ(P.E, ⊤) ⧸ q) →ₐ[S] AlgebraicClosure L) (s : S),
      ((χ : (Γ(P.E, ⊤) ⧸ q) →+* AlgebraicClosure L).comp (Ideal.Quotient.mk q))
        (algebraMap S _ s) = algebraMap S (AlgebraicClosure L) s := fun χ s ↦ by
    change χ (Ideal.Quotient.mk q (algebraMap S Γ(P.E, ⊤) s)) = _
    rw [Ideal.Quotient.mk_algebraMap]
    exact χ.commutes s
  have hst : ∀ ψ : (Γ(P.E, ⊤) ⧸ q) →ₐ[S] AlgebraicClosure L,
      ∃! g : Multiplicative H, ψ = φ₀.comp (τ g).toAlgHom := by
    intro ψ
    obtain ⟨m, hm, huniq⟩ := key _ _ (hcomm φ₀) (hcomm ψ)
    have hmH : m ∈ H := fun x ↦ by
      rw [← hkerD ψ, ← hkerD φ₀]
      change ψ (Ideal.Quotient.mk q x) = 0 ↔ φ₀ (Ideal.Quotient.mk q (σ m x)) = 0
      rw [show ψ (Ideal.Quotient.mk q x) = φ₀ (Ideal.Quotient.mk q (σ m x)) from hm x]
    refine ⟨Multiplicative.ofAdd ⟨m, hmH⟩, ?_, fun g hg ↦ ?_⟩
    · ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact hm x
    · have : (Multiplicative.toAdd g).1 = m := huniq _ fun x ↦ by
        exact AlgHom.congr_fun hg (Ideal.Quotient.mk q x)
      exact Multiplicative.toAdd.injective (Subtype.ext this)
  obtain ⟨hgal, hcard⟩ := isGalois_and_card_eq_of_simplyTransitive S K (Γ(P.E, ⊤) ⧸ q) L
    (AlgebraicClosure L) (Multiplicative H) τ φ₀ hst
  refine ⟨hgal, inferInstance, ?_⟩
  rw [← hcard]
  exact AddSubgroup.card_addSubgroup_dvd_card H

end WeilConjectures.Etale
end

end
