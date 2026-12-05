-- Prove2me | solution 1 for WeilConjectures.Etale.tHensLocalization_primes_over_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:06.810374+00:00
-- url     : https://prove2.me/submissions/a4a087e5-1034-41ef-9bc5-bdf257c1ed35

import Mathlib
import Definitions.hex_02.hex_d0.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCaseHeavy
import Theorems.hex_3b.hex_b2.Thm_WeilConjectures_Etale_HenselPair_exists_root_of_finite_pair
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_49.hex_37.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange_spec
import Theorems.hex_09.hex_1b.Thm_WeilConjectures_Etale_exists_generator_of_prime_tHens_over
import Theorems.hex_03.hex_82.Thm_WeilConjectures_Etale_exists_prime_tHens_over_gt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHensLocalization_primes_over_uniformizer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

section Root

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem henselianRing_map_of_finite (I : Ideal A) [HenselianRing A I] : HenselianRing B (I.map (algebraMap A B)) where
  jac := map_le_jacobson_of_isIntegral HenselianRing.jac
  is_henselian f hf a₀ h₁ h₂ := exists_root_of_finite_pair I f hf a₀ h₁ h₂

end Root

end WeilConjectures.Etale.HenselPair
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section THensTools

variable (A : Type) [CommRing A] (I : Ideal A)

lemma tEval_tBase [HenselianRing A I] (a : A) : tEval A I (tBase A I a) = a := by
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  change liftOut (tIdeal A I) I (tIdeal_map_le A I) (algebraMap A[X] (THens A I) (C a)) = a
  rw [liftOut_algebraMap]
  exact eval_C

theorem isPrime_map_tBase [IsNoetherianRing A] [HenselianRing A I] (P : Ideal A) [P.IsPrime] :
    letI := (tBase A I).toAlgebra
    (P.map (algebraMap A (THens A I))).IsPrime := by
  letI := (tBase A I).toAlgebra
  haveI : Module.Finite A (A ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A P).toLinearMap Ideal.Quotient.mk_surjective
  haveI : HenselianRing (A ⧸ P) (I.map (algebraMap A (A ⧸ P))) :=
    WeilConjectures.Etale.HenselPair.henselianRing_map_of_finite I
  obtain ⟨e, -⟩ := tHens_baseChange_spec A I (A ⧸ P)
  haveI : IsDomain (THens (A ⧸ P) (I.map (algebraMap A (A ⧸ P)))) := isDomain_tHens _ _
  let e' := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (THens A I) P).toRingEquiv.trans e
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact Function.Injective.isDomain e'.toRingHom e'.injective

end THensTools

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Primes over the uniformizer in $A\{t\}$ localized at a height one prime -/
theorem _root_.solution (A : Type) [CommRing A] [IsNoetherianRing A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime] (π : A) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π})
    (C : Type) [CommRing C] [Algebra (THens A (maximalIdeal A)) C]
    [hloc : IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) C] :
    (Ideal.span {algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π)}).IsPrime ∧
    ¬ (Ideal.span {algebraMap (THens A (maximalIdeal A)) C
      (tBase A (maximalIdeal A) π)}).IsMaximal ∧
    ∀ 𝔓 : Ideal C, 𝔓.IsPrime →
      algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π) ∈ 𝔓 →
      𝔓 ≠ Ideal.span {algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π)} →
      𝔓.IsMaximal ∧ ∃ γ ∈ 𝔓, ∀ y ∈ 𝔓, ∃ u, u ∉ 𝔓 ∧ u * y ∈
        Ideal.span {algebraMap (THens A (maximalIdeal A)) C (tBase A (maximalIdeal A) π), γ} := by
  let B := THens A (maximalIdeal A)
  let tB : A →+* B := tBase A (maximalIdeal A)
  let ι : B →+* C := algebraMap B C
  let M : Submonoid B := p.primeCompl.map tB
  let ϖ : C := ι (tB π)
  let P : Ideal B := p.map tB
  haveI hP : P.IsPrime := isPrime_map_tBase A (maximalIdeal A) p

  have hF0 : ∀ a ∈ p, ι (tB a) ∈ Ideal.span {ϖ} := by
    intro a ha
    obtain ⟨s, hs, hsa⟩ := hπ a ha
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsa
    have hu : IsUnit (ι (tB s)) :=
      IsLocalization.map_units C (⟨tB s, s, hs, rfl⟩ : M)
    have e : ι (tB s) * ι (tB a) = ϖ * ι (tB r) := by
      rw [← map_mul, ← map_mul, hr, map_mul, map_mul]
    have e2 : ι (tB a) = ϖ * (ι (tB r) * ↑hu.unit⁻¹) := by
      have : ι (tB a) = ↑hu.unit⁻¹ * (ι (tB s) * ι (tB a)) := by
        rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [this, e]; ring
    rw [e2]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)

  have hF1 : P.map ι = Ideal.span {ϖ} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      exact fun a ha ↦ hF0 a ha
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem ι (Ideal.mem_map_of_mem tB hπp)

  have hF2 : ∀ Q : Ideal B, Q.comap tB ≤ p → Disjoint (M : Set B) (Q : Set B) := by
    intro Q hQ
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsQ
    exact hs (hQ hsQ)
  have hF2' : ∀ Q : Ideal B, Disjoint (M : Set B) (Q : Set B) → Q.comap tB ≤ p := by
    intro Q hQ a ha
    by_contra hap
    exact Set.disjoint_left.mp hQ ⟨a, hap, rfl⟩ ha

  have hF3 : P.comap tB = p := by
    refine le_antisymm (fun a ha ↦ ?_) (Ideal.le_comap_map)
    have h1 : tEval A (maximalIdeal A) (tB a) ∈ P.map (tEval A (maximalIdeal A)) :=
      Ideal.mem_map_of_mem _ ha
    have h2 : P.map (tEval A (maximalIdeal A)) ≤ p := by
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro b hb
      change tEval A (maximalIdeal A) (tBase A (maximalIdeal A) b) ∈ p
      rwa [tEval_tBase]
    have := h2 h1
    rwa [tEval_tBase] at this
  have hPdisj : Disjoint (M : Set B) (P : Set B) := hF2 P hF3.le
  have hprime : (Ideal.span {ϖ}).IsPrime := by
    rw [← hF1]
    exact IsLocalization.isPrime_of_isPrime_disjoint M C P hP hPdisj

  have htrace : ∀ 𝔓 : Ideal C, 𝔓.IsPrime → ϖ ∈ 𝔓 → (𝔓.comap ι).comap tB = p := by
    intro 𝔓 h𝔓 hϖ
    have hd := ((IsLocalization.isPrime_iff_isPrime_disjoint M C 𝔓).mp h𝔓).2
    refine le_antisymm (hF2' _ hd) (fun a ha ↦ ?_)
    exact ((Ideal.span_singleton_le_iff_mem _).mpr hϖ) (hF0 a ha)
  refine ⟨hprime, ?_, ?_⟩
  ·
    intro hmax
    obtain ⟨Q₀, hQ₀p, hQ₀c, hlt⟩ := exists_prime_tHens_over_gt A (maximalIdeal A)
      (Ideal.IsPrime.ne_top inferInstance) p (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
    have hQ₀d : Disjoint (M : Set B) (Q₀ : Set B) := hF2 Q₀ hQ₀c.le
    have h₀prime := IsLocalization.isPrime_of_isPrime_disjoint M C Q₀ hQ₀p hQ₀d
    have hle : Ideal.span {ϖ} ≤ Q₀.map ι := hF1 ▸ Ideal.map_mono hlt.le
    have heq : Ideal.span {ϖ} = Q₀.map ι := hmax.eq_of_le h₀prime.ne_top hle
    have h1 : (P.map ι).comap ι = P :=
      IsLocalization.under_map_of_isPrime_disjoint M C hP hPdisj
    have h2 : (Q₀.map ι).comap ι = Q₀ :=
      IsLocalization.under_map_of_isPrime_disjoint M C hQ₀p hQ₀d
    rw [hF1, heq, h2] at h1
    exact hlt.ne h1.symm
  · intro 𝔓 h𝔓 hϖ hne
    let Q : Ideal B := 𝔓.comap ι
    haveI hQprime : Q.IsPrime := Ideal.comap_isPrime _ _
    have hQmap : Q.map ι = 𝔓 := IsLocalization.map_under M C 𝔓
    have hQc : Q.comap tB = p := htrace 𝔓 h𝔓 hϖ
    have hQne : Q ≠ P := by
      intro h
      apply hne
      rw [← hQmap, h, hF1]
    obtain ⟨g, hgQ, hgen, hmaxQ⟩ := exists_generator_of_prime_tHens_over A (maximalIdeal A) p hP
      Q hQc hQne
    refine ⟨?_, ι g, hgQ, fun y hy ↦ ?_⟩
    · obtain ⟨𝔐, h𝔐, hle⟩ := Ideal.exists_le_maximal 𝔓 h𝔓.ne_top
      have h𝔐p : 𝔐.IsPrime := h𝔐.isPrime
      haveI : (𝔐.comap ι).IsPrime := Ideal.comap_isPrime _ _
      have hc := htrace 𝔐 h𝔐p (hle hϖ)
      have heq := hmaxQ (𝔐.comap ι) (Ideal.comap_mono hle) hc
      have h𝔐map : (𝔐.comap ι).map ι = 𝔐 := IsLocalization.map_under M C 𝔐
      have : 𝔐 = 𝔓 := by
        rw [← h𝔐map, heq]
        exact hQmap
      exact this ▸ h𝔐
    · obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.surj M y
      have hbQ : b ∈ Q := by
        change ι b ∈ 𝔓
        rw [← hbm]
        exact Ideal.mul_mem_right _ _ hy
      obtain ⟨u₀, hu₀, hu₀b⟩ := hgen b hbQ
      have hmem : ι (u₀ * b) ∈ Ideal.span {ϖ, ι g} := by
        have := Ideal.mem_map_of_mem ι hu₀b
        rw [Ideal.map_sup, hF1, Ideal.map_span, Set.image_singleton] at this
        rw [Ideal.span_insert]
        exact this
      refine ⟨ι u₀ * ι m, fun h ↦ ?_, ?_⟩
      · rcases h𝔓.mem_or_mem h with h | h
        · exact hu₀ h
        · exact h𝔓.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units C m))
      · have : ι u₀ * ι m * y = ι (u₀ * b) := by
          rw [map_mul, ← hbm]; ring
        rw [this]
        exact hmem

end WeilConjectures.Etale
end

end
