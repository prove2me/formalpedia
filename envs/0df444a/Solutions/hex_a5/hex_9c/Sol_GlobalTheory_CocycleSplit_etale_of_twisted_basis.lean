-- Prove2me | solution 1 for GlobalTheory.CocycleSplit.etale_of_twisted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:28.091875+00:00
-- url     : https://prove2.me/submissions/1eb1c6d9-ee45-40d2-b196-3ef8353e4fd6

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_72.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfTwistedBasis
import Theorems.hex_36.hex_bd.Thm_GlobalTheory_CocycleSplit_eq_of_pow_eq
import Theorems.hex_f1.hex_a5.Thm_GlobalTheory_CocycleSplit_exists_lift_splitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory.CocycleSplit
section SquareZero
variable {B : Type} [CommRing B] {I : Ideal B}
private lemma mul_eq_zero_of_mem_of_sq_eq_bot (hI : I ^ 2 = ⊥) {s t : B} (hs : s ∈ I) (ht : t ∈ I) :
    s * t = 0 := by
  have h : s * t ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hs ht
  rw [hI] at h
  exact (Submodule.mem_bot B).1 h
private lemma isUnit_of_isUnit_quotient_of_sq_eq_bot (hI : I ^ 2 = ⊥) {a : B} (h : IsUnit (Ideal.Quotient.mk I a)) :
    IsUnit a := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hm : a * w - 1 ∈ I := Ideal.Quotient.eq.1 (by rw [map_mul, map_one]; exact hv)
  have hsq : (a * w - 1) * (a * w - 1) = 0 := mul_eq_zero_of_mem_of_sq_eq_bot hI hm hm
  have h : a * (w * (2 - a * w)) = 1 := by linear_combination (-1 : B) * hsq
  exact ⟨⟨a, w * (2 - a * w), h, by rw [mul_comm]; exact h⟩, rfl⟩
end SquareZero
end GlobalTheory.CocycleSplit
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleSplit
namespace GlobalTheory.CocycleSplit
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [CommGroup C] [Finite C]
    (c : C → C → Rˣ) (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z))
    (hN : IsUnit ((Nat.card C : ℕ) : R)) {A : Type} [CommRing A] [Algebra R A]
    (e : Module.Basis C R A) (he : ∀ x y, e x * e y = (c x y : R) • e (x * y))
    (h1 : e 1 = algebraMap R A (c 1 1)) (hu : ∀ x, IsUnit (e x)) : Algebra.Etale R A := by
  classical
  have hfree : Module.Free R A := Module.Free.of_basis e
  have hfin : Module.Finite R A := Module.Finite.of_basis e
  have hfp : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  have hafp : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finitePresentation R A
  have hcR : ∀ x y z, (c x y : R) * c (x * y) z = c y z * c x (y * z) := by
    intro x y z
    have := congrArg (fun t : Rˣ => (t : R)) (hc x y z)
    simpa using this
  have hmap : ∀ {T : Type} [CommRing T] [Algebra R T] (g : A →ₐ[R] T) (x y : C),
      algebraMap R T (c x y) * g (e (x * y)) = g (e x) * g (e y) := by
    intro T _ _ g x y
    rw [← map_mul, he, map_smul, Algebra.smul_def]
  have hone : (1 : A) = (↑(c 1 1)⁻¹ : R) • e 1 := by
    rw [h1, Algebra.smul_def, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  refine { formallyEtale := ?_, finitePresentation := hafp }
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI
  have hN' : IsUnit ((Nat.card C : ℕ) : B) := by
    have := hN.map (algebraMap R B)
    simpa using this
  constructor
  · intro g₁ g₂ hg
    apply AlgHom.toLinearMap_injective
    apply e.ext
    intro x
    show g₁ (e x) = g₂ (e x)
    have hq : ∀ x, Ideal.Quotient.mk I (g₂ (e x)) = Ideal.Quotient.mk I (g₁ (e x)) := by
      intro x
      have := congrArg (fun g : A →ₐ[R] B ⧸ I => g (e x)) hg
      simpa using this.symm
    set v : C → B := fun x => ↑((hu x).map g₁).unit⁻¹ with hveq
    have hinv : ∀ x, g₁ (e x) * v x = 1 := fun x => ((hu x).map g₁).mul_val_inv
    set w : C → B := fun x => g₂ (e x) * v x with hweq
    have hw1 : ∀ x, w x - 1 ∈ I := by
      intro x
      have h : w x - 1 = (g₂ (e x) - g₁ (e x)) * v x := by
        simp only [hweq]
        linear_combination hinv x
      rw [h]
      exact I.mul_mem_right _ (Ideal.Quotient.eq.1 (hq x))
    have hwmul : ∀ x y, w (x * y) = w x * w y := by
      intro x y
      have k : algebraMap R B (c x y) * v x * v y = v (x * y) := by
        calc algebraMap R B (c x y) * v x * v y
            = algebraMap R B (c x y) * v x * v y * (g₁ (e (x * y)) * v (x * y)) := by
              rw [hinv, mul_one]
          _ = (algebraMap R B (c x y) * g₁ (e (x * y))) * v x * v y * v (x * y) := by ring
          _ = (g₁ (e x) * v x) * (g₁ (e y) * v y) * v (x * y) := by rw [hmap]; ring
          _ = v (x * y) := by rw [hinv, hinv]; ring
      simp only [hweq]
      rw [← k]
      linear_combination v x * v y * hmap g₂ x y
    have hw1' : w 1 = 1 := by
      have hm := hwmul 1 1
      rw [one_mul] at hm
      have hsq := mul_eq_zero_of_mem_of_sq_eq_bot hI (hw1 1) (hw1 1)
      linear_combination (-1 : B) * hm - hsq
    have hpow : ∀ k : ℕ, w x ^ k = w (x ^ k) := by
      intro k
      induction k with
      | zero => simp [hw1']
      | succ k ih => rw [pow_succ, ih, ← hwmul, pow_succ]
    have hx1 : w x = 1 := by
      refine eq_of_pow_eq hI hN' (hw1 x) (by simp) ?_
      rw [hpow, pow_card_eq_one', hw1', one_pow]
    have hx1' : g₂ (e x) * v x = 1 := hx1
    linear_combination g₂ (e x) * hinv x - g₁ (e x) * hx1'
  · intro f
    set c' : C → C → Bˣ := fun x y => Units.map (algebraMap R B).toMonoidHom (c x y) with hcpeq
    have hc' : ∀ x y z, c' x y * c' (x * y) z = c' y z * c' x (y * z) := by
      intro x y z
      have := congrArg (Units.map (algebraMap R B).toMonoidHom) (hc x y z)
      simpa [hcpeq] using this
    have hbc : ∀ x y, Ideal.Quotient.mk I (c' x y : B) * f (e (x * y)) = f (e x) * f (e y) := by
      intro x y
      have := hmap f x y
      simpa [hcpeq] using this
    obtain ⟨a, ha, hac⟩ := exists_lift_splitting hI hN' c' hc' (fun x => f (e x))
      (fun x => (hu x).map f) hbc
    have ha1u : IsUnit (a 1) := isUnit_of_isUnit_quotient_of_sq_eq_bot hI (by rw [ha]; exact (hu 1).map f)
    have ha1 : a 1 = algebraMap R B (c 1 1) := by
      have h := hac 1 1
      rw [one_mul] at h
      have h' : (c' 1 1 : B) * a 1 = a 1 * a 1 := h
      exact ((ha1u.mul_left_inj).1 h').symm
    set L : A →ₗ[R] B := e.constr R a with hLeq
    have hLe : ∀ x, L (e x) = a x := fun x => e.constr_basis R a x
    have hL1 : L 1 = 1 := by
      rw [hone, L.map_smul, hLe, ha1, Algebra.smul_def, ← map_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one]
    have hbil : (LinearMap.mul R B).compl₁₂ L L = (LinearMap.mul R A).compr₂ L := by
      apply e.ext
      intro x
      apply e.ext
      intro y
      have h := hac x y
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.compr₂_apply, hLe, he]
      rw [L.map_smul, hLe, Algebra.smul_def, ← h]
      rfl
    have hLmul : ∀ p q, L (p * q) = L p * L q := by
      intro p q
      have := LinearMap.congr_fun (LinearMap.congr_fun hbil p) q
      simpa using this.symm
    refine ⟨AlgHom.ofLinearMap L hL1 hLmul, ?_⟩
    apply AlgHom.toLinearMap_injective
    apply e.ext
    intro x
    show Ideal.Quotient.mk I (L (e x)) = f (e x)
    rw [hLe, ha]
end GlobalTheory.CocycleSplit
