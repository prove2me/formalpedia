-- Prove2me | solution 1 for GlobalTheory.CMNorm.exists_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:57:10.49313+00:00
-- url     : https://prove2.me/submissions/24f227f9-6213-4620-96ac-29a353e0818e

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
namespace GlobalTheory.CMNorm
theorem _root_.solution (cR : R →ₐ[A] R) (hcc : ∀ r, cR (cR r) = r) (l : R →ₗ[A] A)
    (hinj : ∀ t, (∀ r, l (r * t) = 0) → t = 0)
    (honto : ∀ g : R →ₗ[A] A, ∃ t, ∀ r, g r = l (r * t))
    {κ T : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup T] [Module A T]
    (e : LinearMap.BilinForm A T) (he : Function.Surjective e) (f : (κ → R) ≃ₗ[A] T)
    (hadj : ∀ (r : R) x y, e (f (r • x)) (f y) = e (f x) (f (cR r • y))) :
    ∃ H : Matrix κ κ R, IsUnit H.det ∧
      ∀ (r : R) x y, e (f (r • x)) (f y) = l (r * ∑ i, ∑ j, x i * H i j * cR (y j)) := by
  have hex : ∀ i j : κ, ∃ t, ∀ r : R,
      e (f (r • Pi.single i (1 : R))) (f (Pi.single j 1)) = l (r * t) := fun i j =>
    honto
      { toFun := fun r => e (f (r • Pi.single i (1 : R))) (f (Pi.single j 1))
        map_add' := fun x y => by simp [add_smul]
        map_smul' := fun a x => by simp [smul_assoc] }
  choose H hH using hex
  have hvec : ∀ x : κ → R, x = ∑ i, x i • (Pi.single i (1 : R) : κ → R) := by
    intro x; ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hform : ∀ (r : R) x y, e (f (r • x)) (f y) = l (r * ∑ i, ∑ j, x i * H i j * cR (y j)) := by
    intro r x y
    conv_lhs => rw [hvec (r • x), hvec y]
    simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hcc (y j), ← hadj, smul_smul, hH, hcc]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨Matrix.of H, ?_, hform⟩
  have hX : ∀ k : κ, ∃ x : κ → R, ∀ y, e (f x) (f y) = l (cR (y k)) := by
    intro k
    obtain ⟨z, hz⟩ := he ((l.comp cR.toLinearMap).comp
      ((LinearMap.proj k : (κ → R) →ₗ[A] R).comp f.symm.toLinearMap))
    exact ⟨f.symm z, fun y => by simp [hz]⟩
  choose X hX using hX
  refine Matrix.isUnit_det_of_left_inverse (B := Matrix.of X) ?_
  ext k j
  rw [← sub_eq_zero]
  refine hinj _ fun s => ?_
  have h1 := hform 1 (X k) (Pi.single j (cR s))
  rw [one_smul, hX, one_mul] at h1
  rw [mul_sub, map_sub, sub_eq_zero]
  have h2 : ∑ i, ∑ j', X k i * H i j' * cR ((Pi.single j (cR s) : κ → R) j') =
      s * (Matrix.of X * Matrix.of H) k j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [hcc, mul_comm]
    · intro b _ hb; simp [hb]
    · simp
  rw [← h2, ← h1]
  congr 1
  by_cases hkj : k = j
  · subst hkj; simp [hcc]
  · simp [hkj]
end GlobalTheory.CMNorm
