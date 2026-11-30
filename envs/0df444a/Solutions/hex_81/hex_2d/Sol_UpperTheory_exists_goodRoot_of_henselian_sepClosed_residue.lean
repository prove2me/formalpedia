-- Prove2me | solution 1 for UpperTheory.exists_goodRoot_of_henselian_sepClosed_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:52.794134+00:00
-- url     : https://prove2.me/submissions/13883e7f-62a2-4184-bb03-f92cafe78662

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsGoodRootOfHenselianSepClosedResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open IsLocalRing UpperTheory.Et
open Polynomial in
private lemma split_of_units {A : Type} [CommRing A] [Nontrivial A] (q : ℕ) (ζ : A) (hq : q ≠ 0) (h1 : ζ ^ q = 1)
    (hu : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q, i ≠ j → IsUnit (ζ ^ i - ζ ^ j)) :
    (X ^ q - 1 : A[X]) = ∏ a ∈ Finset.range q, (X - C (ζ ^ a)) := by
  have hmon : ∀ a ∈ Finset.range q, (X - C (ζ ^ a) : A[X]).Monic := fun a _ => monic_X_sub_C _
  have hdvd : (∏ a ∈ Finset.range q, (X - C (ζ ^ a))) ∣ (X ^ q - 1 : A[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      exact isCoprime_X_sub_C_of_isUnit_sub (hu i hi j hj hij)
    · intro a _
      rw [dvd_iff_isRoot]
      show eval (ζ ^ a) (X ^ q - 1 : A[X]) = 0
      rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, h1, one_pow, sub_self]
  have hm1 : (X ^ q - 1 : A[X]).Monic := by
    have h := monic_X_pow_sub_C (1 : A) hq
    rwa [map_one] at h
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ hmon) hm1 hdvd ?_
  rw [natDegree_prod_of_monic _ _ hmon]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [← map_one C, natDegree_X_pow_sub_C]
end
end

set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] (q : ℕ), IsUnit (q : A) → ∃ ζ : A, GoodRoot q ζ := by
  intro A _ _ _ q hqu
  have hqk : ((q : ResidueField A)) ≠ 0 := by
    rw [← map_natCast (residue A)]
    exact (residue_ne_zero_iff_isUnit _).2 hqu
  haveI : NeZero (q : ResidueField A) := ⟨hqk⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hqk (by simp)
  haveI : NeZero q := ⟨hq0⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ResidueField A) q
  obtain ⟨a0, rfl⟩ := residue_surjective z
  have ha0 : IsUnit a0 := (residue_ne_zero_iff_isUnit _).1 (hz.ne_zero hq0)
  have hmon : (Polynomial.X ^ q - 1 : Polynomial A).Monic := by
    have h := Polynomial.monic_X_pow_sub_C (1 : A) hq0
    rwa [map_one] at h
  obtain ⟨ζ, hroot, hζ⟩ := HenselianLocalRing.is_henselian (Polynomial.X ^ q - 1 : Polynomial A) hmon a0
    (by
      rw [← residue_eq_zero_iff]
      simp [hz.pow_eq_one])
    (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact hqu.mul (ha0.pow _))
  have hζq : ζ ^ q = 1 := by
    have h := hroot.eq_zero
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
    exact sub_eq_zero.1 h
  have hres : residue A ζ = residue A a0 := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hζ
  have hunits : ∀ i < q, ∀ j < q, i ≠ j → IsUnit (ζ ^ i - ζ ^ j) := by
    intro i hi j hj hij
    rw [← residue_ne_zero_iff_isUnit, map_sub, map_pow, map_pow, hres]
    intro h
    exact hij (hz.pow_inj hi hj (sub_eq_zero.1 h))
  refine ⟨ζ, hζq, ?_, ?_⟩
  · intro a b hab
    exact hunits a.val (ZMod.val_lt a) b.val (ZMod.val_lt b) (fun h => hab (ZMod.val_injective q h))
  · intro S' _ φ x
    have key := split_of_units q ζ hq0 hζq
      (fun i hi j hj hij => hunits i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij)
    have h := congrArg (Polynomial.eval₂ φ x) key
    simpa [Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C] using h
end UpperTheory
