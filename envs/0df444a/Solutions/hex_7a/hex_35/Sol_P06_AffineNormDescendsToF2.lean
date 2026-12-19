-- Prove2me | solution 1 for P06_AffineNormDescendsToF2
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T16:34:34.270482+00:00
-- url     : https://prove2.me/submissions/847d6f8c-79c8-4ade-a5b2-56e69ce8889f

import Definitions.hex_31.hex_f4.Def_P06_AffineNormDescentModel
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

noncomputable section

namespace P06AffineDescent

open P06AffineCoefficient

variable {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- Frobenius rotates the rows of the conjugate-basis matrix and therefore
fixes the entire affine product, not only its determinant. -/
theorem affineNorm_fixed_by_frobenius {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.map (FiniteField.frobeniusAlgHom (ZMod 2) E).toRingHom
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) =
    affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) := by
  let F : E →ₐ[ZMod 2] E := FiniteField.frobeniusAlgHom (ZMod 2) E
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
    Matrix.of fun i j => (b j) ^ (2 ^ i.val)
  have hdim : Module.finrank (ZMod 2) E = n + 1 := by
    simpa using Module.finrank_eq_card_basis b
  have horder : orderOf F = n + 1 := by
    simpa [F, hdim] using FiniteField.orderOf_frobeniusAlgHom (ZMod 2) E
  have hpow : F ^ (n + 1) = 1 := by
    simpa only [horder] using pow_orderOf_eq_one F
  have hcycle (x : E) : x ^ (2 ^ (n + 1)) = x := by
    have h := DFunLike.congr_fun hpow x
    simpa only [F, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card, AlgHom.one_apply] using h
  have happly (x : E) : F x = x ^ 2 := by
    simp only [F, FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hstep (x : E) (k : Nat) : (x ^ (2 ^ k)) ^ 2 = x ^ (2 ^ (k + 1)) := by
    rw [pow_succ (2 : Nat) k, pow_mul]
  have hmatrix : F.toRingHom.mapMatrix A = A.submatrix (finRotate (n + 1)) id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      id_eq, A, Matrix.of_apply]
    change F ((b j) ^ (2 ^ i.val)) =
      (b j) ^ (2 ^ ((finRotate (n + 1)) i).val)
    rw [happly]
    rcases i with ⟨i, hi⟩
    by_cases hl : i < n
    · have hr : finRotate (n + 1) ⟨i, hi⟩ = ⟨i + 1, by omega⟩ := by
        simpa using finRotate_of_lt hl
      rw [hr]
      exact hstep (b j) i
    · have heq : i = n := by omega
      subst i
      rw [finRotate_last']
      simpa only [Nat.pow_zero, pow_one] using (hstep (b j) n).trans (hcycle (b j))
  have hentry (i j : Fin (n + 1)) : F (A i j) = A (finRotate (n + 1) i) j := by
    have h := congrFun (congrFun hmatrix i) j
    exact h
  have hv (j : Fin (n + 1)) :
      MvPolynomial.map F.toRingHom (affineVariable (R := E) j) = affineVariable j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [affineVariable]
    · simp [affineVariable]
  change MvPolynomial.map F.toRingHom (affineProduct A) = affineProduct A
  unfold affineProduct
  simp only [map_prod, map_sum, map_mul, MvPolynomial.map_C, hv]
  calc
    (∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
        MvPolynomial.C (F.toRingHom (A i j)) * affineVariable j) =
      ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
        MvPolynomial.C (A (finRotate (n + 1) i) j) * affineVariable j := by
          apply Finset.prod_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          change MvPolynomial.C (F (A i j)) * affineVariable j =
            MvPolynomial.C (A (finRotate (n + 1) i) j) * affineVariable j
          rw [hentry]
    _ = ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
        MvPolynomial.C (A i j) * affineVariable j :=
      Equiv.prod_comp (finRotate (n + 1))
        (fun i : Fin (n + 1) =>
          (∑ j : Fin (n + 1), MvPolynomial.C (A i j) * affineVariable j : APoly (R := E) n))

/-- Every coefficient of the norm polynomial is the image of zero or one. -/
theorem affineNorm_coeff_zero_or_one {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) (m : Fin n →₀ Nat) :
    MvPolynomial.coeff m
        (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 0 ∨
    MvPolynomial.coeff m
        (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 := by
  let P := affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))
  let F : E →ₐ[ZMod 2] E := FiniteField.frobeniusAlgHom (ZMod 2) E
  have hfix : MvPolynomial.map F.toRingHom P = P := affineNorm_fixed_by_frobenius b
  have h := congrArg (MvPolynomial.coeff m) hfix
  rw [MvPolynomial.coeff_map] at h
  change (FiniteField.frobeniusAlgHom (ZMod 2) E) (MvPolynomial.coeff m P) =
    MvPolynomial.coeff m P at h
  have hfixed : (MvPolynomial.coeff m P) ^ 2 = MvPolynomial.coeff m P := by
    simpa only [FiniteField.coe_frobeniusAlgHom, ZMod.card] using h
  by_cases hz : MvPolynomial.coeff m P = 0
  · exact Or.inl hz
  · apply Or.inr
    apply mul_left_cancel₀ hz
    simpa [pow_two] using hfixed

/-- Consequently there exists a polynomial over F₂ whose scalar extension
is the entire norm polynomial. No compact construction bound is asserted. -/
theorem affineNorm_descends_to_F2 {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q =
        affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) := by
  classical
  let P := affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))
  have himage (m : Fin n →₀ Nat) :
      ∃ x : ZMod 2, algebraMap (ZMod 2) E x = MvPolynomial.coeff m P := by
    rcases affineNorm_coeff_zero_or_one b m with hz | ho
    · exact ⟨0, by simpa using hz.symm⟩
    · exact ⟨1, by simpa using ho.symm⟩
  let q : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (Classical.choose (himage m))
  refine ⟨q, ?_⟩
  calc
    MvPolynomial.map (algebraMap (ZMod 2) E) q =
        ∑ m ∈ P.support, MvPolynomial.monomial m (MvPolynomial.coeff m P) := by
      dsimp [q]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [MvPolynomial.map_monomial, Classical.choose_spec (himage m)]
    _ = P := P.as_sum.symm

#print axioms affineNorm_fixed_by_frobenius
#print axioms affineNorm_coeff_zero_or_one
#print axioms affineNorm_descends_to_F2

end P06AffineDescent

theorem solution
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    (∀ m : Fin n →₀ Nat, MvPolynomial.coeff m (P06AffineDescent.normPolynomial b) = 0 ∨
      MvPolynomial.coeff m (P06AffineDescent.normPolynomial b) = 1) ∧
    (∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q = P06AffineDescent.normPolynomial b) := by
  constructor
  · intro m
    simpa [P06AffineDescent.normPolynomial] using P06AffineDescent.affineNorm_coeff_zero_or_one b m
  · simpa [P06AffineDescent.normPolynomial] using P06AffineDescent.affineNorm_descends_to_F2 b

#print axioms solution
