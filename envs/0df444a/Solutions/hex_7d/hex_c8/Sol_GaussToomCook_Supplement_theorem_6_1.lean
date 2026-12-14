-- Prove2me | solution 1 for GaussToomCook.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:51:10.870832+00:00
-- url     : https://prove2.me/submissions/a6a59f79-ee96-410b-8bcc-fe7167c0fcca

import Mathlib
import Definitions.hex_37.hex_39.Def_GaussToomCook_IsEvalPoints
import Definitions.hex_8c.hex_c4.Def_GaussToomCook_vandMatrix
import Definitions.hex_73.hex_5e.Def_GaussToomCook_Supplement_tcPoly

open GaussToomCook.Supplement
open MvPolynomial

namespace P2M_7dc85b13

theorem eval_mono {R : Type*} [CommSemiring R] (x y : R) (p q : ℕ) (a : R) :
    eval ![x, y] (monomial (Finsupp.single 0 p + Finsupp.single 1 q) a)
      = a * (x ^ p * y ^ q) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

theorem tcPoly_mul {R : Type*} [CommSemiring R] (k : ℕ) (A B : Fin k → R) :
    tcPoly k A * tcPoly k B = ∑ i : Fin k, ∑ l : Fin k,
      monomial (Finsupp.single 0 ((i : ℕ) + l) + Finsupp.single 1 (2 * k - 2 - ((i : ℕ) + l)))
        (A i * B l) := by
  unfold tcPoly
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [monomial_mul]
  congr 1
  have hi := i.2
  have hl := l.2
  rw [show 2 * k - 2 - ((i : ℕ) + l) = (k - 1 - i) + (k - 1 - l) by omega, Finsupp.single_add,
    Finsupp.single_add]
  abel_nf

theorem eval_tcPoly {R : Type*} [CommSemiring R] (k : ℕ) (A : Fin k → R) (x y : R) :
    eval ![x, y] (tcPoly k A) = ∑ j : Fin k, A j * (x ^ (j : ℕ) * y ^ (k - 1 - j)) := by
  unfold tcPoly
  rw [map_sum]
  simp only [eval_mono]

theorem finsupp_e_eq {a b c d : ℕ} :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = Finsupp.single 0 c + Finsupp.single 1 d
      ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem prodCoeff_eq {R : Type*} [CommSemiring R] (k : ℕ) (A B : Fin k → R)
    (j : Fin (2 * k - 1)) :
    prodCoeff k A B j = ∑ i : Fin k, ∑ l : Fin k, if (i : ℕ) + l = j then A i * B l else 0 := by
  unfold prodCoeff
  rw [tcPoly_mul]
  simp only [coeff_sum, coeff_monomial]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
  have hj := j.2
  have hi := i.2
  have hl := l.2
  by_cases h : (i : ℕ) + l = j
  · rw [if_pos h, if_pos]
    rw [finsupp_e_eq]
    exact ⟨h, by omega⟩
  · rw [if_neg h, if_neg]
    rw [finsupp_e_eq]
    exact fun h' => h h'.1

theorem eval_tcProd {R : Type*} [CommRing R] (k : ℕ) (A B : Fin k → R) (x y : R) :
    eval ![x, y] (tcPoly k A * tcPoly k B)
      = ∑ j : Fin (2 * k - 1), prodCoeff k A B j * (x ^ (j : ℕ) * y ^ (2 * k - 2 - j)) := by
  rw [tcPoly_mul, map_sum]
  simp only [map_sum, eval_mono]
  symm
  calc ∑ j : Fin (2 * k - 1), prodCoeff k A B j * (x ^ (j : ℕ) * y ^ (2 * k - 2 - j))
      = ∑ j : Fin (2 * k - 1), ∑ i : Fin k, ∑ l : Fin k,
          (if (i : ℕ) + l = j then A i * B l * (x ^ (j : ℕ) * y ^ (2 * k - 2 - j)) else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [prodCoeff_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        split_ifs <;> simp
    _ = ∑ i : Fin k, ∑ l : Fin k, ∑ j : Fin (2 * k - 1),
          (if (i : ℕ) + l = j then A i * B l * (x ^ (j : ℕ) * y ^ (2 * k - 2 - j)) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ i : Fin k, ∑ l : Fin k,
          A i * B l * (x ^ ((i : ℕ) + l) * y ^ (2 * k - 2 - ((i : ℕ) + l))) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
        have hi := i.2
        have hl := l.2
        have hil : (i : ℕ) + l < 2 * k - 1 := by omega
        rw [Finset.sum_eq_single ⟨(i : ℕ) + l, hil⟩]
        · simp
        · intro j _ hj
          rw [if_neg]
          intro h
          apply hj
          ext
          simp [h]
        · intro h
          exact absurd (Finset.mem_univ _) h

end P2M_7dc85b13

open P2M_7dc85b13 in
theorem solution (k : ℕ) (hk : 0 < k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : GaussToomCook.IsEvalPoints k S) (M : ℤ) (hM : 0 < M) (a b : GaussianInt)
    (A B : Fin k → GaussianInt) (ha : a = ∑ j : Fin k, A j * (M : GaussianInt) ^ (j : ℕ))
    (hb : b = ∑ j : Fin k, B j * (M : GaussianInt) ^ (j : ℕ)) :
    (∀ c : Fin (2 * k - 1) → ℂ,
        (∀ r, ∑ j, GaussianInt.toComplex (GaussToomCook.vandMatrix k S r j) * c j =
            GaussianInt.toComplex
              (eval ![(S r).1, (S r).2] (tcPoly k A) * eval ![(S r).1, (S r).2] (tcPoly k B))) ↔
          ∀ j, c j = GaussianInt.toComplex (prodCoeff k A B j)) ∧
      ∑ j : Fin (2 * k - 1), prodCoeff k A B j * (M : GaussianInt) ^ (j : ℕ) = a * b := by
  have hrow : ∀ r, eval ![(S r).1, (S r).2] (tcPoly k A) * eval ![(S r).1, (S r).2] (tcPoly k B)
      = ∑ j, GaussToomCook.vandMatrix k S r j * prodCoeff k A B j := by
    intro r
    rw [← map_mul (MvPolynomial.eval ![(S r).1, (S r).2]), eval_tcProd]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj := j.2
    simp only [GaussToomCook.vandMatrix, Matrix.projVandermonde_apply, Fin.val_rev]
    rw [show 2 * k - 1 - ((j : ℕ) + 1) = 2 * k - 2 - j by omega]
    ring
  constructor
  · obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) ℂ,
        V = (GaussToomCook.vandMatrix k S).map GaussianInt.toComplex := ⟨_, rfl⟩
    have hVe : ∀ r j, V r j = GaussianInt.toComplex (GaussToomCook.vandMatrix k S r j) := by
      intro r j
      rw [hV, Matrix.map_apply]
    have hdet : V.det ≠ 0 := by
      rw [hV, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        map_ne_zero_iff _ GaussianInt.toComplex_injective, GaussToomCook.vandMatrix,
        Matrix.det_projVandermonde, Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      rw [Finset.mem_Ioi] at hj
      exact hS.2 j i (ne_of_gt hj)
    intro c
    have hrowC : ∀ r, GaussianInt.toComplex (eval ![(S r).1, (S r).2] (tcPoly k A)
        * eval ![(S r).1, (S r).2] (tcPoly k B))
          = ∑ j, V r j * GaussianInt.toComplex (prodCoeff k A B j) := by
      intro r
      rw [hrow, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, hVe]
    constructor
    · intro h
      have h0 : Matrix.mulVec V (c - fun j => GaussianInt.toComplex (prodCoeff k A B j)) = 0 := by
        funext r
        rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        simp only [Matrix.mulVec, dotProduct]
        rw [← hrowC r, ← h r]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hVe]
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
      intro j
      have h2 := congr_fun h1 j
      rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h2
      exact h2
    · intro h r
      rw [hrowC r]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [h j, hVe]
  · have h := eval_tcProd k A B (M : GaussianInt) 1
    rw [map_mul, eval_tcPoly, eval_tcPoly] at h
    simp only [one_pow, mul_one] at h
    rw [ha, hb, ← h]
