-- Prove2me | solution 1 for PDPCPolar.pdpc_heralded_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:09:59.626482+00:00
-- url     : https://prove2.me/submissions/2e5fd522-5623-44e9-8d45-1d43b694c394

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder Kronecker

open PDPCPolar
namespace PHDAux

variable {d : ℕ}

lemma zk_diag (x : ZMod d) : (zPow x ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) =
    Matrix.diagonal (fun ab : ZMod d × ZMod d => omegaPow (x * ab.1)) := by
  unfold zPow
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp

lemma mid_entry [NeZero d] (C : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) (a b a' b' : ZMod d) :
    (((uPrime (d := d))ᴴ * C * uPrime : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)) (a, b) (a', b') =
      C (a, a - b) (a', a' - b') := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a', a' - b')]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single (a, a - b)]
    · simp [uPrime, Matrix.conjTranspose_apply]
    · intro u hu
      have : ¬ (u.1 = a ∧ u.2 = a - b) := fun h => hu (Prod.ext h.1 h.2)
      simp [uPrime, Matrix.conjTranspose_apply, this]
  · intro v hv
    have : ¬ (v.1 = a' ∧ v.2 = a' - b') := fun h => hv (Prod.ext h.1 h.2)
    simp [uPrime, this]

lemma core_entry [NeZero d] (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (a c a' c' : ZMod d) :
    heraldedCore α p (a, c) (a', c') =
      if c = c' then (qWeight α p c : ℂ) * (theta α p c a * star (theta α p c a')) else 0 := by
  unfold heraldedCore
  rw [Matrix.sum_apply, Finset.sum_eq_single c]
  · by_cases h : c = c'
    · subst h; simp [pureDens, vecMulVec, Matrix.kroneckerMap_apply]
    · simp [pureDens, vecMulVec, Matrix.kroneckerMap_apply, h, Pi.single_apply, Ne.symm h]
  · intro y _ hy
    simp [pureDens, vecMulVec, Matrix.kroneckerMap_apply, Pi.single_apply, Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ c) h

lemma sigma_entry [NeZero d] (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (a b a' b' : ZMod d) :
    sigmaAB α p (a, b) (a', b') =
      if a - b = a' - b' then ((Real.sqrt (p a) : ℂ) * α a (a - b)) *
        star ((Real.sqrt (p a') : ℂ) * α a' (a' - b')) else 0 := by
  unfold sigmaAB traceOutE sigmaVec
  rw [Finset.sum_eq_single (a - b)]
  · have e1 : b = a - (a - b) := by ring
    by_cases h : a - b = a' - b'
    · have e2 : b' = a' - (a - b) := by rw [h]; ring
      have e3 : α a' (a - b) = α a' (a' - b') := by rw [h]
      simp only []
      rw [if_pos e1, if_pos e2, if_pos h, e3]
    · have e2 : ¬ b' = a' - (a - b) := by intro h3; apply h; rw [h3]; ring
      simp only []
      rw [if_neg e2, if_neg h]
      simp
  · intro e _ he
    have : ¬ b = a - e := by intro h; apply he; rw [h]; ring
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end PHDAux

open PHDAux in
/-- arXiv:2610.03674v1, Sec. 2.4, second property of PDPC channels, Eq. (8), p. 5.
For a PDPC channel (7) and `|χ⟩ = ∑_k √p_k |k⟩|k⟩`, with `U′_AB : |x⟩_A|y⟩_B ↦ |x⟩_A|x − y⟩_B`,
`q_y = ∑_k p_k |α_{k,y}|²` and, for `q_y ≠ 0`, the pure states
`|θ_y⟩ = q_y^{−1/2} ∑_k √p_k α_{k,y} |k⟩`, the states `σ_AB(x) = Z^x_A σ_AB Z^{−x}_A` satisfy
`σ_AB(x) = Z^x_A U′*_AB (∑_y q_y |θ_y⟩⟨θ_y|_A ⊗ |y⟩⟨y|_B) U′_AB Z^{−x}_A` for every `x ∈ F_d`
(terms with `q_y = 0` are `0`). -/
theorem solution (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ)
    (hα : IsPDPC α) (p : ZMod d → ℝ) (hp : IsProbVec p) :
    (∀ y : ZMod d, qWeight α p y ≠ 0 → IsUnitVec (theta α p y)) ∧
    ∀ x : ZMod d, zConjA x (sigmaAB α p) =
      (zPow x ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) * (uPrime (d := d))ᴴ * heraldedCore α p *
        uPrime * (zPow (-x) ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
  have hp0 := hp.1
  have hq0 : ∀ y, 0 ≤ qWeight α p y := fun y =>
    Finset.sum_nonneg (fun k _ => mul_nonneg (hp0 k) (sq_nonneg _))
  have hnormSq : ∀ y k, Complex.normSq (theta α p y k) = p k * ‖α k y‖ ^ 2 / qWeight α p y := by
    intro y k
    unfold theta
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Real.mul_self_sqrt (hq0 y), Real.mul_self_sqrt (hp0 k),
      Complex.normSq_eq_norm_sq]
    ring
  refine ⟨fun y hq => ?_, ?_⟩
  · unfold IsUnitVec dotProduct
    have hqpos : 0 < qWeight α p y := lt_of_le_of_ne (hq0 y) (Ne.symm hq)
    have key : ∀ k, star (theta α p y k) * theta α p y k =
        ((p k * ‖α k y‖ ^ 2 / qWeight α p y : ℝ) : ℂ) := by
      intro k
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hnormSq]
    simp only [Pi.star_apply] at key ⊢
    rw [Finset.sum_congr rfl (fun k _ => key k), ← Complex.ofReal_sum, ← Finset.sum_div]
    have : ∑ k, p k * ‖α k y‖ ^ 2 = qWeight α p y := rfl
    rw [this, div_self (ne_of_gt hqpos)]
    simp
  · intro x
    rw [zk_diag, zk_diag]
    have hassoc : Matrix.diagonal (fun ab : ZMod d × ZMod d => omegaPow (x * ab.1)) *
        (uPrime (d := d))ᴴ * heraldedCore α p * uPrime *
        Matrix.diagonal (fun ab : ZMod d × ZMod d => omegaPow (-x * ab.1)) =
        Matrix.diagonal (fun ab : ZMod d × ZMod d => omegaPow (x * ab.1)) *
        ((uPrime (d := d))ᴴ * heraldedCore α p * uPrime) *
        Matrix.diagonal (fun ab : ZMod d × ZMod d => omegaPow (-x * ab.1)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mid_entry, core_entry]
    simp only [zConjA]
    rw [sigma_entry]
    have hω : omegaPow (-x * a') = omegaPow (-(x * a')) := by rw [neg_mul]
    rw [hω]
    by_cases h : a - b = a' - b'
    · rw [if_pos h, if_pos h]
      have e3 : α a' (a' - b') = α a' (a - b) := by rw [h]
      rw [e3]
      congr 1; congr 1
      -- √p_a α star(√p_a' α') = q θ star θ'
      by_cases hq : qWeight α p (a - b) = 0
      · -- both sides vanish
        have hterm : p a * ‖α a (a - b)‖ ^ 2 = 0 := by
          have hsum : ∑ k, p k * ‖α k (a - b)‖ ^ 2 = 0 := hq
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hp0 k) (sq_nonneg _))).mp
            hsum a (Finset.mem_univ a)
        have hz : (Real.sqrt (p a) : ℂ) * α a (a - b) = 0 := by
          rcases mul_eq_zero.mp hterm with h1 | h1
          · rw [Real.sqrt_eq_zero'.mpr (le_of_eq h1)]; simp
          · have : α a (a - b) = 0 := by
              have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
              exact norm_eq_zero.mp this
            rw [this, mul_zero]
        rw [hz, hq]; simp
      · have hqpos : 0 < qWeight α p (a - b) := lt_of_le_of_ne (hq0 _) (Ne.symm hq)
        unfold theta
        have hs : Real.sqrt (qWeight α p (a - b)) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
        have hss : (Real.sqrt (qWeight α p (a - b)) : ℂ) * (Real.sqrt (qWeight α p (a - b)) : ℂ) =
            (qWeight α p (a - b) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq0 _)]
        have hsc : (Real.sqrt (qWeight α p (a - b)) : ℂ) ≠ 0 := by exact_mod_cast hs
        simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
        field_simp
        rw [← hss]
        ring
    · rw [if_neg h, if_neg h]
