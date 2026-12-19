-- Prove2me | solution 1 for AirrW2HexagonInvolutions.su3_spectral_deltoid_matrix
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:55:31.963362+00:00
-- url     : https://prove2.me/submissions/4ee93719-be40-4452-982e-36da55f8f09b

import Mathlib
import Definitions.hex_42.hex_0c.Def_AirrW2HexagonInvolutions
set_option autoImplicit false
open Matrix
open AirrW2HexagonInvolutions
open scoped ComplexOrder

namespace SU3Aux

theorem tr_sq (H : Matrix (Fin 3) (Fin 3) ℂ) (h1 : Hᴴ * H = 1) (h2 : H.det = 1) :
    (H * H).trace = H.trace ^ 2 - 2 * star H.trace := by
  have hm : H * adjugate H = 1 := by rw [mul_adjugate, h2]; simp
  have hadj : adjugate H = Hᴴ := by
    calc adjugate H = (Hᴴ * H) * adjugate H := by rw [h1, one_mul]
      _ = Hᴴ * (H * adjugate H) := by rw [Matrix.mul_assoc]
      _ = Hᴴ := by rw [hm, mul_one]
  have ht : (adjugate H).trace = star H.trace := by rw [hadj, trace_conjTranspose]
  rw [← ht, adjugate_fin_three]
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp
  ring

theorem root_norm (H : Matrix (Fin 3) (Fin 3) ℂ) (h1 : Hᴴ * H = 1) (r : ℂ)
    (hr : r ∈ H.charpoly.roots) : ‖r‖ = 1 := by
  have hroot : H.charpoly.IsRoot r := (Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero).1 hr
  have hdet : (Matrix.scalar (Fin 3) r - H).det = 0 := by
    have := Matrix.eval_charpoly H r
    rw [Polynomial.IsRoot.def] at hroot
    rw [hroot] at this
    exact this.symm
  obtain ⟨v, hv, hmv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  have hHv : H *ᵥ v = r • v := by
    have : (Matrix.scalar (Fin 3) r - H) *ᵥ v = 0 := hmv
    rw [Matrix.sub_mulVec] at this
    have h3 : (Matrix.scalar (Fin 3) r) *ᵥ v = r • v := by simp
    rw [h3] at this
    exact (sub_eq_zero.1 this).symm
  have hs : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have e1 : star (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  rw [hHv] at e1
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e1
  have e2 : (star r * r - 1) * (star v ⬝ᵥ v) = 0 := by linear_combination e1
  have e3 : star r * r = 1 := by
    rcases mul_eq_zero.1 e2 with h | h
    · linear_combination h
    · exact absurd h hs
  have h5 : ((‖r‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← e3, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h6 : ‖r‖ ^ 2 = 1 := by exact_mod_cast h5
  nlinarith [norm_nonneg r]


theorem trace_param (H : Matrix (Fin 3) (Fin 3) ℂ) (h1 : Hᴴ * H = 1) (h2 : H.det = 1) :
    ∃ a b : ℝ, H.trace = Complex.exp (a * Complex.I) + Complex.exp (b * Complex.I)
      + Complex.exp (-(a + b : ℝ) * Complex.I) := by
  have hcard : Multiset.card H.charpoly.roots = 3 := by
    have := Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits H.charpoly)
    rw [this, Matrix.charpoly_natDegree_eq_dim]; simp
  obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.1 hcard
  have hx := root_norm H h1 x (by rw [hxyz]; simp)
  have hy := root_norm H h1 y (by rw [hxyz]; simp)
  have hz := root_norm H h1 z (by rw [hxyz]; simp)
  have htr : H.trace = x + y + z := by
    rw [Matrix.trace_eq_sum_roots_charpoly, hxyz]; simp [add_assoc]
  have hdet : x * y * z = 1 := by
    rw [← h2, Matrix.det_eq_prod_roots_charpoly, hxyz]; simp [mul_assoc]
  have ex : ∀ w : ℂ, ‖w‖ = 1 → w = Complex.exp (Complex.arg w * Complex.I) := by
    intro w hw
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at this
    exact this.symm
  refine ⟨Complex.arg x, Complex.arg y, ?_⟩
  have hx' := ex x hx
  have hy' := ex y hy
  have hz' : z = Complex.exp (-(Complex.arg x + Complex.arg y : ℝ) * Complex.I) := by
    have hzz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [hzz]
    conv_lhs => rw [hx', hy']
    rw [← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    push_cast; ring
  rw [htr, hz']
  rw [← hx', ← hy']


theorem hpos (C D : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 1) (hD : D^2 ≤ 1) :
  0 ≤ 9*C*D+15*C^2-4*C^4+2*D^2-4*C^2*D^2 := by
  have hD1 : -1 ≤ D := by nlinarith
  have h3 : 0 ≤ 2+11*C^2-4*C^4-9*C := by
    have : 0 ≤ (1-C)*(2*C-1)^2*(C+2) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    nlinarith
  by_cases hk : 1 ≤ 2*C^2
  · have h1 : 0 ≤ (2*C^2-1)*(1-D^2) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1+D)*(C) := mul_nonneg (by linarith) hC0
    nlinarith
  · push Not at hk
    by_cases hs : 9*C ≤ 4*(1-2*C^2)
    · have hm : 0 < 1-2*C^2 := by linarith
      have hC2 : C^2 ≤ 12/100 := by nlinarith
      have hq : 0 ≤ 39-272*C^2+64*C^4 := by nlinarith [sq_nonneg (C^2)]
      have key : 0 ≤ 8*(1-2*C^2)*(9*C*D+15*C^2-4*C^4+2*D^2-4*C^2*D^2) := by
        have e : 8*(1-2*C^2)*(9*C*D+15*C^2-4*C^4+2*D^2-4*C^2*D^2) = (4*(1-2*C^2)*D+9*C)^2 + C^2*(39-272*C^2+64*C^4) := by ring
        rw [e]
        have := mul_nonneg (sq_nonneg C) hq
        have := sq_nonneg (4*(1-2*C^2)*D+9*C)
        linarith
      have := (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < 8*(1-2*C^2))).1 key
      exact this
    · push Not at hs
      have e : 9*C*D+15*C^2-4*C^4+2*D^2-4*C^2*D^2 = (2+11*C^2-4*C^4-9*C) + (D+1)*(9*C-4*(1-2*C^2)) + 2*(1-2*C^2)*(D+1)^2 := by ring
      rw [e]
      have a1 : 0 ≤ (D+1)*(9*C-4*(1-2*C^2)) := mul_nonneg (by linarith) (by linarith)
      have a2 : 0 ≤ 2*(1-2*C^2)*(D+1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith

theorem hgen (C D : ℝ) (hC : C^2 ≤ 1) (hD : D^2 ≤ 1) :
    0 ≤ 9*C*D+15*C^2-4*C^4+2*D^2-4*C^2*D^2 := by
  rcases le_total 0 C with h | h
  · exact hpos C D h (by nlinarith) hD
  · have := hpos (-C) (-D) (by linarith) (by nlinarith) (by nlinarith)
    nlinarith

theorem trig_main (a b : ℝ) :
    0 ≤ 4 + 9 * ((Complex.exp (a * Complex.I) + Complex.exp (b * Complex.I)
      + Complex.exp (-(a + b : ℝ) * Complex.I)).re / 3)
      - ((Complex.exp (a * Complex.I) + Complex.exp (b * Complex.I)
      + Complex.exp (-(a + b : ℝ) * Complex.I)) ^ 2 - 2 * star (Complex.exp (a * Complex.I) + Complex.exp (b * Complex.I)
      + Complex.exp (-(a + b : ℝ) * Complex.I))).re / 3 := by
  obtain ⟨s, d, rfl, rfl⟩ : ∃ s d : ℝ, a = s + d ∧ b = s - d := ⟨(a+b)/2, (a-b)/2, by ring, by ring⟩
  set z := Complex.exp ((s + d : ℝ) * Complex.I) + Complex.exp ((s - d : ℝ) * Complex.I)
      + Complex.exp (-((s + d : ℝ) + (s - d : ℝ) : ℝ) * Complex.I) with hz
  have h3 : Complex.exp (-(((s + d : ℝ) + (s - d : ℝ) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((-(2 * s) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hre : z.re = 2 * Real.cos s * Real.cos d + 2 * Real.cos s ^ 2 - 1 := by
    rw [hz, h3]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re]
    rw [Real.cos_neg, Real.cos_two_mul, Real.cos_add, Real.cos_sub]
    ring
  have him : z.im = 2 * Real.sin s * (Real.cos d - Real.cos s) := by
    rw [hz, h3]
    simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im]
    rw [Real.sin_neg, Real.sin_two_mul, Real.sin_add, Real.sin_sub]
    ring
  have hT : (z ^ 2 - 2 * star z).re = z.re ^ 2 - z.im ^ 2 - 2 * z.re := by
    simp [pow_two]
  rw [hT, hre, him]
  have hS : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  have hC : Real.cos s ^ 2 ≤ 1 := Real.cos_sq_le_one s
  have hD : Real.cos d ^ 2 ≤ 1 := Real.cos_sq_le_one d
  have key := hgen (Real.cos s) (Real.cos d) hC hD
  nlinarith [key, hS]

theorem main (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : IsSU3 H) :
    0 ≤ 4 + 9 * normReTr H - normReTr (H * H) := by
  obtain ⟨h1, h2⟩ := hH
  obtain ⟨a, b, hab⟩ := trace_param H h1 h2
  have := trig_main a b
  have e : normReTr H = H.trace.re / 3 := by simp [normReTr]
  have e2 : normReTr (H * H) = (H.trace ^ 2 - 2 * star H.trace).re / 3 := by
    simp only [normReTr, tr_sq H h1 h2]; simp
  rw [e, e2, hab]
  exact this

end SU3Aux

theorem solution (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : AirrW2HexagonInvolutions.IsSU3 H) :
    0 ≤ 4 + 9 * AirrW2HexagonInvolutions.normReTr H - AirrW2HexagonInvolutions.normReTr (H * H) :=
  SU3Aux.main H hH

