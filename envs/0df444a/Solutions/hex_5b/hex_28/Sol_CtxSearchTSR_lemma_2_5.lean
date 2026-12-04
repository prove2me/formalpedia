-- Prove2me | solution 1 for CtxSearchTSR.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:30:21.193724+00:00
-- url     : https://prove2.me/submissions/9dabba54-fb7e-4195-8693-633608037455

import Mathlib
import Definitions.hex_9f.hex_92.Def_CtxSearchTSR_Algorithm2
import Definitions.hex_1c.hex_66.Def_CtxSearchTSR_Potentials
open Matrix

open CtxSearchTSR

namespace CtxSearchTSRAux

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem a_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < quadA R x := by
  have h := hR.dotProduct_mulVec_pos hx
  simpa [quadA, dirU] using h

theorem isUnit_det {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : IsUnit R.det :=
  isUnit_iff_ne_zero.mpr hR.det_pos.ne'

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem u_vecMul_inv {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ) :
    dirU R x ᵥ* R⁻¹ = x := by
  unfold dirU
  rw [mulVec_eq_vecMul R hR, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_det R hR),
    Matrix.vecMul_one]

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem u_dot_x {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dirU R x ⬝ᵥ x = quadA R x := by
  unfold quadA
  exact dotProduct_comm _ _

theorem u_dot_u {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dirU R x ⬝ᵥ dirU R x = radius R x ^ 2 := by
  unfold radius eucNorm
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem q_cases (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    e * Y = 1 ∨ e * Y = -1 := by
  rcases he with rfl | rfl <;> rcases hY with rfl | rfl <;> norm_num

theorem three_sub_pos (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    0 < 3 - e * Y := by
  rcases q_cases e Y he hY with h | h <;> rw [h] <;> norm_num

theorem inv_update {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    ((update s x e Y).R)⁻¹ = s.R⁻¹ - (e * Y / (3 * quadA s.R x)) • Matrix.vecMulVec x x := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  apply Matrix.inv_eq_right_inv
  show (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x)) *
      (s.R⁻¹ - (e * Y / (3 * quadA s.R x)) • Matrix.vecMulVec x x) = 1
  have e1 : s.R * Matrix.vecMulVec x x = Matrix.vecMulVec (dirU s.R x) x := by
    rw [Matrix.mul_vecMulVec]; rfl
  have e2 : Matrix.vecMulVec (dirU s.R x) (dirU s.R x) * s.R⁻¹ =
      Matrix.vecMulVec (dirU s.R x) x := by
    rw [Matrix.vecMulVec_mul, u_vecMul_inv s.R hR]
  have e3 : Matrix.vecMulVec (dirU s.R x) (dirU s.R x) * Matrix.vecMulVec x x =
      quadA s.R x • Matrix.vecMulVec (dirU s.R x) x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, u_dot_x, Matrix.vecMulVec_smul]
  rw [add_mul, mul_sub, mul_sub, Matrix.mul_nonsing_inv _ (isUnit_det s.R hR),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, e1, e2, e3]
  have key : e * Y / (quadA s.R x * (3 - e * Y)) - e * Y / (3 * quadA s.R x) -
      e * Y / (quadA s.R x * (3 - e * Y)) * (e * Y / (3 * quadA s.R x)) * quadA s.R x = 0 := by
    field_simp
    ring
  set c := e * Y / (quadA s.R x * (3 - e * Y))
  set k := e * Y / (3 * quadA s.R x)
  set V := Matrix.vecMulVec (dirU s.R x) x
  have : (1 : Matrix (Fin d) (Fin d) ℝ) - k • V + (c • V - c • k • quadA s.R x • V) =
      1 + (c - k - c * k * quadA s.R x) • V := by module
  rw [this, key, zero_smul, add_zero]

theorem radius_update {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    radius (update s x e Y).R x = 3 / (3 - e * Y) * radius s.R x := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  have hu : dirU (update s x e Y).R x = (3 / (3 - e * Y)) • dirU s.R x := by
    show (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x)) *ᵥ x = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, outer_mulVec, u_dot_x, smul_smul]
    have hc : 3 / (3 - e * Y) = 1 + e * Y / (quadA s.R x * (3 - e * Y)) * quadA s.R x := by
      field_simp
      ring
    rw [hc, add_smul, one_smul]
    rfl
  have hl : 0 ≤ 3 / (3 - e * Y) := by positivity
  unfold radius eucNorm
  rw [hu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hl]

theorem inv_mulVec_u {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ) :
    R⁻¹ *ᵥ dirU R x = x := by
  unfold dirU
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det R hR), Matrix.one_mulVec]

theorem quad {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x w : Fin d → ℝ)
    (δ k : ℝ) :
    (w - δ • dirU R x) ⬝ᵥ ((R⁻¹ - k • Matrix.vecMulVec x x) *ᵥ (w - δ • dirU R x)) =
      w ⬝ᵥ (R⁻¹ *ᵥ w) - 2 * δ * (x ⬝ᵥ w) + δ ^ 2 * quadA R x -
        k * (x ⬝ᵥ w - δ * quadA R x) ^ 2 := by
  have h1 : x ⬝ᵥ (w - δ • dirU R x) = x ⬝ᵥ w - δ * quadA R x := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rfl
  have h2 : dirU R x ⬝ᵥ (R⁻¹ *ᵥ w) = x ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, u_vecMul_inv R hR]
  have h3 : w ⬝ᵥ x = x ⬝ᵥ w := dotProduct_comm _ _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, h1, Matrix.mulVec_sub,
    Matrix.mulVec_smul, inv_mulVec_u R hR]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h2, h3, u_dot_x]
  ring

theorem r_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < radius R x := by
  have ha := a_pos R hR x hx
  have h0 : 0 ≤ radius R x := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le h0 with h | h
  · exfalso
    have h2 : dirU R x ⬝ᵥ dirU R x = 0 := by rw [u_dot_u, ← h]; ring
    have h3 : dirU R x = 0 := dotProduct_self_eq_zero.mp h2
    have h4 : quadA R x = 0 := by unfold quadA; rw [h3, dotProduct_zero]
    linarith
  · exact h

end CtxSearchTSRAux

namespace CtxSearchTSRAux

theorem core (m z r y1 ym : ℝ) (hr : 0 < r)
    (H : (y1 = 1 ∧ ym = 1 ∧ r / 2 ≤ z - m) ∨ (y1 = -1 ∧ ym = 1 ∧ z - m < r / 2 ∧ -(r / 2) ≤ z - m) ∨
      (y1 = -1 ∧ ym = -1 ∧ z - m < -(r / 2))) :
    (1 / 6) * ((|z - (m + r / 2 * 1)| + |z - (m + r / 2 * (-1))|) / 2) ≤
        phi m r z - (phi (m + r * y1 / (3 - 1 * y1)) (3 * r / (3 - 1 * y1)) z +
          phi (m + r * ym / (3 - (-1) * ym)) (3 * r / (3 - (-1) * ym)) z) / 2 ∧
      (1 / 6) * ((|z - (m + r / 2 * 1)| + |z - (m + r / 2 * (-1))|) / 2) =
        (1 / 6) * max |z - m| (r / 2) ∧
      (phi (m + r * y1 / (3 - 1 * y1)) (3 * r / (3 - 1 * y1)) z +
          phi (m + r * ym / (3 - (-1) * ym)) (3 * r / (3 - (-1) * ym)) z) / 2 ≤
        phi m r z - r / 12 := by
  have e5 : phi m r z = r + (m - z) ^ 2 / r := rfl
  have hrne : r ≠ 0 := hr.ne'
  rcases H with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h'⟩ | ⟨rfl, rfl, h⟩
  · have e1 : |z - (m + r / 2 * 1)| = z - m - r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = z - m + r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = z - m := by
      rw [abs_of_nonneg (by linarith)]; exact max_eq_left h
    have e4 : (phi (m + r * 1 / (3 - 1 * 1)) (3 * r / (3 - 1 * 1)) z +
        phi (m + r * 1 / (3 - (-1) * 1)) (3 * r / (3 - (-1) * 1)) z) / 2 =
        5 * r / 4 + (m - z) ^ 2 / r - 2 * (z - m) / 3 := by
      unfold phi
      norm_num
      field_simp
      ring
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩
  · have e1 : |z - (m + r / 2 * 1)| = -(z - m - r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = z - m + r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = r / 2 :=
      max_eq_right (abs_le.mpr ⟨h', h.le⟩)
    have e4 : (phi (m + r * (-1) / (3 - 1 * (-1))) (3 * r / (3 - 1 * (-1))) z +
        phi (m + r * 1 / (3 - (-1) * 1)) (3 * r / (3 - (-1) * 1)) z) / 2 =
        5 * r / 6 + 4 / 3 * ((m - z) ^ 2 / r) := by
      unfold phi
      norm_num
      field_simp
      ring
    have hD : (m - z) ^ 2 / r ≤ r / 4 := by
      rw [div_le_iff₀ hr]
      nlinarith
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩
  · have e1 : |z - (m + r / 2 * 1)| = -(z - m - r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = -(z - m + r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = -(z - m) := by
      rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)
    have e4 : (phi (m + r * (-1) / (3 - 1 * (-1))) (3 * r / (3 - 1 * (-1))) z +
        phi (m + r * (-1) / (3 - (-1) * (-1))) (3 * r / (3 - (-1) * (-1))) z) / 2 =
        5 * r / 4 + (m - z) ^ 2 / r + 2 * (z - m) / 3 := by
      unfold phi
      norm_num
      field_simp
      ring
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩

theorem sgn_cases (m z r : ℝ) (hr : 0 < r) :
    (sgn0 (z - (m + r / 2 * 1)) = 1 ∧ sgn0 (z - (m + r / 2 * (-1))) = 1 ∧ r / 2 ≤ z - m) ∨
      (sgn0 (z - (m + r / 2 * 1)) = -1 ∧ sgn0 (z - (m + r / 2 * (-1))) = 1 ∧
        z - m < r / 2 ∧ -(r / 2) ≤ z - m) ∨
      (sgn0 (z - (m + r / 2 * 1)) = -1 ∧ sgn0 (z - (m + r / 2 * (-1))) = -1 ∧
        z - m < -(r / 2)) := by
  unfold sgn0
  by_cases h1 : r / 2 ≤ z - m
  · by_cases h2 : -(r / 2) ≤ z - m
    · left
      exact ⟨if_pos (by linarith), if_pos (by linarith), h1⟩
    · exfalso
      linarith
  · by_cases h2 : -(r / 2) ≤ z - m
    · right; left
      exact ⟨if_neg (by linarith), if_pos (by linarith), by linarith, h2⟩
    · right; right
      exact ⟨if_neg (by linarith), if_neg (by linarith), by linarith⟩

end CtxSearchTSRAux

namespace CtxSearchTSRAux

theorem eq32 {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (z : Fin d → ℝ) (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    Phi (update s x e Y).m (update s x e Y).R z - Phi s.m s.R z =
      radius s.R x / quadA s.R x *
        (phi (x ⬝ᵥ (update s x e Y).m) (radius (update s x e Y).R x) (x ⬝ᵥ z) -
          phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z)) := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  have hr := r_pos s.R hR x hx
  have htr : Matrix.trace (update s x e Y).R - Matrix.trace s.R =
      e * Y * radius s.R x ^ 2 / (quadA s.R x * (3 - e * Y)) := by
    rw [← Matrix.trace_sub]
    show Matrix.trace (s.R + (e * Y / (quadA s.R x * (3 - e * Y))) •
      Matrix.vecMulVec (dirU s.R x) (dirU s.R x) - s.R) = _
    rw [add_sub_cancel_left, Matrix.trace_smul, Matrix.trace_vecMulVec, u_dot_u, smul_eq_mul]
    ring
  have hm : (update s x e Y).m =
      s.m + (Y * radius s.R x / (quadA s.R x * (3 - e * Y))) • dirU s.R x := rfl
  have hzm : z - (update s x e Y).m =
      (z - s.m) - (Y * radius s.R x / (quadA s.R x * (3 - e * Y))) • dirU s.R x := by
    rw [hm]; abel
  have hxm : x ⬝ᵥ (update s x e Y).m =
      x ⬝ᵥ s.m + Y * radius s.R x / (quadA s.R x * (3 - e * Y)) * quadA s.R x := by
    rw [hm, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rfl
  have hq := quad s.R hR x (z - s.m) (Y * radius s.R x / (quadA s.R x * (3 - e * Y)))
    (e * Y / (3 * quadA s.R x))
  have ht : x ⬝ᵥ (z - s.m) = x ⬝ᵥ z - x ⬝ᵥ s.m := dotProduct_sub _ _ _
  unfold Phi phi
  rw [inv_update s hR x hx e Y he hY, hzm, hq, radius_update s hR x hx e Y he hY, hxm, ht]
  have key : Matrix.trace (update s x e Y).R = Matrix.trace s.R +
      e * Y * radius s.R x ^ 2 / (quadA s.R x * (3 - e * Y)) := by linarith
  rw [key]
  field_simp
  ring

theorem xm_update {d : ℕ} (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0)
    (e Y : ℝ) (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) :
    x ⬝ᵥ (update s x e Y).m = x ⬝ᵥ s.m + radius s.R x * Y / (3 - e * Y) := by
  have ha := a_pos s.R hR x hx
  have h3 := three_sub_pos e Y he hY
  have hm : (update s x e Y).m =
      s.m + (Y * radius s.R x / (quadA s.R x * (3 - e * Y))) • dirU s.R x := rfl
  rw [hm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  show x ⬝ᵥ s.m + Y * radius s.R x / (quadA s.R x * (3 - e * Y)) * quadA s.R x = _
  congr 1
  field_simp

theorem sgn0_pm (v : ℝ) : sgn0 v = 1 ∨ sgn0 v = -1 := by
  unfold sgn0
  split_ifs
  · left; rfl
  · right; rfl

theorem a_le_r {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (hx : eucNorm x ≤ 1) :
    quadA R x ≤ radius R x := by
  have hxx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxx : x ⬝ᵥ x ≤ 1 := by
    have h1 : Real.sqrt (x ⬝ᵥ x) ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) hx
    rwa [Real.sq_sqrt hxx0] at h1
  have hcs : quadA R x ^ 2 ≤ (x ⬝ᵥ x) * (dirU R x ⬝ᵥ dirU R x) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (dirU R x)
    simpa [quadA, dotProduct, sq] using this
  have hr0 : 0 ≤ radius R x := Real.sqrt_nonneg _
  have huu0 : 0 ≤ dirU R x ⬝ᵥ dirU R x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [u_dot_u] at hcs huu0
  by_contra hc
  push Not at hc
  nlinarith

theorem key_step {d : ℕ} (z : Fin d → ℝ) (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (e : ℝ) (he : e = 1 ∨ e = -1) :
    Phi (update s x e (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e)))).m
        (update s x e (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e)))).R z -
      Phi s.m s.R z =
    radius s.R x / quadA s.R x *
      (phi (x ⬝ᵥ s.m + radius s.R x * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e)) /
            (3 - e * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e))))
          (3 * radius s.R x / (3 - e * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e))))
          (x ⬝ᵥ z) -
        phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z)) := by
  have hY := sgn0_pm (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * e))
  have h : ∀ q r : ℝ, 3 / q * r = 3 * r / q := fun q r => by ring
  rw [eq32 s hR x hx z e _ he hY, xm_update s hR x hx e _ he hY,
    radius_update s hR x hx e _ he hY, h]

end CtxSearchTSRAux

theorem solution {d : ℕ} (z : Fin d → ℝ) (s : State d) (hR : s.R.PosDef) (x : Fin d → ℝ)
    (hx : eucNorm x ≤ 1) :
    (∑ b : Bool, searchLoss z x (price s x (signOf b))) / 2 ≤
      6 * (Phi s.m s.R z - (∑ b : Bool, Phi (step z s x b).m (step z s x b).R z) / 2) := by
  open CtxSearchTSRAux in
  have h1 : signOf true = 1 := by simp [signOf]
  have hm1 : signOf false = -1 := by simp [signOf]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases eq_or_ne x 0 with rfl | hx0
  · have hu : dirU s.R 0 = 0 := by unfold dirU; simp
    have hr0 : radius s.R 0 = 0 := by unfold radius eucNorm; rw [hu]; simp
    have hmm : ∀ b, (step z s 0 b).m = s.m := fun b => by
      show s.m + _ • dirU s.R 0 = s.m
      rw [hu, smul_zero, add_zero]
    have hRR : ∀ b, (step z s 0 b).R = s.R := fun b => by
      show s.R + _ • Matrix.vecMulVec (dirU s.R 0) (dirU s.R 0) = s.R
      rw [hu]
      simp
    have hloss : ∀ b, searchLoss z 0 (price s 0 (signOf b)) = 0 := fun b => by
      unfold searchLoss price
      rw [hr0]
      simp
    rw [hloss, hloss, hmm, hmm, hRR, hRR]
    linarith
  · have ha := a_pos s.R hR x hx0
    have hr := r_pos s.R hR x hx0
    have kT := key_step z s hR x hx0 1 (Or.inl rfl)
    have kF := key_step z s hR x hx0 (-1) (Or.inr rfl)
    obtain ⟨c1, -, c3⟩ := core (x ⬝ᵥ s.m) (x ⬝ᵥ z) (radius s.R x) _ _ hr
      (sgn_cases (x ⬝ᵥ s.m) (x ⬝ᵥ z) (radius s.R x) hr)
    have hra : 1 ≤ radius s.R x / quadA s.R x := by
      rw [le_div_iff₀ ha, one_mul]
      exact a_le_r s.R x hx
    have eT : step z s x true = update s x 1
        (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1))) := by
      unfold step feedback price
      rw [h1]
    have eF : step z s x false = update s x (-1)
        (sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1)))) := by
      unfold step feedback price
      rw [hm1]
    have lT : searchLoss z x (price s x (signOf true)) =
        |x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1)| := by rw [h1]; rfl
    have lF : searchLoss z x (price s x (signOf false)) =
        |x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1))| := by rw [hm1]; rfl
    rw [eT, eF, lT, lF]
    nlinarith [mul_le_mul_of_nonneg_right hra (by linarith : (0:ℝ) ≤
      phi (x ⬝ᵥ s.m) (radius s.R x) (x ⬝ᵥ z) -
        (phi (x ⬝ᵥ s.m + radius s.R x * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1)) /
              (3 - 1 * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1))))
            (3 * radius s.R x / (3 - 1 * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * 1))))
            (x ⬝ᵥ z) +
          phi (x ⬝ᵥ s.m + radius s.R x * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1))) /
              (3 - (-1) * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1)))))
            (3 * radius s.R x / (3 - (-1) * sgn0 (x ⬝ᵥ z - (x ⬝ᵥ s.m + radius s.R x / 2 * (-1)))))
            (x ⬝ᵥ z)) / 2)]
