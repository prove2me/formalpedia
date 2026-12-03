-- Prove2me | solution 1 for ExactKMeans.ProductReduction.key_det_lower
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-12-02T20:17:41.969024+00:00
-- url     : https://prove2.me/submissions/52c5199d-08bc-4405-8443-6648af85aecc

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement
import Theorems.hex_82.hex_56.Thm_ExactKMeans_ProductReduction_alpha_spec

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace A24

lemma N_ge6 (p : Parameters) : 6 ≤ p.N := Nat.mul_le_mul p.q_ge p.t_ge

lemma two_t_le (p : Parameters) : 2 * p.t ≤ p.N := Nat.mul_le_mul_right _ p.q_ge

lemma beta_arg (p : Parameters) :
    0 ≤ 1 / (4 * (p.a : ℝ) ^ 2 * Real.sqrt p.b) ∧ 1 / (4 * (p.a : ℝ) ^ 2 * Real.sqrt p.b) ≤ 1 := by
  have ha : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have hb : (1 : ℝ) ≤ p.b := by exact_mod_cast p.b_pos
  have hsb : 1 ≤ Real.sqrt p.b := Real.one_le_sqrt.mpr hb
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

lemma lam_ge (p : Parameters) : (p.t - 1) * p.N ^ 10 ≤ p.lam := by
  have hN6 := N_ge6 p
  have h2t := two_t_le p
  have h1 : p.N ^ 11 ≤ p.N ^ 12 - p.N := by
    have : p.N ^ 11 * 2 ≤ p.N ^ 12 := by
      rw [pow_succ p.N 11]; exact Nat.mul_le_mul_left _ (by omega)
    have : p.N ≤ p.N ^ 11 := Nat.le_self_pow (by norm_num) p.N
    omega
  have h2 : (p.t - 1) * p.N ^ 10 ≤ p.N ^ 11 := by
    rw [pow_succ p.N 10, mul_comm (p.N ^ 10)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : p.N ^ 12 - p.N ≤ p.lam := by
    show p.N ^ 12 - p.N ≤ p.N ^ 12 - p.t + 1
    omega
  omega

lemma lam_le (p : Parameters) : (p.lam : ℝ) ≤ (p.N : ℝ) ^ 12 := by
  have : p.lam ≤ p.N ^ 12 := by
    show p.N ^ 12 - p.t + 1 ≤ p.N ^ 12
    have : 1 ≤ p.t := by have := p.t_ge; omega
    have : p.t ≤ p.N ^ 12 := by
      have := two_t_le p
      have : p.N ≤ p.N ^ 12 := Nat.le_self_pow (by norm_num) _
      omega
    omega
  exact_mod_cast this

lemma NR (p : Parameters) : (6 : ℝ) ≤ p.N := by exact_mod_cast N_ge6 p

lemma alpha_le (p : Parameters) : p.alpha ≤ 1 / (p.lam : ℝ) := by
  obtain ⟨-, -, h, -⟩ := alpha_spec p
  have hl : (0 : ℝ) < p.lam := by
    have : 1 ≤ p.lam := by show 1 ≤ p.N ^ 12 - p.t + 1; omega
    exact_mod_cast this
  rw [le_div_iff₀ hl]; linarith

lemma sin_alpha_bounds (p : Parameters) :
    1 / (4 * (p.N : ℝ) ^ 12) ≤ Real.sin p.alpha ∧ Real.sin p.alpha ≤ 1 := by
  obtain ⟨hα0, hαl1, -, -, -, -⟩ := alpha_spec p
  have hαl := alpha_le p
  have hl := lam_le p
  have hl0 : (0 : ℝ) < p.lam := by
    have : 1 ≤ p.lam := by show 1 ≤ p.N ^ 12 - p.t + 1; have := p.t_ge; omega
    exact_mod_cast this
  have hα1 : p.alpha ≤ 1 := hαl.trans (by rw [div_le_one hl0]; exact_mod_cast (by
    show 1 ≤ p.N ^ 12 - p.t + 1; omega : 1 ≤ p.lam))
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hsin := Real.mul_le_sin hα0.le (by linarith)
  refine ⟨?_, Real.sin_le_one _⟩
  have hαlo : 1 / (2 * (p.lam : ℝ)) ≤ p.alpha := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1 : 1 / (4 * (p.N : ℝ) ^ 12) ≤ 2 / Real.pi * (1 / (2 * (p.lam : ℝ))) := by
    rw [show 2 / Real.pi * (1 / (2 * (p.lam : ℝ))) = 1 / (Real.pi * p.lam) by field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h2 : 2 / Real.pi * (1 / (2 * (p.lam : ℝ))) ≤ 2 / Real.pi * p.alpha :=
    mul_le_mul_of_nonneg_left hαlo (by positivity)
  linarith

lemma b_le_N (p : Parameters) : (p.b : ℝ) ≤ p.N := by
  have h1 : p.b ≤ p.a * p.b := Nat.le_mul_of_pos_left _ p.a_pos
  have h2 : p.a * p.b ≤ p.N := Nat.le_mul_of_pos_right _ (by have := p.t_ge; omega)
  exact_mod_cast h1.trans h2

lemma sqrtb_bounds (p : Parameters) : 1 ≤ Real.sqrt p.b ∧ Real.sqrt p.b ≤ p.N := by
  have hb : (1 : ℝ) ≤ p.b := by exact_mod_cast p.b_pos
  refine ⟨Real.one_le_sqrt.mpr hb, ?_⟩
  have hN := NR p
  rw [Real.sqrt_le_left (by linarith)]
  have := b_le_N p
  nlinarith

lemma alpha_bounds (p : Parameters) : 0 < p.alpha ∧ p.alpha ≤ 1 := by
  obtain ⟨hα0, -, -, -⟩ := alpha_spec p
  refine ⟨hα0, (alpha_le p).trans ?_⟩
  have : 1 ≤ p.lam := by show 1 ≤ p.N ^ 12 - p.t + 1; have := p.t_ge; omega
  rw [div_le_one (by exact_mod_cast (by omega : 0 < p.lam))]; exact_mod_cast this

end A24

namespace KDet

theorem core (sb cβ s1 c1 s2 c2 cf1 sf1 cf2 sf2 e D r t δ A : ℝ)
    (hsb : sb ≠ 0) (hA : A ≠ 0) (hsps : s2 * c1 - c2 * s1 ≠ 0) :
    let sβ := 1 / (4 * A ^ 2 * sb)
    let B := sb ^ 2
    let T := 4 * D
    let sps := s2 * c1 - c2 * s1
    let cps := c2 * c1 + s2 * s1
    let q1 := fun X Y Z : ℝ => sβ * (s1 * X + c1 * Y) + cβ * Z
    let q2 := fun X Y Z : ℝ => sβ * (s2 * X + c2 * Y) + cβ * Z - cβ * T
    let m1 := fun X Y : ℝ => c1 * X - s1 * Y
    let m2 := fun X Y : ℝ => c2 * X - s2 * Y
    let U1 := fun X Y Z : ℝ =>
      (cps * (q1 X Y Z * (B - 1) / sb) - q2 X Y Z * (B * e - 1) / sb) / sps + m1 X Y / sb
    let U2 := fun X Y Z : ℝ =>
      (q1 X Y Z * (B * e - 1) / sb - cps * (q2 X Y Z * (B - 1) / sb)) / sps + m2 X Y / sb
    let res1 := fun X Y Z : ℝ => cf1 * sb * q1 X Y Z - sf1 * U1 X Y Z
    let res2 := fun X Y Z : ℝ => cf2 * sb * q2 X Y Z - sf2 * U2 X Y Z + t * δ + sb * cβ * T
    let res4 := fun X Y Z : ℝ => 4 * D * (Z - T / 2) + r * ((m1 X Y + m2 X Y) +
      ((cf1 - 1) * U1 X Y Z + sf1 * sb * q1 X Y Z + (cf2 - 1) * U2 X Y Z + sf2 * sb * q2 X Y Z) / sb)
    let det3 := fun a b c d e f g h i : ℝ => a * (e * i - f * h) - d * (b * i - c * h) + g * (b * f - c * e)
    let m00 := res1 1 0 0 - res1 0 0 0
    let m01 := res2 1 0 0 - res2 0 0 0
    let m02 := res4 1 0 0 - res4 0 0 0
    let m10 := res1 0 1 0 - res1 0 0 0
    let m11 := res2 0 1 0 - res2 0 0 0
    let m12 := res4 0 1 0 - res4 0 0 0
    let m20 := res1 0 0 1 - res1 0 0 0
    let m21 := res2 0 0 1 - res2 0 0 0
    let m22 := res4 0 0 1 - res4 0 0 0
    let DET := det3 m00 m01 m02 m10 m11 m12 m20 m21 m22
    ∃ x11 x12 x13 x21 x22 x23 x31 x32 x33 : ℝ, DET = -(sβ ^ 2 * sps) * (x11 * (x22 * x33 - x23 * x32) - x12 * (x21 * x33 - x23 * x31) + x13 * (x21 * x32 - x22 * x31)) ∧
      x11 = cf1 * sb - sf1 * (cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) ∧
      x12 = -sf2 * (((sb * e - (1 / sb)) - 4 * A ^ 2 * (c2 ^ 2 + s2 ^ 2)) * (1 / sps)) ∧
      x13 = r * ((-(cps + (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2 * sb) * (1 / sps)) + ((cf1 - 1) * (cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) + sf1 * sb + (cf2 - 1) * (((sb * e - (1 / sb)) - 4 * A ^ 2 * (c2 ^ 2 + s2 ^ 2)) * (1 / sps))) * (1 / sb)) ∧
      x21 = -sf1 * ((-(sb * e - (1 / sb)) + 4 * A ^ 2 * (c1 ^ 2 + s1 ^ 2)) * (1 / sps)) ∧
      x22 = cf2 * sb - sf2 * (-cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) ∧
      x23 = r * ((((c1 ^ 2 + s1 ^ 2) + cps) * (4 * A ^ 2 * sb) * (1 / sps)) + ((cf1 - 1) * ((-(sb * e - (1 / sb)) + 4 * A ^ 2 * (c1 ^ 2 + s1 ^ 2)) * (1 / sps)) + (cf2 - 1) * (-cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) + sf2 * sb) * (1 / sb)) ∧
      x31 = -sf1 * (-cβ * ((c1 ^ 2 + s1 ^ 2) - cps) * (4 * A ^ 2) * (1 / sps)) ∧
      x32 = -sf2 * (-cβ * (cps - (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2) * (1 / sps)) ∧
      x33 = 4 * D + r * ((-cβ * ((c1 ^ 2 + s1 ^ 2) - (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2 * sb) * (1 / sps)) + ((cf1 - 1) * (-cβ * ((c1 ^ 2 + s1 ^ 2) - cps) * (4 * A ^ 2) * (1 / sps)) + (cf2 - 1) * (-cβ * (cps - (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2) * (1 / sps))) * (1 / sb)) := by
  intro sβ B T sps cps q1 q2 m1 m2 U1 U2 res1 res2 res4 det3 m00 m01 m02 m10 m11 m12 m20 m21 m22 DET
  have hsps' : sps ≠ 0 := hsps
  have hsβ : sβ ≠ 0 := by simp only [sβ]; positivity
  obtain ⟨x11, hx11⟩ : ∃ x : ℝ, x = cf1 * sb - sf1 * (cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ x : ℝ, x = -sf2 * (((sb * e - (1 / sb)) - 4 * A ^ 2 * (c2 ^ 2 + s2 ^ 2)) * (1 / sps)) := ⟨_, rfl⟩
  obtain ⟨x13, hx13⟩ : ∃ x : ℝ, x = r * ((-(cps + (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2 * sb) * (1 / sps)) + ((cf1 - 1) * (cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) + sf1 * sb + (cf2 - 1) * (((sb * e - (1 / sb)) - 4 * A ^ 2 * (c2 ^ 2 + s2 ^ 2)) * (1 / sps))) * (1 / sb)) := ⟨_, rfl⟩
  obtain ⟨x21, hx21⟩ : ∃ x : ℝ, x = -sf1 * ((-(sb * e - (1 / sb)) + 4 * A ^ 2 * (c1 ^ 2 + s1 ^ 2)) * (1 / sps)) := ⟨_, rfl⟩
  obtain ⟨x22, hx22⟩ : ∃ x : ℝ, x = cf2 * sb - sf2 * (-cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) := ⟨_, rfl⟩
  obtain ⟨x23, hx23⟩ : ∃ x : ℝ, x = r * ((((c1 ^ 2 + s1 ^ 2) + cps) * (4 * A ^ 2 * sb) * (1 / sps)) + ((cf1 - 1) * ((-(sb * e - (1 / sb)) + 4 * A ^ 2 * (c1 ^ 2 + s1 ^ 2)) * (1 / sps)) + (cf2 - 1) * (-cps * ((sb - (1 / sb)) - 4 * A ^ 2) * (1 / sps)) + sf2 * sb) * (1 / sb)) := ⟨_, rfl⟩
  obtain ⟨x31, hx31⟩ : ∃ x : ℝ, x = -sf1 * (-cβ * ((c1 ^ 2 + s1 ^ 2) - cps) * (4 * A ^ 2) * (1 / sps)) := ⟨_, rfl⟩
  obtain ⟨x32, hx32⟩ : ∃ x : ℝ, x = -sf2 * (-cβ * (cps - (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2) * (1 / sps)) := ⟨_, rfl⟩
  obtain ⟨x33, hx33⟩ : ∃ x : ℝ, x = 4 * D + r * ((-cβ * ((c1 ^ 2 + s1 ^ 2) - (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2 * sb) * (1 / sps)) + ((cf1 - 1) * (-cβ * ((c1 ^ 2 + s1 ^ 2) - cps) * (4 * A ^ 2) * (1 / sps)) + (cf2 - 1) * (-cβ * (cps - (c2 ^ 2 + s2 ^ 2)) * (4 * A ^ 2) * (1 / sps))) * (1 / sb)) := ⟨_, rfl⟩
  have h00 : m00 = sβ * s1 * x11 + sβ * s2 * x21 := by
    rw [hx11, hx21]
    simp only [m00, res1, U1, q1, q2, m1, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h01 : m01 = sβ * s1 * x12 + sβ * s2 * x22 := by
    rw [hx12, hx22]
    simp only [m01, res2, U2, q1, q2, m2, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h02 : m02 = sβ * s1 * x13 + sβ * s2 * x23 := by
    rw [hx13, hx23]
    simp only [m02, res4, U1, U2, q1, q2, m1, m2, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h10 : m10 = sβ * c1 * x11 + sβ * c2 * x21 := by
    rw [hx11, hx21]
    simp only [m10, res1, U1, q1, q2, m1, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h11 : m11 = sβ * c1 * x12 + sβ * c2 * x22 := by
    rw [hx12, hx22]
    simp only [m11, res2, U2, q1, q2, m2, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h12 : m12 = sβ * c1 * x13 + sβ * c2 * x23 := by
    rw [hx13, hx23]
    simp only [m12, res4, U1, U2, q1, q2, m1, m2, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h20 : m20 = cβ * x11 + cβ * x21 + x31 := by
    rw [hx11, hx21, hx31]
    simp only [m20, res1, U1, q1, q2, m1, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h21 : m21 = cβ * x12 + cβ * x22 + x32 := by
    rw [hx12, hx22, hx32]
    simp only [m21, res2, U2, q1, q2, m2, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  have h22 : m22 = cβ * x13 + cβ * x23 + x33 := by
    rw [hx13, hx23, hx33]
    simp only [m22, res4, U1, U2, q1, q2, m1, m2, cps, T, sβ, B]
    field_simp
    simp only [sps]; ring
  refine ⟨x11, x12, x13, x21, x22, x23, x31, x32, x33, ?_, hx11, hx12, hx13, hx21, hx22, hx23, hx31, hx32, hx33⟩
  show det3 m00 m01 m02 m10 m11 m12 m20 m21 m22 = _
  simp only [det3]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [sps]
  ring

end KDet

namespace KDet

lemma ab_add {a b X Y : ℝ} (h1 : |a| ≤ X) (h2 : |b| ≤ Y) : |a + b| ≤ X + Y :=
  (abs_add_le a b).trans (add_le_add h1 h2)

lemma ab_mul {a b X Y : ℝ} (h1 : |a| ≤ X) (h2 : |b| ≤ Y) : |a * b| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma ab3 {a b c X Y Z : ℝ} (h1 : |a| ≤ X) (h2 : |b| ≤ Y) (h3 : |c| ≤ Z) : |a * b * c| ≤ X * Y * Z :=
  ab_mul (ab_mul h1 h2) h3

/-- Diagonally dominant 3×3 determinant. -/
lemma det_lb (sb D η Q x11 x12 x13 x21 x22 x23 x31 x32 x33 : ℝ) (hsb : 1 ≤ sb) (hD : 1 ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 100) (hQη : Q * η ≤ sb / 10)
    (h11 : |x11 - sb| ≤ η * sb) (h22 : |x22 - sb| ≤ η * sb) (h12 : |x12| ≤ η * sb) (h21 : |x21| ≤ η * sb)
    (h31 : |x31| ≤ η) (h32 : |x32| ≤ η) (h13 : |x13| ≤ Q) (h23 : |x23| ≤ Q) (h33 : |x33 - 4 * D| ≤ 3 * η) :
    2 * sb ^ 2 * D ≤ x11 * (x22 * x33 - x23 * x32) - x12 * (x21 * x33 - x23 * x31) +
      x13 * (x21 * x32 - x22 * x31) := by
  have hsb0 : 0 ≤ sb := by linarith
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans h13
  rw [abs_le] at h11 h22 h33
  have a11 : |x11| ≤ (101 / 100) * sb := by rw [abs_le]; constructor <;> nlinarith
  have a22 : |x22| ≤ (101 / 100) * sb := by rw [abs_le]; constructor <;> nlinarith
  have a33 : |x33| ≤ (403 / 100) * D := by rw [abs_le]; constructor <;> nlinarith
  have l11 : (99 / 100) * sb ≤ x11 := by nlinarith
  have l22 : (99 / 100) * sb ≤ x22 := by nlinarith
  have l33 : (397 / 100) * D ≤ x33 := by nlinarith
  have T1 : (99 / 100) * sb * ((99 / 100) * sb) * ((397 / 100) * D) ≤ x11 * x22 * x33 :=
    mul_le_mul (mul_le_mul l11 l22 (by positivity) (by linarith)) l33 (by positivity) (by nlinarith)
  have T2 := ab3 a11 h23 h32
  have T3 := ab3 h12 h21 a33
  have T4 := ab3 h12 h23 h31
  have T5 := ab3 h13 h21 h32
  have T6 := ab3 h13 a22 h31
  have e2 : (101 / 100) * sb * Q * η ≤ (101 / 100) * sb * (sb / 10) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQη (by positivity)
  have e3 : η * sb * (η * sb) * ((403 / 100) * D) ≤ (1 / 100) * sb * ((1 / 100) * sb) * ((403 / 100) * D) := by
    have : η * sb ≤ (1 / 100) * sb := mul_le_mul_of_nonneg_right hη hsb0
    exact mul_le_mul (mul_le_mul this this (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
  have e4 : η * sb * Q * η ≤ (1 / 100) * sb * (sb / 10) := by
    rw [show η * sb * Q * η = η * sb * (Q * η) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hη hsb0) hQη (by positivity) (by positivity)
  have e5 : Q * (η * sb) * η ≤ (1 / 100) * sb * (sb / 10) := by
    rw [show Q * (η * sb) * η = η * sb * (Q * η) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hη hsb0) hQη (by positivity) (by positivity)
  have e6 : Q * ((101 / 100) * sb) * η ≤ (101 / 100) * sb * (sb / 10) := by
    rw [show Q * ((101 / 100) * sb) * η = (101 / 100) * sb * (Q * η) by ring]
    exact mul_le_mul_of_nonneg_left hQη (by positivity)
  have hS : sb * sb ≤ sb * sb * D := le_mul_of_one_le_right (by positivity) hD
  have hexp : x11 * (x22 * x33 - x23 * x32) - x12 * (x21 * x33 - x23 * x31) + x13 * (x21 * x32 - x22 * x31)
      = x11 * x22 * x33 - x11 * x23 * x32 - x12 * x21 * x33 + x12 * x23 * x31 + x13 * x21 * x32
        - x13 * x22 * x31 := by ring
  rw [hexp, sq]
  have q1 := le_abs_self (x11 * x23 * x32)
  have q2 := le_abs_self (x12 * x21 * x33)
  have q3 := neg_abs_le (x12 * x23 * x31)
  have q4 := neg_abs_le (x13 * x21 * x32)
  have q5 := le_abs_self (x13 * x22 * x31)
  have f1 : (99 / 100) * sb * ((99 / 100) * sb) * ((397 / 100) * D) = (3890997 / 1000000) * (sb * sb * D) := by ring
  have f2 : (101 / 100) * sb * (sb / 10) = (101 / 1000) * (sb * sb) := by ring
  have f3 : (1 / 100) * sb * ((1 / 100) * sb) * ((403 / 100) * D) = (403 / 1000000) * (sb * sb * D) := by ring
  have f4 : (1 / 100) * sb * (sb / 10) = (1 / 1000) * (sb * sb) := by ring
  rw [f1] at T1
  rw [f2] at e2 e6
  rw [f3] at e3
  rw [f4] at e4 e5
  have g2 := T2.trans e2
  have g3 := T3.trans e3
  have g4 := T4.trans e4
  have g5 := T5.trans e5
  have g6 := T6.trans e6
  have hY : 0 ≤ sb * sb := mul_self_nonneg sb
  linarith

set_option maxHeartbeats 1000000 in
theorem bnd (sb A cβ cps sps e r cf1 sf1 cf2 sf2 D σ W V x11 x12 x13 x21 x22 x23 x31 x32 x33 : ℝ)
    (hsb : 1 ≤ sb) (hA : 2 ≤ A) (hcβ : |cβ| ≤ 1) (hcps0 : 0 ≤ cps) (hcps1 : cps ≤ 1)
    (hcs : 1 - cps ≤ sps) (hspsD : D / (2 * A ^ 2) ≤ sps) (hD : 1 ≤ D)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (hsf1 : |sf1| ≤ σ) (hsf2 : |sf2| ≤ σ) (hcf1 : |cf1 - 1| ≤ σ) (hcf2 : |cf2 - 1| ≤ σ)
    (hσ0 : 0 ≤ σ) (hσ : σ * A ^ 8 ≤ 1 / 10000) (hW : W = 1 / sps) (hV : V = 1 / sb)
    (hx11 : x11 = cf1 * sb - sf1 * (cps * ((sb - V) - 4 * A ^ 2) * W))
    (hx12 : x12 = -sf2 * (((sb * e - V) - 4 * A ^ 2 * 1) * W))
    (hx13 : x13 = r * ((-(cps + 1) * (4 * A ^ 2 * sb) * W) + ((cf1 - 1) * (cps * ((sb - V) - 4 * A ^ 2) * W) + sf1 * sb + (cf2 - 1) * (((sb * e - V) - 4 * A ^ 2 * 1) * W)) * V))
    (hx21 : x21 = -sf1 * ((-(sb * e - V) + 4 * A ^ 2 * 1) * W))
    (hx22 : x22 = cf2 * sb - sf2 * (-cps * ((sb - V) - 4 * A ^ 2) * W))
    (hx23 : x23 = r * (((1 + cps) * (4 * A ^ 2 * sb) * W) + ((cf1 - 1) * ((-(sb * e - V) + 4 * A ^ 2 * 1) * W) + (cf2 - 1) * (-cps * ((sb - V) - 4 * A ^ 2) * W) + sf2 * sb) * V))
    (hx31 : x31 = -sf1 * (-cβ * (1 - cps) * (4 * A ^ 2) * W))
    (hx32 : x32 = -sf2 * (-cβ * (cps - 1) * (4 * A ^ 2) * W))
    (hx33 : x33 = 4 * D + r * ((-cβ * (1 - 1) * (4 * A ^ 2 * sb) * W) + ((cf1 - 1) * (-cβ * (1 - cps) * (4 * A ^ 2) * W) + (cf2 - 1) * (-cβ * (cps - 1) * (4 * A ^ 2) * W)) * V)) :
    1 / (16 * A ^ 6) ≤ |-((1 / (4 * A ^ 2 * sb)) ^ 2 * sps) *
      (x11 * (x22 * x33 - x23 * x32) - x12 * (x21 * x33 - x23 * x31) + x13 * (x21 * x32 - x22 * x31))| := by
  have hsb0' : (0 : ℝ) ≤ sb := by linarith
  have hA0 : 0 < A := by linarith
  have hA2 : 0 < A ^ 2 := by positivity
  have hsps0 : 0 < sps := lt_of_lt_of_le (by positivity) hspsD
  have hW0 : 0 < W := by rw [hW]; positivity
  have hWA : W ≤ 2 * A ^ 2 := by
    rw [hW, div_le_iff₀ hsps0]
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * A ^ 2)).mp hspsD
    linarith
  have hV0 : 0 < V := by rw [hV]; positivity
  have hV1 : V ≤ 1 := by rw [hV, div_le_one (by linarith)]; exact hsb
  have hWs : (1 - cps) * W ≤ 1 := by rw [hW, mul_one_div, div_le_one hsps0]; exact hcs
  obtain ⟨u11, hu11⟩ : ∃ u : ℝ, u = (cps * ((sb - V) - 4 * A ^ 2) * W) := ⟨_, rfl⟩
  obtain ⟨u12, hu12⟩ : ∃ u : ℝ, u = ((-(sb * e - V) + 4 * A ^ 2 * 1) * W) := ⟨_, rfl⟩
  obtain ⟨u1z, hu1z⟩ : ∃ u : ℝ, u = (-cβ * (1 - cps) * (4 * A ^ 2) * W) := ⟨_, rfl⟩
  obtain ⟨u21, hu21⟩ : ∃ u : ℝ, u = (((sb * e - V) - 4 * A ^ 2 * 1) * W) := ⟨_, rfl⟩
  obtain ⟨u22, hu22⟩ : ∃ u : ℝ, u = (-cps * ((sb - V) - 4 * A ^ 2) * W) := ⟨_, rfl⟩
  obtain ⟨u2z, hu2z⟩ : ∃ u : ℝ, u = (-cβ * (cps - 1) * (4 * A ^ 2) * W) := ⟨_, rfl⟩
  rw [← hu11] at hx11 hx13
  rw [← hu21] at hx12 hx13
  rw [← hu12] at hx21 hx23
  rw [← hu22] at hx22 hx23
  rw [← hu1z] at hx31 hx33
  rw [← hu2z] at hx32 hx33
  have hA4 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA4' : (16 : ℝ) ≤ A ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hA 4; norm_num at this; exact this
  have hA8 : A ^ 4 * 16 ≤ A ^ 8 := by
    rw [show A ^ 8 = A ^ 4 * A ^ 4 by ring]; exact mul_le_mul_of_nonneg_left hA4' (by positivity)
  have hσ4 : σ * A ^ 4 ≤ 1 / 160000 := by
    have := mul_le_mul_of_nonneg_left hA8 hσ0; linarith
  have hσA4 : 0 ≤ σ * A ^ 4 := by positivity
  have hσA4sb : 0 ≤ σ * A ^ 4 * sb := by positivity
  have hσsb : σ * sb ≤ σ * A ^ 4 * sb := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsb0' (by linarith)) hσ0
  have hσA2 : σ * A ^ 2 ≤ σ * A ^ 4 := mul_le_mul_of_nonneg_left hA4 hσ0
  have hσsb' : σ * A ^ 4 * sb ≤ 1 / 160000 * sb := mul_le_mul_of_nonneg_right hσ4 hsb0'
  have hA4sb : (1 : ℝ) ≤ A ^ 4 * sb := by
    have := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ A ^ 4) hsb; linarith
  have aV : |sb - V| ≤ sb := by rw [abs_le]; constructor <;> linarith
  have aeV : |sb * e - V| ≤ sb := by
    have h1 : sb * e ≤ sb := mul_le_of_le_one_right hsb0' he1
    have h2 : 0 ≤ sb * e := mul_nonneg hsb0' he0
    rw [abs_le]; constructor <;> linarith
  have aCore : (sb + 4 * A ^ 2) * W ≤ 10 * A ^ 4 * sb := by
    have h1 : (sb + 4 * A ^ 2) * W ≤ (sb + 4 * A ^ 2) * (2 * A ^ 2) :=
      mul_le_mul_of_nonneg_left hWA (by positivity)
    have h2 : A ^ 2 * sb ≤ A ^ 4 * sb := mul_le_mul_of_nonneg_right hA4 hsb0'
    have h3 : A ^ 4 ≤ A ^ 4 * sb := le_mul_of_one_le_right (by positivity) hsb
    linarith
  have acps : |cps| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have a4 : |4 * A ^ 2| ≤ 4 * A ^ 2 := le_of_eq (abs_of_pos (by positivity))
  have aW : |W| ≤ W := le_of_eq (abs_of_pos hW0)
  have aS1 : |sb - V - 4 * A ^ 2| ≤ sb + 4 * A ^ 2 := by
    have := ab_add aV ((abs_neg (4 * A ^ 2)).trans_le a4)
    rwa [← sub_eq_add_neg] at this
  have aS2 : |sb * e - V - 4 * A ^ 2 * 1| ≤ sb + 4 * A ^ 2 := by
    have := ab_add aeV ((abs_neg (4 * A ^ 2)).trans_le a4)
    rw [← sub_eq_add_neg] at this; rwa [mul_one]
  have aS3 : |-(sb * e - V) + 4 * A ^ 2 * 1| ≤ sb + 4 * A ^ 2 := by
    rw [mul_one]; exact ab_add ((abs_neg _).trans_le aeV) a4
  have bu11 : |u11| ≤ 10 * A ^ 4 * sb := by
    rw [hu11, mul_assoc]; have := ab_mul acps (ab_mul aS1 aW); linarith
  have bu22 : |u22| ≤ 10 * A ^ 4 * sb := by
    rw [hu22, mul_assoc]; have := ab_mul ((abs_neg cps).trans_le acps) (ab_mul aS1 aW); linarith
  have bu12 : |u12| ≤ 10 * A ^ 4 * sb := by
    rw [hu12]; have := ab_mul aS3 aW; linarith
  have bu21 : |u21| ≤ 10 * A ^ 4 * sb := by
    rw [hu21]; have := ab_mul aS2 aW; linarith
  have h1W : |(1 - cps) * W| ≤ 1 := by rw [abs_of_nonneg (mul_nonneg (by linarith) hW0.le)]; exact hWs
  have bu1z : |u1z| ≤ 4 * A ^ 2 := by
    rw [hu1z, show -cβ * (1 - cps) * (4 * A ^ 2) * W = -cβ * (4 * A ^ 2) * ((1 - cps) * W) by ring]
    have := ab3 ((abs_neg cβ).trans_le hcβ) a4 h1W; linarith
  have bu2z : |u2z| ≤ 4 * A ^ 2 := by
    rw [hu2z, show -cβ * (cps - 1) * (4 * A ^ 2) * W = cβ * (4 * A ^ 2) * ((1 - cps) * W) by ring]
    have := ab3 hcβ a4 h1W; linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 11 * (σ * A ^ 4) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 68 * A ^ 4 * sb := ⟨_, rfl⟩
  have hηs : 0 ≤ η := by rw [hη]; positivity
  have k11 : |x11 - sb| ≤ η * sb := by
    rw [hx11, show cf1 * sb - sf1 * u11 - sb = (cf1 - 1) * sb + (-sf1) * u11 by ring]
    have := ab_add (ab_mul hcf1 (le_of_eq (abs_of_pos (by linarith : (0:ℝ) < sb))))
      (ab_mul ((abs_neg sf1).trans_le hsf1) bu11)
    rw [hη]; linarith
  have k22 : |x22 - sb| ≤ η * sb := by
    rw [hx22, show cf2 * sb - sf2 * u22 - sb = (cf2 - 1) * sb + (-sf2) * u22 by ring]
    have := ab_add (ab_mul hcf2 (le_of_eq (abs_of_pos (by linarith : (0:ℝ) < sb))))
      (ab_mul ((abs_neg sf2).trans_le hsf2) bu22)
    rw [hη]; linarith
  have k12 : |x12| ≤ η * sb := by
    have := ab_mul ((abs_neg sf2).trans_le hsf2) bu21
    rw [hx12, hη]; linarith
  have k21 : |x21| ≤ η * sb := by
    have := ab_mul ((abs_neg sf1).trans_le hsf1) bu12
    rw [hx21, hη]; linarith
  have k31 : |x31| ≤ η := by
    have := ab_mul ((abs_neg sf1).trans_le hsf1) bu1z
    rw [hx31, hη]; linarith
  have k32 : |x32| ≤ η := by
    have := ab_mul ((abs_neg sf2).trans_le hsf2) bu2z
    rw [hx32, hη]; linarith
  have hpos8 : (0:ℝ) ≤ 8 * A ^ 2 * sb := by positivity
  have hW8 := mul_le_mul_of_nonneg_left hWA hpos8
  have bM : |-(cps + 1) * (4 * A ^ 2 * sb) * W| ≤ 16 * A ^ 4 * sb := by
    have h1 : |-(cps + 1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have := ab3 h1 (le_of_eq (abs_of_pos (by positivity : (0:ℝ) < 4 * A ^ 2 * sb))) aW
    linarith
  have bM' : |(1 + cps) * (4 * A ^ 2 * sb) * W| ≤ 16 * A ^ 4 * sb := by
    have h1 : |1 + cps| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have := ab3 h1 (le_of_eq (abs_of_pos (by positivity : (0:ℝ) < 4 * A ^ 2 * sb))) aW
    linarith
  have aVV : |V| ≤ 1 := by rw [abs_of_pos hV0]; exact hV1
  have aR : |r| ≤ 4 := by rw [abs_of_nonneg hr0]; exact hr4
  have aSB : |sb| ≤ sb := le_of_eq (abs_of_pos (by linarith))
  have hsbA : sb ≤ A ^ 4 * sb := le_mul_of_one_le_left hsb0' (by linarith)
  have k13 : |x13| ≤ Q := by
    have hR := ab_mul (ab_add (ab_add (ab_mul hcf1 bu11) (ab_mul hsf1 aSB)) (ab_mul hcf2 bu21)) aVV
    have := ab_mul aR (ab_add bM hR)
    rw [hx13, hQ]; linarith
  have k23 : |x23| ≤ Q := by
    have hR := ab_mul (ab_add (ab_add (ab_mul hcf1 bu12) (ab_mul hcf2 bu22)) (ab_mul hsf2 aSB)) aVV
    have := ab_mul aR (ab_add bM' hR)
    rw [hx23, hQ]; linarith
  have k33 : |x33 - 4 * D| ≤ 3 * η := by
    rw [hx33, show 4 * D + r * (-cβ * (1 - 1) * (4 * A ^ 2 * sb) * W + ((cf1 - 1) * u1z + (cf2 - 1) * u2z) * V)
        - 4 * D = r * (((cf1 - 1) * u1z + (cf2 - 1) * u2z) * V) by ring]
    have := ab_mul aR (ab_mul (ab_add (ab_mul hcf1 bu1z) (ab_mul hcf2 bu2z)) aVV)
    rw [hη]; linarith
  have hηs1 : η ≤ 1 / 100 := by rw [hη]; linarith
  have hQη : Q * η ≤ sb / 10 := by
    rw [hQ, hη, show 68 * A ^ 4 * sb * (11 * (σ * A ^ 4)) = 748 * (σ * A ^ 8 * sb) by ring]
    have := mul_le_mul_of_nonneg_right hσ hsb0'
    linarith
  have hdet := det_lb sb D η Q x11 x12 x13 x21 x22 x23 x31 x32 x33 hsb hD hηs hηs1 hQη k11 k22 k12 k21 k31 k32
    k13 k23 k33
  obtain ⟨Xd, hXd⟩ : ∃ X : ℝ, X = x11 * (x22 * x33 - x23 * x32) - x12 * (x21 * x33 - x23 * x31) +
      x13 * (x21 * x32 - x22 * x31) := ⟨_, rfl⟩
  rw [← hXd] at hdet ⊢
  have hX0 : 0 < Xd := lt_of_lt_of_le (by positivity) hdet
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (1 / (4 * A ^ 2 * sb)) ^ 2 * sps), abs_of_pos hX0]
  have hb : 1 / (16 * A ^ 6) ≤ (1 / (4 * A ^ 2 * sb)) ^ 2 * (D / (2 * A ^ 2)) * (2 * sb ^ 2 * D) := by
    rw [show (1 / (4 * A ^ 2 * sb)) ^ 2 * (D / (2 * A ^ 2)) * (2 * sb ^ 2 * D) = D ^ 2 / (16 * A ^ 6) by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hD) (by positivity)
  refine hb.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hspsD (by positivity)) hdet (by positivity) (by positivity)

end KDet

namespace KDet

lemma geom (s1 c1 s2 c2 A D : ℝ) (hA : 2 ≤ A) (hs1 : 0 ≤ s1) (hs1h : s1 ≤ 1 / 2) (hc1 : 0 ≤ c1)
    (hc2 : 0 ≤ c2) (hsc1 : s1 ^ 2 + c1 ^ 2 = 1) (hsc2 : s2 ^ 2 + c2 ^ 2 = 1) (hD12 : s2 - s1 = D / A ^ 2)
    (hD : 1 ≤ D) :
    0 ≤ c2 * c1 + s2 * s1 ∧ c2 * c1 + s2 * s1 ≤ 1 ∧ 1 - (c2 * c1 + s2 * s1) ≤ s2 * c1 - c2 * s1 ∧
      D / (2 * A ^ 2) ≤ s2 * c1 - c2 * s1 := by
  have hA2 : 0 < A ^ 2 := by positivity
  have hDA : 0 < D / A ^ 2 := by positivity
  have hs12 : s1 ≤ s2 := by linarith
  have hs2 : 0 ≤ s2 := by linarith
  have hc1h : 1 / 2 ≤ c1 := by nlinarith
  have hss : s1 ^ 2 ≤ s2 ^ 2 := pow_le_pow_left₀ hs1 hs12 2
  have hc21 : c2 ≤ c1 := by nlinarith
  have hspsD : D / (2 * A ^ 2) ≤ s2 * c1 - c2 * s1 := by
    have h1 : c2 * s1 ≤ c1 * s1 := mul_le_mul_of_nonneg_right hc21 hs1
    have h2 : (1 / 2) * (D / A ^ 2) ≤ c1 * (s2 - s1) := by
      rw [hD12]; exact mul_le_mul_of_nonneg_right hc1h hDA.le
    have h3 : D / (2 * A ^ 2) = (1 / 2) * (D / A ^ 2) := by field_simp
    nlinarith
  have hcps0 : 0 ≤ c2 * c1 + s2 * s1 := by positivity
  have hid : (c2 * c1 + s2 * s1) ^ 2 + (s2 * c1 - c2 * s1) ^ 2 = 1 := by
    linear_combination (s1 ^ 2 + c1 ^ 2) * hsc2 + hsc1
  have hsps0 : 0 < s2 * c1 - c2 * s1 := lt_of_lt_of_le (by positivity) hspsD
  have hsps1 : s2 * c1 - c2 * s1 ≤ 1 := by nlinarith
  have hcps1 : c2 * c1 + s2 * s1 ≤ 1 := by nlinarith
  refine ⟨hcps0, hcps1, ?_, hspsD⟩
  nlinarith [mul_le_mul_of_nonneg_left hcps1 hcps0, mul_le_mul_of_nonneg_left hsps1 hsps0.le]

theorem final (sb sβ cβ s1 c1 s2 c2 cf1 sf1 cf2 sf2 B e D r t δ A σ : ℝ)
    (hsb : 1 ≤ sb) (hA : 2 ≤ A) (hcβ : |cβ| ≤ 1) (hsβ : sβ = 1 / (4 * A ^ 2 * sb)) (hB : B = sb ^ 2)
    (hs1 : 0 ≤ s1) (hs1h : s1 ≤ 1 / 2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hsc1 : s1 ^ 2 + c1 ^ 2 = 1) (hsc2 : s2 ^ 2 + c2 ^ 2 = 1) (hD12 : s2 - s1 = D / A ^ 2) (hD : 1 ≤ D)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (hsf1 : |sf1| ≤ σ) (hsf2 : |sf2| ≤ σ) (hcf1 : |cf1 - 1| ≤ σ) (hcf2 : |cf2 - 1| ≤ σ)
    (hσ0 : 0 ≤ σ) (hσ : σ * A ^ 8 ≤ 1 / 10000) :
    let T := 4 * D
    let sps := s2 * c1 - c2 * s1
    let cps := c2 * c1 + s2 * s1
    let q1 := fun X Y Z : ℝ => sβ * (s1 * X + c1 * Y) + cβ * Z
    let q2 := fun X Y Z : ℝ => sβ * (s2 * X + c2 * Y) + cβ * Z - cβ * T
    let m1 := fun X Y : ℝ => c1 * X - s1 * Y
    let m2 := fun X Y : ℝ => c2 * X - s2 * Y
    let U1 := fun X Y Z : ℝ =>
      (cps * (q1 X Y Z * (B - 1) / sb) - q2 X Y Z * (B * e - 1) / sb) / sps + m1 X Y / sb
    let U2 := fun X Y Z : ℝ =>
      (q1 X Y Z * (B * e - 1) / sb - cps * (q2 X Y Z * (B - 1) / sb)) / sps + m2 X Y / sb
    let res1 := fun X Y Z : ℝ => cf1 * sb * q1 X Y Z - sf1 * U1 X Y Z
    let res2 := fun X Y Z : ℝ => cf2 * sb * q2 X Y Z - sf2 * U2 X Y Z + t * δ + sb * cβ * T
    let res4 := fun X Y Z : ℝ => 4 * D * (Z - T / 2) + r * ((m1 X Y + m2 X Y) +
      ((cf1 - 1) * U1 X Y Z + sf1 * sb * q1 X Y Z + (cf2 - 1) * U2 X Y Z + sf2 * sb * q2 X Y Z) / sb)
    let det3 := fun a b c d e f g h i : ℝ => a * (e * i - f * h) - d * (b * i - c * h) + g * (b * f - c * e)
    let m00 := res1 1 0 0 - res1 0 0 0
    let m01 := res2 1 0 0 - res2 0 0 0
    let m02 := res4 1 0 0 - res4 0 0 0
    let m10 := res1 0 1 0 - res1 0 0 0
    let m11 := res2 0 1 0 - res2 0 0 0
    let m12 := res4 0 1 0 - res4 0 0 0
    let m20 := res1 0 0 1 - res1 0 0 0
    let m21 := res2 0 0 1 - res2 0 0 0
    let m22 := res4 0 0 1 - res4 0 0 0
    let DET := det3 m00 m01 m02 m10 m11 m12 m20 m21 m22
    1 / (16 * A ^ 6) ≤ |DET| := by
  subst hsβ hB
  obtain ⟨hcps0, hcps1, hcs, hspsD⟩ := geom s1 c1 s2 c2 A D hA hs1 hs1h hc1 hc2 hsc1 hsc2 hD12 hD
  have hsps : s2 * c1 - c2 * s1 ≠ 0 := (lt_of_lt_of_le (by positivity) hspsD).ne'
  obtain ⟨x11, x12, x13, x21, x22, x23, x31, x32, x33, hDET, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
    core sb cβ s1 c1 s2 c2 cf1 sf1 cf2 sf2 e D r t δ A (by positivity) (by positivity) hsps
  intro T sps cps q1 q2 m1 m2 U1 U2 res1 res2 res4 det3 m00 m01 m02 m10 m11 m12 m20 m21 m22 DET
  rw [show DET = _ from hDET]
  have n1 : c1 ^ 2 + s1 ^ 2 = 1 := by linarith
  have n2 : c2 ^ 2 + s2 ^ 2 = 1 := by linarith
  simp only [n1, n2] at h12 h13 h21 h23 h31 h32 h33
  exact bnd sb A cβ (c2 * c1 + s2 * s1) (s2 * c1 - c2 * s1) e r cf1 sf1 cf2 sf2 D σ (1 / (s2 * c1 - c2 * s1))
    (1 / sb) x11 x12 x13 x21 x22 x23 x31 x32 x33 hsb hA hcβ hcps0 hcps1 hcs hspsD hD he0 he1 hr0 hr4 hsf1 hsf2 hcf1 hcf2
    hσ0 hσ rfl rfl h11 h12 h13 h21 h22 h23 h31 h32 h33

lemma sin_theta (p : Parameters) (i : Fin p.a) :
    Real.sin (p.theta i) = ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := by
  have ha : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have hi : ((i.val : ℝ) + 1) ≤ p.a := by exact_mod_cast i.isLt
  have hle : ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  unfold Parameters.theta
  exact Real.sin_arcsin (by have : (0 : ℝ) ≤ ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := by positivity
                            linarith) hle

lemma ang (p : Parameters) (s : Fin p.t) : |2 * stateValue p s * p.alpha| ≤ 1 / (p.N : ℝ) ^ 10 := by
  have ht := p.t_ge
  have hs : (s.val : ℝ) + 1 ≤ p.t := by exact_mod_cast s.isLt
  have hs0 : (0 : ℝ) ≤ s.val := Nat.cast_nonneg _
  have hα := A24.alpha_le p
  obtain ⟨hα0, -⟩ := A24.alpha_bounds p
  have hl0 : (0 : ℝ) < p.lam := by
    have : 1 ≤ p.lam := by show 1 ≤ p.N ^ 12 - p.t + 1; omega
    exact_mod_cast this
  have hN : (0 : ℝ) < p.N := by linarith [A24.NR p]
  have h' : ((p.t - 1 : ℕ) : ℝ) * (p.N : ℝ) ^ 10 ≤ p.lam := by exact_mod_cast A24.lam_ge p
  rw [Nat.cast_sub (by omega)] at h'
  push_cast at h'
  have hsv : |2 * stateValue p s| ≤ (p.t : ℝ) - 1 := by
    unfold stateValue; rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hα0]
  calc |2 * stateValue p s| * p.alpha ≤ ((p.t : ℝ) - 1) * (1 / (p.lam : ℝ)) :=
        mul_le_mul hsv hα hα0.le (by have : (3 : ℝ) ≤ p.t := by exact_mod_cast ht
                                     linarith)
    _ ≤ 1 / (p.N : ℝ) ^ 10 := by
        rw [mul_one_div, div_le_div_iff₀ hl0 (by positivity)]; linarith

lemma sc_bound (x σ : ℝ) (hx : |x| ≤ σ) (hσ : σ ≤ 1) : |Real.sin x| ≤ σ ∧ |Real.cos x - 1| ≤ σ := by
  refine ⟨Real.abs_sin_le_abs.trans hx, ?_⟩
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one x
  have hx1 : |x| ≤ 1 := hx.trans hσ
  have h3 : x ^ 2 ≤ |x| := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [abs_le]; constructor <;> nlinarith [abs_nonneg x]

set_option maxHeartbeats 2000000 in
theorem key_det_lower_pf (p : Parameters) (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) :
    let δ := p.delta
    let sb := Real.sqrt p.b
    let sβ := Real.sin p.beta
    let cβ := Real.cos p.beta
    let s1 := Real.sin (p.theta v.1.1.1.1)
    let c1 := Real.cos (p.theta v.1.1.1.1)
    let s2 := Real.sin (p.theta v.1.2.1.1)
    let c2 := Real.cos (p.theta v.1.2.1.1)
    let cf1 := Real.cos (2 * stateValue p v.1.1.2 * p.alpha)
    let sf1 := Real.sin (2 * stateValue p v.1.1.2 * p.alpha)
    let cf2 := Real.cos (2 * stateValue p v.1.2.2 * p.alpha)
    let sf2 := Real.sin (2 * stateValue p v.1.2.2 * p.alpha)
    let B : ℝ := p.b
    let e : ℝ := if v.1.1.1.2 = v.1.2.1.2 then 1 else 0
    let D : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
    let T := 4 * D
    let sps := s2 * c1 - c2 * s1
    let cps := c2 * c1 + s2 * s1
    let q1 := fun X Y Z : ℝ => sβ * (s1 * X + c1 * Y) + cβ * Z
    let q2 := fun X Y Z : ℝ => sβ * (s2 * X + c2 * Y) + cβ * Z - cβ * T
    let m1 := fun X Y : ℝ => c1 * X - s1 * Y
    let m2 := fun X Y : ℝ => c2 * X - s2 * Y
    let U1 := fun X Y Z : ℝ =>
      (cps * (q1 X Y Z * (B - 1) / sb) - q2 X Y Z * (B * e - 1) / sb) / sps + m1 X Y / sb
    let U2 := fun X Y Z : ℝ =>
      (q1 X Y Z * (B * e - 1) / sb - cps * (q2 X Y Z * (B - 1) / sb)) / sps + m2 X Y / sb
    let res1 := fun X Y Z : ℝ => cf1 * sb * q1 X Y Z - sf1 * U1 X Y Z
    let res2 := fun X Y Z : ℝ => cf2 * sb * q2 X Y Z - sf2 * U2 X Y Z + (p.t : ℝ) * δ + sb * cβ * T
    let res4 := fun X Y Z : ℝ => 4 * D * (Z - T / 2) + p.r * ((m1 X Y + m2 X Y) +
      ((cf1 - 1) * U1 X Y Z + sf1 * sb * q1 X Y Z + (cf2 - 1) * U2 X Y Z + sf2 * sb * q2 X Y Z) / sb)
    let det3 := fun a b c d e f g h i : ℝ => a * (e * i - f * h) - d * (b * i - c * h) + g * (b * f - c * e)
    let m00 := res1 1 0 0 - res1 0 0 0
    let m01 := res2 1 0 0 - res2 0 0 0
    let m02 := res4 1 0 0 - res4 0 0 0
    let m10 := res1 0 1 0 - res1 0 0 0
    let m11 := res2 0 1 0 - res2 0 0 0
    let m12 := res4 0 1 0 - res4 0 0 0
    let m20 := res1 0 0 1 - res1 0 0 0
    let m21 := res2 0 0 1 - res2 0 0 0
    let m22 := res4 0 0 1 - res4 0 0 0
    let DET := det3 m00 m01 m02 m10 m11 m12 m20 m21 m22
    1 / (16 * (p.a : ℝ) ^ 6) ≤ |DET| := by
  intro δ sb sβ cβ s1 c1 s2 c2 cf1 sf1 cf2 sf2 B e D
  have hi := Fin.lt_def.mp hlt
  have hi2 := v.1.2.1.1.isLt
  have ha2 : 2 ≤ p.a := by omega
  have hA : (2 : ℝ) ≤ p.a := by exact_mod_cast ha2
  have hN := A24.NR p
  obtain ⟨hsb1, hsbN⟩ := A24.sqrtb_bounds p
  have hb0 : (0 : ℝ) ≤ p.b := Nat.cast_nonneg _
  obtain ⟨hβ0, hβ1⟩ := A24.beta_arg p
  have hsβ : sβ = 1 / (4 * (p.a : ℝ) ^ 2 * sb) := by
    show Real.sin (Real.arcsin _) = _
    exact Real.sin_arcsin (by linarith) hβ1
  have hB : B = sb ^ 2 := (Real.sq_sqrt hb0).symm
  have hs1v : s1 = ((v.1.1.1.1.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := sin_theta p _
  have hs2v : s2 = ((v.1.2.1.1.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := sin_theta p _
  have hA2 : (0 : ℝ) < (p.a : ℝ) ^ 2 := by positivity
  have hi1R : (v.1.1.1.1.val : ℝ) + 1 + 1 ≤ p.a := by
    have : v.1.1.1.1.val + 1 + 1 ≤ p.a := by omega
    exact_mod_cast this
  have hs1 : 0 ≤ s1 := by rw [hs1v]; positivity
  have hs1h : s1 ≤ 1 / 2 := by
    rw [hs1v, div_le_iff₀ hA2]; nlinarith
  have hc1 : 0 ≤ c1 := Real.cos_arcsin_nonneg _
  have hc2 : 0 ≤ c2 := Real.cos_arcsin_nonneg _
  have hsc1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsc2 : s2 ^ 2 + c2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hD12 : s2 - s1 = D / (p.a : ℝ) ^ 2 := by
    rw [hs1v, hs2v]; show _ = ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) / _; field_simp; ring
  have hD : 1 ≤ D := by
    show (1 : ℝ) ≤ (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
    have : v.1.1.1.1.val + 1 ≤ v.1.2.1.1.val := hi
    have : ((v.1.1.1.1.val + 1 : ℕ) : ℝ) ≤ v.1.2.1.1.val := by exact_mod_cast this
    push_cast at this; linarith
  have he0 : 0 ≤ e := by show (0 : ℝ) ≤ if _ then 1 else 0; split_ifs <;> norm_num
  have he1 : e ≤ 1 := by show (if _ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num
  obtain ⟨hsa1, -⟩ := A24.sin_alpha_bounds p
  have hN12 : (0 : ℝ) < (p.N : ℝ) ^ 12 := by positivity
  have hu : 1 / 4 ≤ Real.sqrt p.b * (p.N : ℝ) ^ 12 * Real.sin p.alpha := by
    have h1 : (p.N : ℝ) ^ 12 * (1 / (4 * (p.N : ℝ) ^ 12)) = 1 / 4 := by field_simp
    have h2 : (p.N : ℝ) ^ 12 * (1 / (4 * (p.N : ℝ) ^ 12)) ≤ (p.N : ℝ) ^ 12 * Real.sin p.alpha :=
      mul_le_mul_of_nonneg_left hsa1 hN12.le
    have h3 : (p.N : ℝ) ^ 12 * Real.sin p.alpha ≤ Real.sqrt p.b * (p.N : ℝ) ^ 12 * Real.sin p.alpha := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by linarith) hsb1
    linarith
  have hr0 : 0 ≤ p.r := by
    unfold Parameters.r; exact div_nonneg zero_le_one (by linarith)
  have hr4 : p.r ≤ 4 := by
    unfold Parameters.r; rw [div_le_iff₀ (by linarith)]; linarith
  have hσ1 : 1 / (p.N : ℝ) ^ 10 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  obtain ⟨hsf1, hcf1⟩ := sc_bound _ _ (ang p v.1.1.2) hσ1
  obtain ⟨hsf2, hcf2⟩ := sc_bound _ _ (ang p v.1.2.2) hσ1
  have hσ : 1 / (p.N : ℝ) ^ 10 * (p.a : ℝ) ^ 8 ≤ 1 / 10000 := by
    have h3a : 3 * p.a ≤ p.N := by
      have : 3 * p.a ≤ p.a * p.b * 3 := by
        have := p.b_pos; nlinarith
      exact this.trans (Nat.mul_le_mul_left _ p.t_ge)
    have h3aR : 3 * (p.a : ℝ) ≤ p.N := by exact_mod_cast h3a
    have h8 : (3 * (p.a : ℝ)) ^ 8 ≤ (p.N : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h3aR 8
    have hN2 : (36 : ℝ) ≤ (p.N : ℝ) ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (p.N : ℝ) ^ 10 = (p.N : ℝ) ^ 8 * (p.N : ℝ) ^ 2 := by ring
    rw [this]
    have h9 : (3 * (p.a : ℝ)) ^ 8 = 6561 * (p.a : ℝ) ^ 8 := by ring
    have hp8 : (0 : ℝ) ≤ (p.a : ℝ) ^ 8 := by positivity
    nlinarith [mul_le_mul h8 hN2 (by norm_num) (by positivity)]
  exact final sb sβ cβ s1 c1 s2 c2 cf1 sf1 cf2 sf2 B e D p.r (p.t : ℝ) δ (p.a : ℝ) (1 / (p.N : ℝ) ^ 10)
    hsb1 hA (Real.abs_cos_le_one _) hsβ hB hs1 hs1h hc1 hc2 hsc1 hsc2 hD12 hD he0 he1 hr0 hr4
    hsf1 hsf2 hcf1 hcf2 (by positivity) hσ

end KDet

theorem solution (p : Parameters) (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) :
    let δ := p.delta
    let sb := Real.sqrt p.b
    let sβ := Real.sin p.beta
    let cβ := Real.cos p.beta
    let s1 := Real.sin (p.theta v.1.1.1.1)
    let c1 := Real.cos (p.theta v.1.1.1.1)
    let s2 := Real.sin (p.theta v.1.2.1.1)
    let c2 := Real.cos (p.theta v.1.2.1.1)
    let cf1 := Real.cos (2 * stateValue p v.1.1.2 * p.alpha)
    let sf1 := Real.sin (2 * stateValue p v.1.1.2 * p.alpha)
    let cf2 := Real.cos (2 * stateValue p v.1.2.2 * p.alpha)
    let sf2 := Real.sin (2 * stateValue p v.1.2.2 * p.alpha)
    let B : ℝ := p.b
    let e : ℝ := if v.1.1.1.2 = v.1.2.1.2 then 1 else 0
    let D : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
    let T := 4 * D
    let sps := s2 * c1 - c2 * s1
    let cps := c2 * c1 + s2 * s1
    let q1 := fun X Y Z : ℝ => sβ * (s1 * X + c1 * Y) + cβ * Z
    let q2 := fun X Y Z : ℝ => sβ * (s2 * X + c2 * Y) + cβ * Z - cβ * T
    let m1 := fun X Y : ℝ => c1 * X - s1 * Y
    let m2 := fun X Y : ℝ => c2 * X - s2 * Y
    let U1 := fun X Y Z : ℝ =>
      (cps * (q1 X Y Z * (B - 1) / sb) - q2 X Y Z * (B * e - 1) / sb) / sps + m1 X Y / sb
    let U2 := fun X Y Z : ℝ =>
      (q1 X Y Z * (B * e - 1) / sb - cps * (q2 X Y Z * (B - 1) / sb)) / sps + m2 X Y / sb
    let res1 := fun X Y Z : ℝ => cf1 * sb * q1 X Y Z - sf1 * U1 X Y Z
    let res2 := fun X Y Z : ℝ => cf2 * sb * q2 X Y Z - sf2 * U2 X Y Z + (p.t : ℝ) * δ + sb * cβ * T
    let res4 := fun X Y Z : ℝ => 4 * D * (Z - T / 2) + p.r * ((m1 X Y + m2 X Y) +
      ((cf1 - 1) * U1 X Y Z + sf1 * sb * q1 X Y Z + (cf2 - 1) * U2 X Y Z + sf2 * sb * q2 X Y Z) / sb)
    let det3 := fun a b c d e f g h i : ℝ => a * (e * i - f * h) - d * (b * i - c * h) + g * (b * f - c * e)
    let m00 := res1 1 0 0 - res1 0 0 0
    let m01 := res2 1 0 0 - res2 0 0 0
    let m02 := res4 1 0 0 - res4 0 0 0
    let m10 := res1 0 1 0 - res1 0 0 0
    let m11 := res2 0 1 0 - res2 0 0 0
    let m12 := res4 0 1 0 - res4 0 0 0
    let m20 := res1 0 0 1 - res1 0 0 0
    let m21 := res2 0 0 1 - res2 0 0 0
    let m22 := res4 0 0 1 - res4 0 0 0
    let DET := det3 m00 m01 m02 m10 m11 m12 m20 m21 m22
    1 / (16 * (p.a : ℝ) ^ 6) ≤ |DET| := by
  exact KDet.key_det_lower_pf p v hlt
