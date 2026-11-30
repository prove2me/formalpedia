-- Prove2me | solution 1 for EllipsoidGLS.Rounded.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:20:15.114775+00:00
-- url     : https://prove2.me/submissions/40909f77-6b83-47d8-8c51-a39f289de462

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run
import Theorems.hex_27.hex_cc.Thm_EllipsoidGLS_Rounded_lemma_2_1
import Theorems.hex_42.hex_18.Thm_EllipsoidGLS_Rounded_inv_Astar
import Theorems.hex_ad.hex_61.Thm_EllipsoidGLS_Rounded_mem_ellipsoid_iff_forall

open Matrix EllipsoidGLS.Rounded

namespace L23Aux


lemma symm_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (u z : Fin n → ℝ) :
    (A *ᵥ u) ⬝ᵥ z = u ⬝ᵥ (A *ᵥ z) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma posdef_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) : Aᵀ = A := by
  have := hA.1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  exact this

lemma posdef_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ A *ᵥ v := by
  have := hA.posSemidef.dotProduct_mulVec_nonneg v
  simpa using this

/-- Cauchy–Schwarz for a symmetric positive semidefinite form. -/
lemma cs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hBt : Bᵀ = B)
    (hB : ∀ v, 0 ≤ v ⬝ᵥ B *ᵥ v) (u w : Fin n → ℝ) :
    (u ⬝ᵥ B *ᵥ w) ^ 2 ≤ (u ⬝ᵥ B *ᵥ u) * (w ⬝ᵥ B *ᵥ w) := by
  have hsw : w ⬝ᵥ B *ᵥ u = u ⬝ᵥ B *ᵥ w := by
    rw [← symm_dot B hBt, dotProduct_comm]
  have key : ∀ x : ℝ, 0 ≤ (w ⬝ᵥ B *ᵥ w) * (x * x) + (2 * (u ⬝ᵥ B *ᵥ w)) * x +
      (u ⬝ᵥ B *ᵥ u) := by
    intro x
    have h := hB (u + x • w)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h
    rw [hsw] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

lemma vecMulVec_mulVec' {n : ℕ} (a b u : Fin n → ℝ) :
    vecMulVec a b *ᵥ u = (b ⬝ᵥ u) • a := by
  ext i
  simp [vecMulVec, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

lemma inv_mulVec_cancel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (w : Fin n → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ w) = w := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit), one_mulVec]

lemma inv_mulVec_cancel' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (w : Fin n → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ w) = w := by
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hA.isUnit), one_mulVec]

lemma inv_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) : A⁻¹ᵀ = A⁻¹ := by
  rw [transpose_nonsing_inv, posdef_transpose A hA]

/-- Rounding of a quadratic form. -/
lemma round_form {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ i j, |B i j - C i j| ≤ η) (v : Fin n → ℝ) :
    v ⬝ᵥ C *ᵥ v - n * η * (v ⬝ᵥ v) ≤ v ⬝ᵥ B *ᵥ v := by
  have hdiff : v ⬝ᵥ C *ᵥ v - v ⬝ᵥ B *ᵥ v = ∑ i, ∑ j, v i * (C i j - B i j) * v j := by
    simp only [dotProduct, mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hb : ∑ i, ∑ j, v i * (C i j - B i j) * v j ≤ ∑ i, ∑ j, η * (|v i| * |v j|) := by
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    have h1 : |C i j - B i j| ≤ η := by rw [abs_sub_comm]; exact h i j
    have h2 : v i * (C i j - B i j) * v j ≤ |v i * (C i j - B i j) * v j| := le_abs_self _
    rw [abs_mul, abs_mul] at h2
    have h3 : |v i| * |C i j - B i j| * |v j| ≤ |v i| * η * |v j| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith
  have hs : ∑ i, ∑ j, η * (|v i| * |v j|) = η * (∑ i, |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  have hcs : (∑ i, |v i|) ^ 2 ≤ n * (v ⬝ᵥ v) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
    simpa [dotProduct, sq] using this
  have := mul_le_mul_of_nonneg_left hcs hη
  nlinarith [hdiff, hb, hs, this]

/-- Rounding of a vector. -/
lemma round_vec {n : ℕ} (e : Fin n → ℝ) (η : ℝ) (h : ∀ i, |e i| ≤ η) (v : Fin n → ℝ) :
    (v ⬝ᵥ e) ^ 2 ≤ n * η ^ 2 * (v ⬝ᵥ v) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) v e
  have h2 : ∑ i, e i ^ 2 ≤ ∑ _i : Fin n, η ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    have := h i
    have h0 : 0 ≤ |e i| := abs_nonneg _
    rw [← sq_abs]; nlinarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hvv : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp [dotProduct, sq]
  have hve : v ⬝ᵥ e = ∑ i, v i * e i := rfl
  rw [hvv, hve]
  calc (∑ i, v i * e i) ^ 2 ≤ (∑ i, v i ^ 2) * ∑ i, e i ^ 2 := h1
    _ ≤ (∑ i, v i ^ 2) * (n * η ^ 2) := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring



lemma real_mu (n S t τ : ℝ) (hn : 2 ≤ n) (hS : S ≤ 1) (ht2 : t ^ 2 ≤ S) (htτ : -τ ≤ t)
    (hτ : 0 ≤ τ) (hτn : 1200 * n * τ ≤ 1) :
    (2 * n ^ 2 / (2 * n ^ 2 + 3)) *
      (S - 2 * (1 / (n + 1)) * t + (1 / (n + 1)) ^ 2 + (2 / (n - 1)) * (t - 1 / (n + 1)) ^ 2)
      ≤ 1 - 1 / (20 * n ^ 2) := by
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n + 1 := by linarith
  have hn3 : 0 < n ^ 2 - 1 := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have hτ1 : τ ≤ 1 := by nlinarith
  have htt : t * (t - 1) ≤ 2 * τ := by
    rcases le_or_gt 0 t with h | h
    · nlinarith
    · nlinarith
  have hid : S - 2 * (1 / (n + 1)) * t + (1 / (n + 1)) ^ 2 + (2 / (n - 1)) * (t - 1 / (n + 1)) ^ 2
      = S + 2 * (t * (t - 1)) / (n - 1) + 1 / (n ^ 2 - 1) := by
    field_simp
    ring
  have hE : S - 2 * (1 / (n + 1)) * t + (1 / (n + 1)) ^ 2 + (2 / (n - 1)) * (t - 1 / (n + 1)) ^ 2
      ≤ n ^ 2 / (n ^ 2 - 1) + 1 / (300 * n * (n - 1)) := by
    rw [hid]
    have h1 : 2 * (t * (t - 1)) / (n - 1) ≤ 1 / (300 * n * (n - 1)) := by
      rw [div_le_div_iff₀ hn1 (by positivity)]
      have h0 : (0:ℝ) ≤ 300 * n * (n - 1) := by positivity
      have := mul_le_mul_of_nonneg_right htt h0
      have h5 := mul_le_mul_of_nonneg_right hτn hn1.le
      nlinarith
    have h2 : n ^ 2 / (n ^ 2 - 1) = 1 + 1 / (n ^ 2 - 1) := by field_simp; ring
    linarith
  have hκ : 0 ≤ 2 * n ^ 2 / (2 * n ^ 2 + 3) := by positivity
  calc _ ≤ (2 * n ^ 2 / (2 * n ^ 2 + 3)) * (n ^ 2 / (n ^ 2 - 1) + 1 / (300 * n * (n - 1))) :=
        mul_le_mul_of_nonneg_left hE hκ
    _ = (600 * n ^ 4 + 2 * n ^ 2 + 2 * n) / (300 * (2 * n ^ 2 + 3) * (n ^ 2 - 1)) := by
        field_simp; ring
    _ ≤ (20 * n ^ 2 - 1) / (20 * n ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 4 ≤ n ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ n ^ 2),
          mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ n ^ 3)]
    _ = 1 - 1 / (20 * n ^ 2) := by field_simp

lemma real_final (n m μ0 Q P η α β : ℝ) (hn : 2 ≤ n) (hm : 0 < m) (hP : 0 ≤ P)
    (hQ : m * P / 3 ≤ Q) (hμ : μ0 ≤ 1 - 1 / (20 * n ^ 2)) (hα : α ^ 2 ≤ μ0 * Q)
    (hβ : β ^ 2 ≤ n * η ^ 2 * P) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hηm : 10 ^ 4 * n ^ 5 * η ≤ m) :
    (α + β) ^ 2 ≤ Q - n * η * P := by
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (40 * n ^ 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθn : θ * (40 * n ^ 2) = 1 := by rw [hθ]; field_simp
  -- 2αβ ≤ θ α² + β²/θ
  have hab : (α + β) ^ 2 ≤ (1 + θ) * α ^ 2 + (1 + 40 * n ^ 2) * β ^ 2 := by
    have : 0 ≤ (θ * α - β) ^ 2 * (40 * n ^ 2) := by positivity
    nlinarith [this]
  have h1 : (1 + θ) * α ^ 2 ≤ (1 - θ) * Q := by
    have h2 : (1 + θ) * α ^ 2 ≤ (1 + θ) * (μ0 * Q) := mul_le_mul_of_nonneg_left hα (by linarith)
    have h3 : μ0 * Q ≤ (1 - 2 * θ) * Q := by
      apply mul_le_mul_of_nonneg_right _ hQ0
      have : 1 / (20 * n ^ 2) = 2 * θ := by rw [hθ]; field_simp; ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 1 + θ), sq_nonneg θ]
  have hn5 : 0 < n := by linarith
  have h4 : (1 + 40 * n ^ 2) * β ^ 2 + n * η * P ≤ θ * Q := by
    have hb : (1 + 40 * n ^ 2) * β ^ 2 ≤ (1 + 40 * n ^ 2) * (n * η ^ 2 * P) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have h5 : (1 + 40 * n ^ 2) * (n * η ^ 2 * P) + n * η * P ≤ 42 * n ^ 3 * η * P := by
      have : (1 + 40 * n ^ 2) * (n * η ^ 2 * P) ≤ (41 * n ^ 2) * (n * η * P) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hn5.le) hP
      have h9 : n * η * P ≤ n ^ 2 * (n * η * P) := le_mul_of_one_le_left (by positivity) hn2
      have e1 : 41 * n ^ 2 * (n * η * P) + n ^ 2 * (n * η * P) = 42 * n ^ 3 * η * P := by ring
      linarith
    have h6 : 42 * n ^ 3 * η * P * (120 * n ^ 2) ≤ m * P := by
      have : 42 * n ^ 3 * η * (120 * n ^ 2) ≤ m := by nlinarith
      nlinarith
    have h7 : m * P / 3 * θ ≤ Q * θ := mul_le_mul_of_nonneg_right hQ hθ0.le
    have h8 : 42 * n ^ 3 * η * P ≤ m * P / 3 * θ := by
      have : m * P / 3 * θ * (120 * n ^ 2) = m * P := by
        have : θ * (120 * n ^ 2) = 3 := by nlinarith
        calc m * P / 3 * θ * (120 * n ^ 2) = m * P / 3 * (θ * (120 * n ^ 2)) := by ring
          _ = m * P := by rw [this]; ring
      have hpos : 0 < 120 * n ^ 2 := by positivity
      nlinarith
    nlinarith
  nlinarith



lemma nat_pow (n N : ℕ) (hn : 2 ≤ n) (hN : 4 * n ^ 2 ≤ N) : 10 ^ 4 * n ^ 5 ≤ 2 ^ (3 * N) := by
  have h1 : n ^ 5 ≤ 2 ^ (5 * n) := by
    rw [pow_mul, show (2:ℕ) ^ 5 = 32 by norm_num]
    have : n ^ 5 ≤ (2 ^ n) ^ 5 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 5
    calc n ^ 5 ≤ (2 ^ n) ^ 5 := this
      _ = 32 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : 10 ^ 4 * n ^ 5 ≤ 2 ^ 14 * 2 ^ (5 * n) := Nat.mul_le_mul (by norm_num) h1
  rw [← pow_add] at h2
  refine h2.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  nlinarith

lemma four_pow (N : ℕ) : (4:ℝ) ^ N = ((2:ℝ) ^ N) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma num_delta (n N k : ℕ) (R : ℝ) (hn : 2 ≤ n) (hR : 1 ≤ R) (hk : k + 1 ≤ N)
    (hTR : 2 * R ≤ (2:ℝ) ^ N) :
    (1200 * (n:ℝ) * itDelta n N R) ^ 2 ≤ R ^ 2 * (4:ℝ) ^ (-(k:ℤ)) := by
  unfold itDelta
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set T : ℝ := (2:ℝ) ^ N with hT
  have hT0 : 0 < T := by positivity
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, four_pow N, ← hT]
  have h4k : 4 * (4:ℝ) ^ k ≤ T ^ 2 := by
    rw [← four_pow N]
    calc 4 * (4:ℝ) ^ k = 4 ^ (k + 1) := by ring
      _ ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hk
  have h4k0 : 0 < (4:ℝ) ^ k := by positivity
  have e : 1200 * (n:ℝ) * (R ^ 2 * (T ^ 2)⁻¹ / (300 * n)) = 4 * R ^ 2 / T ^ 2 := by
    field_simp; ring
  rw [e, div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h4k0]
  have hR2 : 4 * R ^ 2 ≤ T ^ 2 := by nlinarith
  have : (4 * R ^ 2) ^ 2 * 4 ^ k * 4 ≤ R ^ 2 * (T ^ 2) ^ 2 * 4 := by
    have := mul_le_mul_of_nonneg_left h4k (by positivity : (0:ℝ) ≤ 4 * R ^ 2 * 4 * R ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left hR2 (by positivity : (0:ℝ) ≤ 4 * R ^ 2 * T ^ 2)]
  nlinarith

lemma num_eta (n N k : ℕ) (R : ℝ) (hn : 2 ≤ n) (hR : 1 ≤ R) (hk : k ≤ N)
    (hN : 4 * n ^ 2 ≤ N) :
    10 ^ 4 * (n:ℝ) ^ 5 * (2:ℝ) ^ (-((itP N : ℕ) : ℤ)) ≤ R ^ 2 * (4:ℝ) ^ (-(k:ℤ)) := by
  unfold itP
  set T : ℝ := (2:ℝ) ^ N with hT
  have hT0 : 0 < T := by positivity
  have hnat := nat_pow n N hn hN
  have hcast : (10:ℝ) ^ 4 * (n:ℝ) ^ 5 ≤ T ^ 3 := by
    rw [hT, ← pow_mul, mul_comm N 3]; exact_mod_cast hnat
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
  have h5 : (2:ℝ) ^ (5 * N) = T ^ 5 := by rw [hT, ← pow_mul, mul_comm]
  rw [h5]
  have h4k : (4:ℝ) ^ k ≤ T ^ 2 := by
    rw [← four_pow N]; exact pow_le_pow_right₀ (by norm_num) hk
  have h4k0 : 0 < (4:ℝ) ^ k := by positivity
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h4k0]
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  calc 10 ^ 4 * (n:ℝ) ^ 5 * 4 ^ k ≤ T ^ 3 * T ^ 2 :=
        mul_le_mul hcast h4k h4k0.le (by positivity)
    _ = 1 * T ^ 5 := by ring
    _ ≤ R ^ 2 * T ^ 5 := mul_le_mul_of_nonneg_right hR2 (by positivity)

lemma num_N {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R) (hε1 : ε ≤ 1) (N : ℕ) (hN : N = itN n R r ε c) :
    4 * n ^ 2 ≤ N ∧ 2 * R ≤ (2:ℝ) ^ N := by
  obtain ⟨-, -, hr, hrR, -, -⟩ := hK
  set X := 2 * R ^ 2 * euclNorm c / (r * ε) with hX
  have hre : 0 < r * ε := mul_pos hr hε
  have hX2R : 2 * R ≤ X := by
    rw [hX, le_div_iff₀ hre]
    have h1 : r * ε ≤ R := by nlinarith
    have h2 : R ≤ R * euclNorm c := by nlinarith
    nlinarith
  have hlog : Real.log (2 * R) ≤ Real.log X := Real.log_le_log (by linarith) hX2R
  have hlog0 : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
  have hceil : 1 ≤ ⌈Real.log X⌉₊ := Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by linarith)))
  have hNdef : N = 4 * n ^ 2 * ⌈Real.log X⌉₊ := by rw [hN]; rfl
  constructor
  · rw [hNdef]; exact Nat.le_mul_of_pos_right _ hceil
  · have h16 : 16 * ⌈Real.log X⌉₊ ≤ N := by
      have : 16 ≤ 4 * n ^ 2 := by nlinarith
      rw [hNdef]; exact Nat.mul_le_mul_right _ this
    have h16r : (16:ℝ) * ⌈Real.log X⌉₊ ≤ N := by exact_mod_cast h16
    have hle : Real.log X ≤ ⌈Real.log X⌉₊ := Nat.le_ceil _
    have hl2 := Real.log_two_gt_d9
    have : Real.log (2 * R) ≤ Real.log ((2:ℝ) ^ N) := by
      rw [Real.log_pow]
      nlinarith
    exact (Real.log_le_log_iff (by linarith) (by positivity)).1 this


set_option maxHeartbeats 1000000 in
lemma step {n : ℕ} (hn : 2 ≤ n) (A A' : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (hA' : A'.PosDef) (m δ η : ℝ) (hm : 0 < m) (hmA : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (a xk x' y : Fin n → ℝ) (ha : 1 ≤ a ⬝ᵥ a) (hy : y ∈ LinearOptimization.ellipsoid xk A)
    (hδ0 : 0 ≤ δ) (hδ : -δ ≤ a ⬝ᵥ (y - xk)) (hδm : (1200 * (n:ℝ) * δ) ^ 2 ≤ m)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηm : 10 ^ 4 * (n:ℝ) ^ 5 * η ≤ m)
    (hx' : ∀ i, |x' i - xstar xk A a i| ≤ η)
    (hA'r : ∀ i j, |A' i j - Astar A a i j| ≤ η) :
    y ∈ LinearOptimization.ellipsoid x' A' := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hAt := posdef_transpose A hA
  have hpos := posdef_nonneg A hA
  have hqm : m ≤ a ⬝ᵥ A *ᵥ a := by have := hmA a; nlinarith
  set q := a ⬝ᵥ A *ᵥ a with hq
  have hq0 : 0 < q := lt_of_lt_of_le hm hqm
  set sq := Real.sqrt q with hsqdef
  have hsq0 : 0 < sq := Real.sqrt_pos.2 hq0
  have hsq2 : sq * sq = q := Real.mul_self_sqrt hq0.le
  set w := y - xk with hw
  have hS : w ⬝ᵥ A⁻¹ *ᵥ w ≤ 1 := hy
  set S := w ⬝ᵥ A⁻¹ *ᵥ w with hSdef
  set t := (a ⬝ᵥ w) / sq with htdef
  set b := bvec A a with hbdef
  have hb : b = sq⁻¹ • A *ᵥ a := rfl
  have hAib : A⁻¹ *ᵥ b = sq⁻¹ • a := by rw [hb, mulVec_smul, inv_mulVec_cancel' A hA]
  have hbAiw : b ⬝ᵥ A⁻¹ *ᵥ w = t := by
    rw [hb, smul_dotProduct, symm_dot A hAt, inv_mulVec_cancel A hA, smul_eq_mul, htdef,
      div_eq_inv_mul]
  have hwAib : w ⬝ᵥ A⁻¹ *ᵥ b = t := by
    rw [hAib, dotProduct_smul, dotProduct_comm, smul_eq_mul, htdef, div_eq_inv_mul]
  have hAaa : (A *ᵥ a) ⬝ᵥ a = q := by rw [symm_dot A hAt]
  have hbAib : b ⬝ᵥ A⁻¹ *ᵥ b = 1 := by
    rw [hAib, dotProduct_smul, hb, smul_dotProduct, hAaa, smul_eq_mul, smul_eq_mul, ← hsq2]
    field_simp
  have hab : a ⬝ᵥ b = sq := by
    rw [hb, dotProduct_smul, smul_eq_mul, ← hq, ← hsq2]; field_simp
  have haw : a ⬝ᵥ w = sq * t := by rw [htdef]; field_simp
  -- S ≥ t²
  have hSt : t ^ 2 ≤ S := by
    have h := posdef_nonneg A⁻¹ hA.inv (w - t • b)
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hbAiw, hwAib, hbAib] at h
    nlinarith [h]
  -- t ≥ -τ
  set τ := δ / sq with hτdef
  have hτ0 : 0 ≤ τ := div_nonneg hδ0 hsq0.le
  have htτ : -τ ≤ t := by
    rw [hτdef, htdef, ← neg_div]; exact div_le_div_of_nonneg_right hδ hsq0.le
  have hτn : 1200 * (n:ℝ) * τ ≤ 1 := by
    have h1 : 1200 * (n:ℝ) * δ ≤ sq := by
      rw [hsqdef]; apply Real.le_sqrt_of_sq_le; linarith
    rw [hτdef, ← mul_div_assoc, div_le_one hsq0]; exact h1
  -- the exact update
  have ha0 : a ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at ha; linarith
  obtain ⟨hAsPD, hAsinv⟩ := inv_Astar hn A hA a ha0
  set As := Astar A a with hAsdef
  set β : ℝ := 1 / ((n:ℝ) + 1) with hβ
  set u := y - xstar xk A a with hudef
  have hu : u = w - β • b := by
    rw [hudef, hw, xstar]; abel
  have e1 : u ⬝ᵥ A⁻¹ *ᵥ u = S - 2 * β * t + β ^ 2 := by
    rw [hu]
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hbAiw, hwAib, hbAib]
    ring
  have e2 : a ⬝ᵥ u = sq * (t - β) := by
    rw [hu, dotProduct_sub, dotProduct_smul, hab, haw, smul_eq_mul]; ring
  have e3 : u ⬝ᵥ a = sq * (t - β) := by rw [dotProduct_comm, e2]
  set μ0 := u ⬝ᵥ As⁻¹ *ᵥ u with hμ0def
  have hμ0 : μ0 = (2 * (n:ℝ) ^ 2 / (2 * (n:ℝ) ^ 2 + 3)) *
      (S - 2 * β * t + β ^ 2 + (2 / ((n:ℝ) - 1)) * (t - β) ^ 2) := by
    rw [hμ0def, hAsinv, smul_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec',
      dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, e1, e2, e3,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have : (2 / ((n:ℝ) - 1) * q⁻¹) * (sq * (t - β) * (sq * (t - β)))
        = (2 / ((n:ℝ) - 1)) * (t - β) ^ 2 := by
      rw [show sq * (t - β) * (sq * (t - β)) = (sq * sq) * (t - β) ^ 2 by ring, hsq2]
      field_simp
    rw [this]
  have hμ : μ0 ≤ 1 - 1 / (20 * (n:ℝ) ^ 2) := by
    rw [hμ0, hβ]
    have := real_mu n S t τ hnR hS hSt htτ hτ0 hτn
    convert this using 3
  -- Cauchy–Schwarz for A*
  have hAsT := posdef_transpose As hAsPD
  have hcs : ∀ v, (v ⬝ᵥ u) ^ 2 ≤ μ0 * (v ⬝ᵥ As *ᵥ v) := by
    intro v
    have h := cs As hAsT (posdef_nonneg As hAsPD) v (As⁻¹ *ᵥ u)
    rw [inv_mulVec_cancel As hAsPD, symm_dot (As⁻¹) (inv_transpose As hAsPD)] at h
    linarith
  -- lower bound on A*
  have hQ : ∀ v, m * (v ⬝ᵥ v) / 3 ≤ v ⬝ᵥ As *ᵥ v := by
    intro v
    have hform : v ⬝ᵥ As *ᵥ v = ((2 * (n:ℝ) ^ 2 + 3) / (2 * (n:ℝ) ^ 2)) *
        (v ⬝ᵥ A *ᵥ v - (2 / ((n:ℝ) + 1)) * ((b ⬝ᵥ v) * (v ⬝ᵥ b))) := by
      rw [hAsdef, Astar, smul_mulVec, sub_mulVec, smul_mulVec, ← hbdef, vecMulVec_mulVec',
        dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]
    have hvb : (b ⬝ᵥ v) * (v ⬝ᵥ b) ≤ v ⬝ᵥ A *ᵥ v := by
      rw [dotProduct_comm b v, hb, dotProduct_smul, smul_eq_mul]
      have h := cs A hAt hpos v a
      have : (sq⁻¹ * (v ⬝ᵥ A *ᵥ a)) * (sq⁻¹ * (v ⬝ᵥ A *ᵥ a)) = (v ⬝ᵥ A *ᵥ a) ^ 2 / q := by
        rw [← hsq2]; field_simp
      rw [this, div_le_iff₀ hq0]; linarith
    have hvb0 : 0 ≤ (b ⬝ᵥ v) * (v ⬝ᵥ b) := by rw [dotProduct_comm b v]; exact mul_self_nonneg _
    have hs1 : 1 ≤ (2 * (n:ℝ) ^ 2 + 3) / (2 * (n:ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hγ : 2 / ((n:ℝ) + 1) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hγ0 : 0 ≤ 2 / ((n:ℝ) + 1) := by positivity
    have hmv := hmA v
    have hX : (v ⬝ᵥ A *ᵥ v) / 3 ≤ v ⬝ᵥ A *ᵥ v - (2 / ((n:ℝ) + 1)) * ((b ⬝ᵥ v) * (v ⬝ᵥ b)) := by
      nlinarith [mul_le_mul hγ hvb hvb0 (by norm_num : (0:ℝ) ≤ 2 / 3)]
    rw [hform]
    have hX0 : 0 ≤ v ⬝ᵥ A *ᵥ v - (2 / ((n:ℝ) + 1)) * ((b ⬝ᵥ v) * (v ⬝ᵥ b)) := by
      linarith [hpos v]
    have hsY := le_mul_of_one_le_left hX0 hs1
    linarith
  -- conclude
  rw [mem_ellipsoid_iff_forall A' hA' x' y]
  intro v
  have hyx : y - x' = u + (xstar xk A a - x') := by rw [hudef]; abel
  rw [hyx, dotProduct_add]
  have hround := round_form A' As η hη0 hA'r v
  have hvec := round_vec (xstar xk A a - x') η
    (fun i => by rw [Pi.sub_apply, abs_sub_comm]; exact hx' i) v
  have hP : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have := real_final n m μ0 (v ⬝ᵥ As *ᵥ v) (v ⬝ᵥ v) η (v ⬝ᵥ u) (v ⬝ᵥ (xstar xk A a - x'))
    hnR hm hP (hQ v) hμ (hcs v) hvec hη0 hη1 hηm
  linarith [hround, this]


end L23Aux

theorem solution
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (hε1 : ε ≤ 1)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d) :
    ∀ k ≤ N, Kk K c x feas k ⊆ LinearOptimization.ellipsoid (x k) (A k) := by
  have L21 := lemma_2_1 hn K a₀ c r R ε hK hc hε hεr hR N hN x A feas a d hrun
  obtain ⟨hN4, hTR⟩ := L23Aux.num_N hn K a₀ c r R ε hK hc hε hεr hR hε1 N hN
  have hδ0 : 0 ≤ itDelta n N R := by unfold itDelta; positivity
  have hcc : 1 ≤ c ⬝ᵥ c := by
    have h0 : 0 ≤ c ⬝ᵥ c := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have := Real.sq_sqrt h0
    unfold euclNorm at hc
    nlinarith
  intro k
  induction k with
  | zero =>
    intro _ y hy
    rw [hrun.1, hrun.2.1]
    exact hK.2.2.2.2.2 hy.1
  | succ k ih =>
    intro hk y hy
    have hk' : k < N := by omega
    have hyk : y ∈ Kk K c x feas k := ⟨hy.1, fun j hj hf => hy.2 j (by omega) hf⟩
    have hyE := ih (by omega) hyk
    obtain ⟨horacle, hxr, hAr, -⟩ := hrun.2.2 k hk'
    obtain ⟨hPD, -, -, hlow⟩ := L21 k hk'.le
    obtain ⟨hPD', -⟩ := L21 (k + 1) hk
    have hm : 0 < R ^ 2 * (4:ℝ) ^ (-(k:ℤ)) := by positivity
    have hη0 : (0:ℝ) ≤ (2:ℝ) ^ (-((itP N : ℕ) : ℤ)) := by positivity
    have hη1 : (2:ℝ) ^ (-((itP N : ℕ) : ℤ)) ≤ 1 := by
      rw [_root_.zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hcases : 1 ≤ a k ⬝ᵥ a k ∧ -itDelta n N R ≤ a k ⬝ᵥ (y - x k) := by
      rcases horacle with ⟨hf, -, hak⟩ | ⟨-, hd, hdK, hak⟩
      · rw [hak]
        refine ⟨hcc, ?_⟩
        have := hy.2 k (Nat.lt_succ_self k) hf
        rw [dotProduct_sub]; linarith
      · rw [hak]
        have hdd : 1 ≤ d k ⬝ᵥ d k := by
          have h0 : 0 ≤ d k ⬝ᵥ d k := by
            simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
          have := Real.sq_sqrt h0
          unfold euclNorm at hd
          nlinarith
        refine ⟨by simpa using hdd, ?_⟩
        have := hdK y hy.1
        rw [neg_dotProduct, dotProduct_sub]; linarith
    exact L23Aux.step hn (A k) (A (k + 1)) hPD hPD' (R ^ 2 * (4:ℝ) ^ (-(k:ℤ)))
      (itDelta n N R) ((2:ℝ) ^ (-((itP N : ℕ) : ℤ))) hm hlow (a k) (x k) (x (k + 1)) y
      hcases.1 hyE hδ0 hcases.2 (L23Aux.num_delta n N k R hn hR hk hTR) hη0 hη1
      (L23Aux.num_eta n N k R hn hR hk'.le hN4) hxr hAr
