-- Prove2me | solution 1 for CorrBoundsPoly.ExactDegree.corollary_3_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:16:01.25187+00:00
-- url     : https://prove2.me/submissions/3da1d1b3-8c91-4d15-b8d4-f12e269c1cb7

import Mathlib
import Definitions.hex_de.hex_c1.Def_CorrBoundsPoly_ExactDegree_ElemSym

open Finset

namespace CorrBoundsPoly.ExactDegree.Cor310

lemma exp_neg_sq_le_cos {x : ℝ} (hx1 : x ^ 2 ≤ 1) : Real.exp (-x ^ 2) ≤ Real.cos x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : x ^ 2 + 1 ≤ Real.exp (x ^ 2) := Real.add_one_le_exp _
  have h3 : Real.exp (-x ^ 2) * Real.exp (x ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-x ^ 2)
  have h5 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

lemma cos_le_exp_neg_sq {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.cos x ≤ Real.exp (-x ^ 2 / 2) := by
  have hs := Real.sin_ge_sub_cube (x := x / 2) (by linarith)
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have hpos : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have : 0 ≤ 24 - x ^ 2 := by nlinarith
    nlinarith [mul_nonneg hx0 this]
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 := pow_le_pow_left₀ hpos hs 2
  have he : Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2 / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hl : 1 - x ^ 2 / 4 ≤ Real.exp (-x ^ 2 / 4) := by
    have := Real.add_one_le_exp (-x ^ 2 / 4); linarith
  have hl0 : 0 ≤ 1 - x ^ 2 / 4 := by nlinarith
  have hl2 : (1 - x ^ 2 / 4) ^ 2 ≤ Real.exp (-x ^ 2 / 4) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  rw [hc, he]
  nlinarith [sq_nonneg x, pow_nonneg (sq_nonneg x) 2, pow_nonneg (sq_nonneg x) 3]

/-- `2 e^{-π² t/8} ≤ (1 - e^{-π² t}) e^{-t/2}` for `t ≥ 1`. -/
lemma numeric {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.exp (-(Real.pi ^ 2 * t / 8)) ≤
      (1 - Real.exp (-(Real.pi ^ 2 * t))) * Real.exp (-t / 2) := by
  have hpi := Real.pi_gt_d2
  have hpi2 : 9.8596 < Real.pi ^ 2 := by nlinarith
  set A := Real.exp (t * (Real.pi ^ 2 / 8 - 1 / 2)) with hA
  have hsplit : Real.exp (-t / 2) = Real.exp (-(Real.pi ^ 2 * t / 8)) * A := by
    rw [hA, ← Real.exp_add]; congr 1; ring
  have hA1 : Real.exp (0.73 : ℝ) ≤ A := Real.exp_le_exp.2 (by nlinarith)
  have hA2 : Real.exp (0.73 : ℝ) = Real.exp 0.365 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hA3 := Real.quadratic_le_exp_of_nonneg (x := (0.365 : ℝ)) (by norm_num)
  have hA4 : (1 + 0.365 + 0.365 ^ 2 / 2 : ℝ) ^ 2 ≤ Real.exp 0.365 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hA3 2
  have hq1 : Real.exp (-(Real.pi ^ 2 * t)) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by nlinarith)
  have hq2 := Real.quadratic_le_exp_of_nonneg (x := (9 : ℝ)) (by norm_num)
  have hq3 : Real.exp (-9) * Real.exp 9 = 1 := by rw [← Real.exp_add]; simp
  have hq4 : Real.exp (-9) ≤ 1 / 50.5 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.exp_pos (-9)]
  have hE := Real.exp_pos (-(Real.pi ^ 2 * t / 8))
  rw [hsplit]
  have key : 2 ≤ (1 - Real.exp (-(Real.pi ^ 2 * t))) * A := by nlinarith
  nlinarith

lemma sum_blocks {M : Type*} [AddCommMonoid M] (D n : ℕ) (f : ℕ → M) :
    ∑ j ∈ range n, ∑ r ∈ range D, f (j * D + r) = ∑ k ∈ range (n * D), f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

lemma reindex {M : Type*} [AddCommMonoid M] (D m : ℕ) (hD : 1 ≤ D) (f : ℕ → M)
    (hf : ∀ k, m < k → f k = 0) :
    ∑ r ∈ range D, ∑ j ∈ range (m + 1), f (r + j * D) = ∑ k ∈ range (m + 1), f k := by
  rw [sum_comm]
  simp_rw [add_comm _ (_ * D)]
  rw [sum_blocks]
  have hle : m + 1 ≤ (m + 1) * D := Nat.le_mul_of_pos_right _ hD
  obtain ⟨e, he⟩ : ∃ e, (m + 1) * D = (m + 1) + e := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  rw [he, sum_range_add]
  have h0 : ∑ x ∈ range e, f (m + 1 + x) = 0 := sum_eq_zero fun x _ => hf _ (by omega)
  rw [h0, add_zero]

/-- The alternating residue sum `c_r = ∑_j (-1)^j C(m, r + jD)`. -/
noncomputable def cr (m D r : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((m.choose (r + j * D) : ℕ) : ℝ)

lemma eta_eq (m D : ℕ) : eta m D = (2 : ℝ)⁻¹ ^ m * ∑ r ∈ range D, |cr m D r| := rfl

/-- `ζ = e^{iπ/D}`, a primitive `2D`-th root of unity. -/
noncomputable def zeta (D : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * D : ℕ) : ℂ))

lemma zeta_prim (D : ℕ) (hD : 1 ≤ D) : IsPrimitiveRoot (zeta D) (2 * D) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

lemma zeta_pow (D : ℕ) (hD : 1 ≤ D) (n : ℕ) :
    zeta D ^ n = Complex.exp (((n * Real.pi / D : ℝ) : ℂ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  have : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  push_cast
  field_simp

lemma zeta_pow_D (D : ℕ) (hD : 1 ≤ D) : zeta D ^ D = -1 := by
  rw [zeta_pow D hD]
  have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  rw [show (D : ℝ) * Real.pi / D = Real.pi by field_simp]
  exact Complex.exp_pi_mul_I

lemma norm_one_add_exp (φ : ℝ) :
    ‖1 + Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 * |Real.cos (φ / 2)| := by
  have h : 1 + Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) * (2 * Complex.cos ((φ / 2 : ℝ) : ℂ)) := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
    simp [add_comm]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← Complex.ofReal_cos,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

lemma sum_zeta (D n : ℕ) (hD : 1 ≤ D) :
    ∑ l ∈ range D, zeta D ^ ((2 * l + 1) * n) = if D ∣ n then (D : ℂ) * zeta D ^ n else 0 := by
  have hprim := zeta_prim D hD
  have e : ∀ l, zeta D ^ ((2 * l + 1) * n) = zeta D ^ n * (zeta D ^ (2 * n)) ^ l := by
    intro l; rw [← pow_mul, ← pow_add]; congr 1; ring
  simp_rw [e, ← mul_sum]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : zeta D ^ (2 * (D * c)) = 1 := by
      rw [show 2 * (D * c) = 2 * D * c by ring, pow_mul, hprim.pow_eq_one, one_pow]
    rw [this]; simp [mul_comm]
  · have hne : zeta D ^ (2 * n) ≠ 1 := by
      rw [Ne, hprim.pow_eq_one_iff_dvd]
      exact fun h' => h ((Nat.mul_dvd_mul_iff_left (by norm_num)).1 h')
    rw [geom_sum_eq hne, ← pow_mul, show 2 * n * D = 2 * D * n by ring, pow_mul,
      hprim.pow_eq_one, one_pow]
    simp

lemma lower_id (m D : ℕ) (hD : 1 ≤ D) :
    ∑ r ∈ range D, (cr m D r : ℂ) * zeta D ^ r = (1 + zeta D) ^ m := by
  have hz := zeta_pow_D D hD
  have e : ∀ r, (cr m D r : ℂ) * zeta D ^ r =
      ∑ j ∈ range (m + 1), ((m.choose (r + j * D) : ℕ) : ℂ) * zeta D ^ (r + j * D) := by
    intro r
    rw [cr]; push_cast
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, mul_comm j D, pow_mul, hz]; ring
  simp_rw [e]
  rw [reindex D m hD (fun k => ((m.choose k : ℕ) : ℂ) * zeta D ^ k)
    (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk]), add_comm (1 : ℂ), add_pow]
  refine sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma upper_id (m D r : ℕ) (hD : 1 ≤ D) (hr : r < D) :
    (D : ℂ) * (cr m D r : ℂ) =
      ∑ l ∈ range D, zeta D ^ ((2 * l + 1) * (2 * D - r)) * (1 + zeta D ^ (2 * l + 1)) ^ m := by
  have hz := zeta_pow_D D hD
  have e1 : ∀ l, zeta D ^ ((2 * l + 1) * (2 * D - r)) * (1 + zeta D ^ (2 * l + 1)) ^ m =
      ∑ k ∈ range (m + 1), ((m.choose k : ℕ) : ℂ) * zeta D ^ ((2 * l + 1) * (k + (2 * D - r))) := by
    intro l
    rw [add_comm (1 : ℂ), add_pow, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_add, pow_add]; ring
  simp_rw [e1]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_zeta D _ hD]
  rw [← reindex D m hD (fun k => ((m.choose k : ℕ) : ℂ) *
      if D ∣ k + (2 * D - r) then (D : ℂ) * zeta D ^ (k + (2 * D - r)) else 0)
    (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk])]
  rw [sum_eq_single r]
  · rw [cr]; push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hd : D ∣ r + j * D + (2 * D - r) := ⟨j + 2, by zify [show r ≤ 2 * D by omega]; ring⟩
    rw [if_pos hd]
    have hp : zeta D ^ (r + j * D + (2 * D - r)) = (-1) ^ j := by
      rw [show r + j * D + (2 * D - r) = D * (j + 2) by zify [show r ≤ 2 * D by omega]; ring,
        pow_mul, hz]; ring
    rw [hp]; ring
  · intro r' hr' hne
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨c, hc⟩
    have hr'D := mem_range.1 hr'
    obtain ⟨c', hc'⟩ : D ∣ r' + D - r := by
      have h1 : r' + j * D + (2 * D - r) = (r' + D - r) + (j + 1) * D := by
        zify [show r ≤ r' + D by omega, show r ≤ 2 * D by omega]; ring
      rw [h1] at hc
      exact (Nat.dvd_add_left (dvd_mul_left D (j + 1))).1 ⟨c, hc⟩
    rcases Nat.lt_or_ge c' 2 with h | h
    · interval_cases c' <;> omega
    · have : D * 2 ≤ D * c' := Nat.mul_le_mul_left D h
      omega
  · intro h; exact absurd (mem_range.2 hr) h

lemma eta_ge (m D : ℕ) (hD : 1 ≤ D) : Real.cos (Real.pi / (2 * D)) ^ m ≤ eta m D := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc0 : 0 ≤ Real.cos (Real.pi / (2 * D)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : 0 ≤ Real.pi / (2 * D) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have h1 : ‖1 + zeta D‖ = 2 * Real.cos (Real.pi / (2 * D)) := by
    have := zeta_pow D hD 1
    rw [pow_one] at this
    rw [this, norm_one_add_exp, abs_of_nonneg (by rwa [show (1 : ℕ) * Real.pi / D / 2 =
      Real.pi / (2 * D) by push_cast; field_simp])]
    congr 2; push_cast; field_simp
  have h2 : ‖(1 + zeta D) ^ m‖ ≤ ∑ r ∈ range D, |cr m D r| := by
    rw [← lower_id m D hD]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r _ => ?_))
    rw [norm_mul, norm_pow, (zeta_prim D hD).norm'_eq_one (by omega), one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [norm_pow, h1] at h2
  rw [eta_eq]
  calc Real.cos (Real.pi / (2 * D)) ^ m
      = (2 : ℝ)⁻¹ ^ m * (2 * Real.cos (Real.pi / (2 * D))) ^ m := by
        rw [← mul_pow, ← mul_assoc]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma eta_le (m D : ℕ) (hD : 1 ≤ D) :
    eta m D ≤ ∑ l ∈ range D, |Real.cos ((2 * l + 1) * Real.pi / (2 * D))| ^ m := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hprim := zeta_prim D hD
  set X := ∑ l ∈ range D, (2 * |Real.cos ((2 * l + 1) * Real.pi / (2 * D))|) ^ m with hX
  have hr : ∀ r ∈ range D, (D : ℝ) * |cr m D r| ≤ X := by
    intro r hr
    have := congrArg norm (upper_id m D r hD (mem_range.1 hr))
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun l _ => ?_))
    rw [norm_mul, norm_pow, hprim.norm'_eq_one (by omega), one_pow, one_mul, norm_pow,
      zeta_pow D hD, norm_one_add_exp]
    congr 3; push_cast; field_simp
  have hs : ∑ r ∈ range D, |cr m D r| ≤ X := by
    have := sum_le_sum hr
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this hDr
  rw [eta_eq]
  calc (2 : ℝ)⁻¹ ^ m * ∑ r ∈ range D, |cr m D r| ≤ (2 : ℝ)⁻¹ ^ m * X :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
        rw [hX, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_pow, ← mul_assoc]; norm_num

lemma cos_sum_le (D E m : ℕ) (hDE : D = 2 * E) (hE : 1 ≤ E) (hm : D ^ 2 ≤ m) :
    ∑ l ∈ range D, |Real.cos ((2 * l + 1) * Real.pi / (2 * D))| ^ m ≤
      Real.exp (-(m : ℝ) / (2 * (D : ℝ) ^ 2)) := by
  set g : ℕ → ℝ := fun l => |Real.cos ((2 * l + 1) * Real.pi / (2 * D))| ^ m with hg
  have hDr : (D : ℝ) = 2 * E := by rw [hDE]; push_cast; ring
  have hEr : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hDpos : (0 : ℝ) < D := by rw [hDr]; linarith
  have hpi := Real.pi_pos
  -- pairing `l ↔ D - 1 - l`
  have hpair : ∑ l ∈ range D, g l = 2 * ∑ l ∈ range E, g l := by
    have h1 := sum_range_add g E E
    rw [show E + E = D by omega] at h1
    rw [h1, two_mul]
    congr 1
    rw [← sum_range_reflect g E]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.1 hl
    simp only [hg]
    congr 1
    rw [show ((2 * ((E + l : ℕ) : ℝ) + 1) * Real.pi / (2 * D)) =
        Real.pi - (2 * ((E - 1 - l : ℕ) : ℝ) + 1) * Real.pi / (2 * D) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hDr]; push_cast; field_simp; ring,
      Real.cos_pi_sub, abs_neg]
  set a := Real.pi ^ 2 * m / (8 * (D : ℝ) ^ 2) with ha
  set q := Real.exp (-(Real.pi ^ 2 * m / (D : ℝ) ^ 2)) with hq
  have hterm : ∀ l ∈ range E, g l ≤ Real.exp (-a) * q ^ l := by
    intro l hl
    have hl := mem_range.1 hl
    have hlr : (l : ℝ) + 1 ≤ E := by exact_mod_cast hl
    set θ := (2 * (l : ℝ) + 1) * Real.pi / (2 * D) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ Real.pi / 2 := by
      rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num), hDr]; nlinarith
    have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
    simp only [hg]
    rw [abs_of_nonneg hc0]
    calc Real.cos θ ^ m ≤ Real.exp (-θ ^ 2 / 2) ^ m :=
          pow_le_pow_left₀ hc0 (cos_le_exp_neg_sq hθ0 (by linarith [Real.pi_lt_four])) m
      _ = Real.exp (m * (-θ ^ 2 / 2)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-a + l * (-(Real.pi ^ 2 * m / (D : ℝ) ^ 2))) := by
          apply Real.exp_le_exp.2
          rw [hθ, ha]
          field_simp
          have hm0 : (0 : ℝ) ≤ m := by positivity
          have hl0 : (0 : ℝ) ≤ l := by positivity
          have hll : (0 : ℝ) ≤ l * (l - 1) := by
            rcases Nat.eq_zero_or_pos l with h | h
            · simp [h]
            · have : (1 : ℝ) ≤ l := by exact_mod_cast h
              nlinarith
          nlinarith [mul_nonneg hm0 hll]
      _ = Real.exp (-a) * q ^ l := by rw [Real.exp_add, Real.exp_nat_mul]
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero, Real.exp_lt_exp]
    have : (0 : ℝ) < m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by nlinarith)
      linarith
    have : 0 < Real.pi ^ 2 * m / (D : ℝ) ^ 2 := by positivity
    linarith
  have hgeom : (∑ l ∈ range E, q ^ l) * (1 - q) ≤ 1 := by
    have := geom_sum_mul q E
    have hqE : 0 ≤ q ^ E := by positivity
    linarith
  have ht1 : 1 ≤ (m : ℝ) / (D : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hm
  have hnum := numeric ht1
  have e1 : Real.pi ^ 2 * ((m : ℝ) / (D : ℝ) ^ 2) / 8 = a := by rw [ha]; ring
  have e2 : Real.pi ^ 2 * ((m : ℝ) / (D : ℝ) ^ 2) = Real.pi ^ 2 * m / (D : ℝ) ^ 2 := by ring
  have e3 : -((m : ℝ) / (D : ℝ) ^ 2) / 2 = -(m : ℝ) / (2 * (D : ℝ) ^ 2) := by ring
  rw [e1, e2, e3, ← hq] at hnum
  rw [hpair]
  have hS := sum_le_sum hterm
  rw [← mul_sum] at hS
  have hea := Real.exp_pos (-a)
  have hS0 : 0 ≤ ∑ l ∈ range E, q ^ l := sum_nonneg fun l _ => pow_nonneg hq0.le l
  have h1q : 0 < 1 - q := by linarith
  refine le_of_mul_le_mul_right ?_ h1q
  calc (2 * ∑ l ∈ range E, g l) * (1 - q) ≤ 2 * (Real.exp (-a) * ∑ l ∈ range E, q ^ l) * (1 - q) := by
        gcongr
    _ = 2 * Real.exp (-a) * ((∑ l ∈ range E, q ^ l) * (1 - q)) := by ring
    _ ≤ 2 * Real.exp (-a) * 1 := by gcongr
    _ ≤ _ := by linarith

end CorrBoundsPoly.ExactDegree.Cor310

open CorrBoundsPoly.ExactDegree.Cor310 in
theorem solution (D : ℕ) (hD : CorrBoundsPoly.ExactDegree.IsDyadic D) (hD2 : 2 ≤ D) :
    (∀ m : ℕ, Real.cos (Real.pi / (2 * D)) ^ m ≤ CorrBoundsPoly.ExactDegree.eta m D ∧
      Real.exp (-(Real.pi ^ 2 * m) / (4 * (D : ℝ) ^ 2)) ≤ Real.cos (Real.pi / (2 * D)) ^ m) ∧
    (∀ m : ℕ, D ^ 2 ≤ m →
      Real.exp (-(Real.pi ^ 2 * m) / (4 * (D : ℝ) ^ 2)) ≤ CorrBoundsPoly.ExactDegree.eta m D ∧
      CorrBoundsPoly.ExactDegree.eta m D ≤ Real.exp (-(m : ℝ) / (2 * (D : ℝ) ^ 2))) := by
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hlow : ∀ m : ℕ, Real.exp (-(Real.pi ^ 2 * m) / (4 * (D : ℝ) ^ 2)) ≤
      Real.cos (Real.pi / (2 * D)) ^ m := by
    intro m
    have hx : (Real.pi / (2 * D)) ^ 2 ≤ 1 := by
      have h1 : Real.pi / (2 * D) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four]
      have h0 : 0 ≤ Real.pi / (2 * D) := by positivity
      nlinarith
    calc _ = Real.exp (-(Real.pi / (2 * D)) ^ 2) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sq_le_cos hx) m
  obtain ⟨E, hE, hDE⟩ : ∃ E, 1 ≤ E ∧ D = 2 * E := by
    obtain ⟨a, rfl⟩ := hD
    cases a with
    | zero => norm_num at hD2
    | succ a => exact ⟨2 ^ a, Nat.one_le_two_pow, by rw [pow_succ]; ring⟩
  refine ⟨fun m => ⟨eta_ge m D (by omega), hlow m⟩, fun m hm => ⟨?_, ?_⟩⟩
  · exact (hlow m).trans (eta_ge m D (by omega))
  · exact (eta_le m D (by omega)).trans (cos_sum_le D E m hDE hE hm)
