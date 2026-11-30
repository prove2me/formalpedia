-- Prove2me | solution 1 for TaoFivePrimes.theorem51_typeI_envelope
-- status  : ACCEPTED   (prove)
-- author  : @andreaskapfer
-- created : 2026-09-22T12:54:12.088009+00:00
-- url     : https://prove2.me/submissions/cbe670dd-e3c2-4b90-9da1-bd8e3ecd0162

/-
Prove2Me submission for `TaoFivePrimes.theorem51_typeI_envelope` (sharp form:
no internal `+ 4` in the log factor).

Structure:
* a self-contained copy of the `rdist` foundation (distance to the nearest
  integer), including the arithmetic input of (5.15);
* the reusable aggregation layers (scalar constants, quarter-harmonic
  blocks, one-hole first tail, finite partition) copied verbatim from the
  locally checked shared development;
* a new proof of the initial half block `2d ≤ q`, via the sharp odd
  Vinogradov estimate `TaoFivePrimes.vinogradov_odd_sharp` fed through the
  reflection lemma `TaoFivePrimesVinogradovSharp.odd_symm_min_sum_le`;
* the block-budget assembly and the paper-constant conversion.
-/
import Mathlib
import Definitions.hex_48.hex_e5.Def_TaoFivePrimes_RepresentationCount
import Definitions.hex_30.hex_ef.Def_TaoFivePrimes_SmoothedExpSum
import Definitions.hex_06.hex_38.Def_TaoFivePrimes_Theorem51Sums
import Definitions.hex_c8.hex_b7.Def_TaoFivePrimes_TypeIEnvelopeInterfaces
import Definitions.hex_e8.hex_14.Def_TaoFivePrimes_Theorem51VinogradovSharp
import Theorems.hex_9a.hex_be.Thm_TaoFivePrimes_theorem51_typeI_pointwise_envelope
import Theorems.hex_a2.hex_60.Thm_TaoFivePrimes_vinogradov_odd_sharp
import Theorems.hex_26.hex_b3.Thm_TaoFivePrimes_TypeIFirstTailLocationSensitive_firstTail_location_sensitive_block_bound
import Theorems.hex_79.hex_29.Thm_TaoFivePrimes_TypeIOrdinaryBlockWrappers_later_ordinary_envelope_bound
set_option autoImplicit false
set_option maxRecDepth 10000

namespace TaoFivePrimesTypeISharpAux

/-! ## 1. Distance to the nearest integer -/

/-- Distance to the nearest integer, realized as the minimum of the two
complementary fractional parts, so that it lies in `[0, 1/2]`. -/
noncomputable def rdist (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

lemma rdist_eq_fract_or (t : ℝ) :
    rdist t = Int.fract t ∨ rdist t = 1 - Int.fract t :=
  min_choice _ _

lemma rdist_nonneg (t : ℝ) : 0 ≤ rdist t :=
  le_min (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

lemma rdist_le_half (t : ℝ) : rdist t ≤ 1 / 2 := by
  have h1 := Int.fract_lt_one t
  rcases lt_or_ge (Int.fract t) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h.le
  · exact (min_le_right _ _).trans (by linarith)

/-- Shifting by an integer multiple of `π` does not change `|sin|`. -/
lemma abs_sin_add_int_mul_pi (x : ℝ) (z : ℤ) :
    |Real.sin (x + (z : ℝ) * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp [abs_zpow]

/-- `|sin|` is even. -/
lemma abs_sin_neg (x : ℝ) : |Real.sin (-x)| = |Real.sin x| := by
  rw [Real.sin_neg, abs_neg]

/-- `π · fract t` differs from `π t` by an integer multiple of `π`. -/
lemma pi_mul_fract_decomp (t : ℝ) :
    Real.pi * Int.fract t = Real.pi * t + ((-⌊t⌋ : ℤ) : ℝ) * Real.pi := by
  have hft : Int.fract t + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  push_cast
  linear_combination Real.pi * hft

/-- `π · (fract t - 1)` differs from `π t` by an integer multiple of `π`. -/
lemma pi_mul_fract_sub_one_decomp (t : ℝ) :
    Real.pi * (Int.fract t - 1) = Real.pi * t + ((-(⌊t⌋ + 1) : ℤ) : ℝ) * Real.pi := by
  have hft : Int.fract t + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  push_cast
  linear_combination Real.pi * hft

/-- **Phase reduction.** `sin (π ·)` only sees `rdist`. -/
lemma abs_sin_pi_eq_abs_sin_pi_rdist (t : ℝ) :
    |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * rdist t)| := by
  rcases rdist_eq_fract_or t with h | h
  · rw [h, pi_mul_fract_decomp, abs_sin_add_int_mul_pi]
  · have hneg : Real.pi * (1 - Int.fract t) = -(Real.pi * (Int.fract t - 1)) := by ring
    rw [h, hneg, abs_sin_neg, pi_mul_fract_sub_one_decomp, abs_sin_add_int_mul_pi]

/-! ## 2. Inequality (2.1) -/

/-- **(2.1), lower half.** `2 ‖t‖_{R/Z} ≤ |sin (π t)|`. -/
theorem two_rdist_le_abs_sin (t : ℝ) : 2 * rdist t ≤ |Real.sin (Real.pi * t)| := by
  have key := abs_sin_pi_eq_abs_sin_pi_rdist t
  have hlow : 2 * rdist t ≤ |Real.sin (Real.pi * rdist t)| := by
    have hx : 0 ≤ Real.pi * rdist t := by nlinarith [Real.pi_pos, rdist_nonneg t]
    have hx' : Real.pi * rdist t ≤ Real.pi / 2 := by
      nlinarith [Real.pi_pos, rdist_le_half t]
    have hm := Real.mul_le_sin hx hx'
    have hsinpos : 0 ≤ Real.sin (Real.pi * rdist t) :=
      Real.sin_nonneg_of_mem_Icc ⟨hx, by linarith [Real.pi_pos]⟩
    rw [abs_of_nonneg hsinpos]
    have he : 2 / Real.pi * (Real.pi * rdist t) = 2 * rdist t := by field_simp
    linarith [hm, he.le]
  rw [key]
  exact hlow

/-- **(2.1), upper half.** `|sin (π t)| ≤ π ‖t‖_{R/Z}`. -/
theorem abs_sin_le_pi_mul_rdist (t : ℝ) :
    |Real.sin (Real.pi * t)| ≤ Real.pi * rdist t := by
  have key := abs_sin_pi_eq_abs_sin_pi_rdist t
  have hup : |Real.sin (Real.pi * rdist t)| ≤ Real.pi * rdist t := by
    have h := Real.abs_sin_le_abs (x := Real.pi * rdist t)
    have hnonneg : |Real.pi * rdist t| = Real.pi * rdist t :=
      abs_of_nonneg (by nlinarith [Real.pi_pos, rdist_nonneg t])
    linarith [h, hnonneg.le, hnonneg.ge]
  rw [key]
  exact hup

/-! ## 3. The arithmetic input of (5.15) -/

/-- `(m % q)/q + (m / q) = m/q` in `ℝ`, for `q ≠ 0`. -/
lemma div_q_eq (m q : ℤ) (hq : (q : ℝ) ≠ 0) :
    ((m % q : ℤ) : ℝ) / (q : ℝ) + ((m / q : ℤ) : ℝ) = (m : ℝ) / (q : ℝ) := by
  have h : m % q + q * (m / q) = m := Int.emod_add_mul_ediv m q
  have hR : ((m % q : ℤ) : ℝ) + (q : ℝ) * ((m / q : ℤ) : ℝ) = (m : ℝ) := by
    exact_mod_cast h
  rw [← hR, add_div]
  field_simp

/-- If `m/q` is not an integer then its nearest-integer distance is at least
`1/q`.  This is the arithmetic content of Tao's step (5.15). -/
lemma rdist_div_ge (m q : ℤ) (hq : 0 < q) (hm : ¬ (q ∣ m)) :
    1 / (q : ℝ) ≤ rdist ((m : ℝ) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hmod : Int.fract ((m : ℝ) / (q : ℝ)) = ((m % q : ℤ) : ℝ) / (q : ℝ) := by
    rw [Int.fract_eq_iff]
    have hmnn : (0 : ℝ) ≤ ((m % q : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg m hq.ne'
    refine ⟨div_nonneg hmnn hq0.le, ?_, ?_⟩
    · rw [div_lt_one hq0]; exact_mod_cast Int.emod_lt_of_pos m hq
    · refine ⟨m / q, ?_⟩
      have h' := div_q_eq m q hqne
      rw [sub_eq_iff_eq_add, add_comm]
      exact h'.symm
  have hrem_pos : 0 < m % q := Int.emod_pos_of_not_dvd hm |>.resolve_left hq.ne'
  have hremr : (1 : ℝ) ≤ ((m % q : ℤ) : ℝ) := by exact_mod_cast hrem_pos
  have hleR : ((m % q : ℤ) : ℝ) + 1 ≤ (q : ℝ) := by
    exact_mod_cast (show m % q + 1 ≤ q by
      have := Int.emod_lt_of_pos m hq; omega)
  rw [rdist]
  apply le_min
  · have h : 1 / (q : ℝ) ≤ Int.fract ((m : ℝ) / (q : ℝ)) := by
      rw [hmod, div_le_div_iff_of_pos_right hq0]; exact hremr
    exact h
  · have h : 1 / (q : ℝ) ≤ 1 - Int.fract ((m : ℝ) / (q : ℝ)) := by
      rw [hmod, le_sub_iff_add_le]
      rw [← add_div]
      rw [div_le_one hq0]
      linarith
    exact h

/-! ## 4. The triangle inequality for `rdist`

`rdist` is the distance to the nearest integer, hence a genuine metric-like
pseudo-norm on `ℝ/ℤ`: `rdist (x + y) ≤ rdist x + rdist y`.  Everything is
reduced to the unit interval by subtracting the floors, which only shifts
`rdist` by an integer. -/

/-- In `[0,1)`, `Int.fract` is the identity. -/
lemma fract_eq_self {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : Int.fract u = u := by
  rw [Int.fract_eq_iff]; exact ⟨h0, h1, ⟨0, by simp⟩⟩

/-- `rdist (Int.fract t) = rdist t`. -/
lemma rdist_fract (t : ℝ) : rdist (Int.fract t) = rdist t := by
  unfold rdist; rw [Int.fract_fract]

/-- `rdist (x + y) = rdist (Int.fract x + Int.fract y)`. -/
lemma rdist_add_eq (x y : ℝ) :
    rdist (x + y) = rdist (Int.fract x + Int.fract y) := by
  have h : x + y = (Int.fract x + Int.fract y) + ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) := by
    have hx := Int.fract_add_floor x
    have hy := Int.fract_add_floor y
    push_cast
    linarith
  conv_lhs => rw [h]
  unfold rdist
  rw [Int.fract_add_intCast]

/-- On the unit interval, `rdist (u+v) ≤ rdist u + rdist v`; proved by splitting
on which of the two `rdist`-candidates for `u` and for `v` is realized. -/
lemma rdist_add_le_unit (u v : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) (hv : 0 ≤ v) (hv1 : v < 1) :
    rdist (u + v) ≤ rdist u + rdist v := by
  have hru : rdist u = min u (1 - u) := by unfold rdist; rw [fract_eq_self hu hu1]
  have hrv : rdist v = min v (1 - v) := by unfold rdist; rw [fract_eq_self hv hv1]
  rw [hru, hrv]
  rcases lt_or_ge (u + v) 1 with hlt | hge
  · have hf : rdist (u + v) = min (u + v) (1 - (u + v)) := by
      unfold rdist; rw [fract_eq_self (by linarith) hlt]
    rw [hf, min_le_iff]
    rcases min_choice u (1 - u) with hu' | hu' <;> rcases min_choice v (1 - v) with hv' | hv'
    · rw [hu', hv']; left; linarith
    · rw [hu', hv']; right; linarith
    · rw [hu', hv']; right; linarith
    · rw [hu', hv']; right
      have hle : 1 - u ≤ u := by rw [← hu']; exact min_le_left u (1 - u)
      linarith
  · have hfract2 : Int.fract (u + v) = u + v - 1 := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨1, by ring⟩⟩
    have hf : rdist (u + v) = min (u + v - 1) (2 - (u + v)) := by
      unfold rdist; rw [hfract2]; ring_nf
    rw [hf, min_le_iff]
    rcases min_choice u (1 - u) with hu' | hu' <;> rcases min_choice v (1 - v) with hv' | hv'
    · rw [hu', hv']; left; linarith
    · rw [hu', hv']; left; linarith
    · rw [hu', hv']; left; linarith
    · rw [hu', hv']; right; linarith

/-- **Triangle inequality.** `rdist (x + y) ≤ rdist x + rdist y`. -/
lemma rdist_add_le' (x y : ℝ) : rdist (x + y) ≤ rdist x + rdist y := by
  rw [rdist_add_eq, ← rdist_fract x, ← rdist_fract y]
  exact rdist_add_le_unit _ _ (Int.fract_nonneg x) (Int.fract_lt_one x)
    (Int.fract_nonneg y) (Int.fract_lt_one y)

/-- `rdist t ≤ |t|`. -/
lemma rdist_le_abs (t : ℝ) : rdist t ≤ |t| := by
  have hf : Int.fract t = t - (⌊t⌋ : ℝ) := by
    have := Int.fract_add_floor t; linarith
  rcases lt_or_ge t 0 with h | h
  · rw [abs_of_neg h]
    have hfl : (⌊t⌋ : ℝ) ≤ -1 := by
      have hz : ⌊t⌋ < 0 := Int.floor_lt.mpr (by simpa using h)
      exact_mod_cast (show ⌊t⌋ ≤ -1 by omega)
    have hb : rdist t ≤ 1 - Int.fract t := min_le_right _ _
    rw [hf] at hb
    linarith
  · rw [abs_of_nonneg h]
    have hfl : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by
      have hz : (0 : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa using h)
      exact_mod_cast hz
    have hb : rdist t ≤ Int.fract t := min_le_left _ _
    rw [hf] at hb
    linarith

/-- **1-Lipschitz form.** `rdist (x + y) ≤ rdist x + |y|`. -/
lemma rdist_add_le (x y : ℝ) : rdist (x + y) ≤ rdist x + |y| := by
  have h1 := rdist_add_le' x y
  have h2 := rdist_le_abs y
  linarith

/-- **Reverse triangle form** (Tao's (5.15)). `rdist y − rdist x ≤ |y − x|`. -/
lemma rdist_sub_le_abs_sub (x y : ℝ) : rdist y - rdist x ≤ |y - x| := by
  have h1 := rdist_add_le x (y - x)
  rw [add_sub_cancel] at h1
  have h2 : |y - x| = |x - y| := by rw [show y - x = -(x - y) by ring, abs_neg]
  linarith

/-- Shifted form used in (5.15): `rdist x − |e| ≤ rdist (x + e)`. -/
lemma rdist_sub_abs_le_add (x e : ℝ) : rdist x - |e| ≤ rdist (x + e) := by
  have h := rdist_sub_le_abs_sub (x + e) x
  rw [show x - (x + e) = -e by ring, abs_neg] at h
  -- rearrange `rdist x - rdist (x+e) ≤ |e|` into the stated form by hand,
  -- since `linarith` treats `rdist` as an opaque atom.
  have h' : rdist x ≤ rdist (x + e) + |e| := by linarith
  linarith

/-! ## 5. The small-`d` regime of (5.15) -/

/-- `|d·β| ≤ 1/(2q)` when `|β| ≤ 1/q²` and `2d ≤ q`. -/
lemma d_mul_beta_le (beta : ℝ) (q : ℝ) (hq : 0 < q) (hbeta : |beta| ≤ 1/q^2)
    (d : ℕ) (hd2 : (d : ℝ) * 2 ≤ q) :
    |(d : ℝ) * beta| ≤ 1/(2*q) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [abs_mul, abs_of_nonneg hd0]
  have h2 : (d : ℝ) * |beta| ≤ (d : ℝ) * (1/q^2) := mul_le_mul_of_nonneg_left hbeta hd0
  have key : (q/2) * (1/q^2) = 1/(2*q) := by field_simp
  calc (d : ℝ) * |beta| ≤ (d : ℝ) * (1/q^2) := h2
    _ ≤ (q/2) * (1/q^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [hd2]
    _ = 1/(2*q) := key

/-- **(5.15), quantitative core.** If `4α = a/q + β`, `|β| ≤ 1/q²`, `2d ≤ q` and
`q ∤ a d`, then `‖4 d α‖_{ℝ/ℤ} ≥ 1/(2q)`.  (Here `ad` plays the role of `a d`.) -/
lemma rdist_d_alpha_ge (ad q : ℤ) (alpha beta : ℝ)
    (hq : 0 < q) (hbeta : |beta| ≤ 1/(q:ℝ)^2) (hnondiv : ¬ (q ∣ ad))
    (d : ℕ) (_hd1 : 1 ≤ d) (hd2 : (d : ℝ) * 2 ≤ q)
    (hkey : 4 * (d : ℝ) * alpha = (ad : ℝ)/(q : ℝ) + (d : ℝ) * beta) :
    1/(2*(q:ℝ)) ≤ rdist (4 * (d : ℝ) * alpha) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : 1/(q : ℝ) ≤ rdist ((ad : ℝ)/(q : ℝ)) := rdist_div_ge ad q hq hnondiv
  have h2 : |(d : ℝ) * beta| ≤ 1/(2*(q : ℝ)) :=
    d_mul_beta_le beta (q : ℝ) hqR hbeta d hd2
  rw [hkey]
  have h3 : 1/(q : ℝ) - |(d : ℝ) * beta|
      ≤ rdist ((ad : ℝ)/(q : ℝ) + (d : ℝ) * beta) := by
    have h5 := rdist_sub_abs_le_add ((ad : ℝ)/(q : ℝ)) ((d : ℝ) * beta)
    linarith [h1, h5]
  have h4 : 1/(2*(q : ℝ)) = 1/(q : ℝ) - 1/(2*(q : ℝ)) := by field_simp; ring
  linarith [h2, h4, h3]
/-- **(5.15) at the half scale.** If `2γ = a/q + β`, `|β| ≤ 1/q²`, `2d ≤ q` and
`q ∤ a·d`, then `rdist (2 d γ) ≥ 1/(2q)`. -/
lemma rdist_two_gamma_ge (a d q : ℕ) (gamma beta : ℝ)
    (hq : 0 < q) (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (hnondiv : ¬ ((q : ℤ) ∣ ((a * d : ℕ) : ℤ)))
    (hd2 : (d : ℝ) * 2 ≤ (q : ℝ))
    (hkey : 2 * (d : ℝ) * gamma = ((a * d : ℕ) : ℝ) / (q : ℝ) + (d : ℝ) * beta) :
    1 / (2 * (q : ℝ)) ≤ rdist (2 * (d : ℝ) * gamma) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ≤ rdist (((a * d : ℕ) : ℝ) / (q : ℝ)) := by
    have h := rdist_div_ge ((a * d : ℕ) : ℤ) (q : ℤ) (by exact_mod_cast hq) hnondiv
    simpa using h
  have h2 : |(d : ℝ) * beta| ≤ 1 / (2 * (q : ℝ)) :=
    d_mul_beta_le beta (q : ℝ) hqR hbeta d hd2
  rw [hkey]
  have h3 : 1 / (q : ℝ) - |(d : ℝ) * beta|
      ≤ rdist (((a * d : ℕ) : ℝ) / (q : ℝ) + (d : ℝ) * beta) := by
    have h5 := rdist_sub_abs_le_add (((a * d : ℕ) : ℝ) / (q : ℝ)) ((d : ℝ) * beta)
    linarith [h1, h5]
  have h4 : 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) := by
    field_simp
    ring
  linarith [h2, h4, h3]

end TaoFivePrimesTypeISharpAux

section
open scoped BigOperators
set_option autoImplicit false
namespace TaoFivePrimes.TypeISafeOddVinogradov
open TaoFivePrimes.TypeISharpVinogradov
theorem safeCappedCosecant_nonneg
    {A B phase : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ safeCappedCosecant A B phase := by
  unfold safeCappedCosecant
  split_ifs
  · exact hA
  · exact le_min hA (div_nonneg hB (abs_nonneg _))
end TaoFivePrimes.TypeISafeOddVinogradov
end
-- Source module: Theorems.Thm_TaoFivePrimes_vaughan_typeI_scalar_constants
section
namespace TaoFivePrimes
theorem typeI_vinogradov_scalar_absorption
    (q : ℕ) (hq : 1 ≤ q) :
    (2 / Real.pi) * (q : ℝ) * Real.log (4 * q) + 4 * q ≤
      (2 / Real.pi) * (q : ℝ) * (8 + Real.log q) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  have hlogmul : Real.log (4 * (q : ℝ)) = Real.log 4 + Real.log q := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hqne]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hcore : Real.log 4 + 2 * Real.pi ≤ 8 := by
    rw [hlog4]
    nlinarith [Real.log_two_lt_d9, Real.pi_lt_d2]
  have hscale0 : 0 ≤ 2 * (q : ℝ) / Real.pi := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hcore hscale0
  rw [hlogmul]
  calc
    (2 / Real.pi) * (q : ℝ) * (Real.log 4 + Real.log q) + 4 * q =
        (2 / Real.pi) * (q : ℝ) * Real.log q +
          (2 * (q : ℝ) / Real.pi) * (Real.log 4 + 2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ (2 / Real.pi) * (q : ℝ) * Real.log q +
          (2 * (q : ℝ) / Real.pi) * 8 := by linarith
    _ = (2 / Real.pi) * (q : ℝ) * (8 + Real.log q) := by ring
theorem typeI_log_two_rounding :
    (0.5 : ℝ) * (2 / Real.pi) * 4 * Real.log 2 ≤ 0.89 := by
  have hcore : 4 * Real.log 2 ≤ (0.89 : ℝ) * Real.pi := by
    nlinarith [Real.log_two_lt_d9, Real.pi_gt_d4]
  have hdiv : 4 * Real.log 2 / Real.pi ≤ (0.89 : ℝ) :=
    (div_le_iff₀ Real.pi_pos).2 (by simpa [mul_comm] using hcore)
  convert hdiv using 1 <;> ring
end TaoFivePrimes
end
section
open scoped BigOperators
set_option autoImplicit false
namespace TaoFivePrimes.TypeIOrdinaryAggregation
theorem raw_ordinary_typeI_bound_implies_paper_constants
    (T x D : ℝ) (q : ℕ) (hx : 1 ≤ x) (hD : 0 ≤ D) (hq : 1 ≤ q)
    (hraw : T ≤
      (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * D / (q : ℝ) + 4) +
        (D / (2 * (q : ℝ)) + 5 / 4) *
          oddVinogradovBlockConstant q *
          ordinaryReciprocalBudget x) :
    T ≤
      0.5 * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * D / (q : ℝ) + 4) +
        0.89 * (D + (5 / 2 : ℝ) * (q : ℝ)) *
          (8 + Real.log (q : ℝ)) * Real.log (2 * x) := by
  have hqposN : 0 < q := Nat.zero_lt_of_lt hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqposN
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2x : 0 ≤ Real.log (2 * x) := by
    apply Real.log_nonneg
    nlinarith
  have hlogq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have hM : 0 ≤ D / (2 * (q : ℝ)) + 5 / 4 := by positivity
  have hS := TaoFivePrimes.typeI_vinogradov_scalar_absorption q hq
  have hblock :
      (D / (2 * (q : ℝ)) + 5 / 4) *
          oddVinogradovBlockConstant q * ordinaryReciprocalBudget x ≤
        (D / (2 * (q : ℝ)) + 5 / 4) *
          ((2 / Real.pi) * (q : ℝ) * (8 + Real.log (q : ℝ))) *
          ordinaryReciprocalBudget x := by
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left hS hM
    · dsimp [ordinaryReciprocalBudget]
      positivity
  have hround := TaoFivePrimes.typeI_log_two_rounding
  have hrest :
      0 ≤ (D + (5 / 2 : ℝ) * (q : ℝ)) *
        (8 + Real.log (q : ℝ)) * Real.log (2 * x) := by positivity
  have hrounded := mul_le_mul_of_nonneg_right hround hrest
  have hrewrite :
      (D / (2 * (q : ℝ)) + 5 / 4) *
          ((2 / Real.pi) * (q : ℝ) * (8 + Real.log (q : ℝ))) *
          ordinaryReciprocalBudget x =
        ((0.5 : ℝ) * (2 / Real.pi) * 4 * Real.log 2) *
          ((D + (5 / 2 : ℝ) * (q : ℝ)) *
            (8 + Real.log (q : ℝ)) * Real.log (2 * x)) := by
    dsimp [ordinaryReciprocalBudget]
    field_simp
    ring
  have hnoise :
      (D / (2 * (q : ℝ)) + 5 / 4) *
          oddVinogradovBlockConstant q * ordinaryReciprocalBudget x ≤
        0.89 * (D + (5 / 2 : ℝ) * (q : ℝ)) *
          (8 + Real.log (q : ℝ)) * Real.log (2 * x) := by
    calc
      _ ≤ (D / (2 * (q : ℝ)) + 5 / 4) *
          ((2 / Real.pi) * (q : ℝ) * (8 + Real.log (q : ℝ))) *
          ordinaryReciprocalBudget x := hblock
      _ = ((0.5 : ℝ) * (2 / Real.pi) * 4 * Real.log 2) *
          ((D + (5 / 2 : ℝ) * (q : ℝ)) *
            (8 + Real.log (q : ℝ)) * Real.log (2 * x)) := hrewrite
      _ ≤ 0.89 *
          ((D + (5 / 2 : ℝ) * (q : ℝ)) *
            (8 + Real.log (q : ℝ)) * Real.log (2 * x)) := hrounded
      _ = 0.89 * (D + (5 / 2 : ℝ) * (q : ℝ)) *
          (8 + Real.log (q : ℝ)) * Real.log (2 * x) := by ring
  calc
    T ≤ (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * D / (q : ℝ) + 4) +
        (D / (2 * (q : ℝ)) + 5 / 4) *
          oddVinogradovBlockConstant q * ordinaryReciprocalBudget x := hraw
    _ ≤ (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * D / (q : ℝ) + 4) +
        0.89 * (D + (5 / 2 : ℝ) * (q : ℝ)) *
          (8 + Real.log (q : ℝ)) * Real.log (2 * x) :=
      add_le_add le_rfl hnoise
    _ = 0.5 * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * D / (q : ℝ) + 4) +
        0.89 * (D + (5 / 2 : ℝ) * (q : ℝ)) *
          (8 + Real.log (q : ℝ)) * Real.log (2 * x) := by norm_num
theorem centered_quarter_harmonic_step (j : ℕ) (hj : 1 ≤ j) :
    (1 : ℝ) / ((j : ℝ) + 1 / 4) ≤
      Real.log ((j : ℝ) + 3 / 4) - Real.log ((j : ℝ) - 1 / 4) := by
  let t : ℝ := 2 / (4 * (j : ℝ) + 1)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [div_lt_one (by positivity)]
    linarith
  have hseries := Real.sum_range_le_log_div ht0 ht1 1
  norm_num at hseries
  have htwice := mul_le_mul_of_nonneg_left hseries (by norm_num : (0 : ℝ) ≤ 2)
  have hleft : 2 * t = (1 : ℝ) / ((j : ℝ) + 1 / 4) := by
    dsimp [t]
    field_simp
    ring
  have hratio :
      (1 + t) / (1 - t) =
        ((j : ℝ) + 3 / 4) / ((j : ℝ) - 1 / 4) := by
    dsimp [t]
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    field_simp
    ring
  have hjminus : (0 : ℝ) < (j : ℝ) - 1 / 4 := by
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hjplus : (0 : ℝ) < (j : ℝ) + 3 / 4 := by positivity
  rw [hleft, hratio] at htwice
  rw [Real.log_div hjplus.ne' hjminus.ne'] at htwice
  nlinarith
theorem centered_quarter_harmonic_tail_le (J : ℕ) :
    (∑ k ∈ Finset.range J, (1 : ℝ) / ((k : ℝ) + 5 / 4)) ≤
      Real.log ((4 * (J : ℝ) + 3) / 3) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
      rw [Finset.sum_range_succ]
      have hs := centered_quarter_harmonic_step (J + 1) (by omega)
      push_cast at hs ⊢
      have hterm :
          ((J : ℝ) + 1 + 1 / 4) = (J : ℝ) + 5 / 4 := by ring
      rw [hterm] at hs
      have hsplus : (J : ℝ) + 1 + 3 / 4 = (J : ℝ) + 7 / 4 := by ring
      have hsminus : (J : ℝ) + 1 - 1 / 4 = (J : ℝ) + 3 / 4 := by ring
      rw [hsplus, hsminus] at hs
      have h1 : (0 : ℝ) < (4 * (J : ℝ) + 3) / 3 := by positivity
      have h2 : (0 : ℝ) < (J : ℝ) + 3 / 4 := by positivity
      have h3 : (0 : ℝ) < (J : ℝ) + 7 / 4 := by positivity
      have hadd :
          Real.log ((4 * (J : ℝ) + 3) / 3) +
              (Real.log ((J : ℝ) + 7 / 4) -
                Real.log ((J : ℝ) + 3 / 4)) =
            Real.log ((4 * (J : ℝ) + 7) / 3) := by
        rw [sub_eq_add_neg, ← Real.log_inv, ← add_assoc,
          ← Real.log_mul h1.ne' h3.ne',
          ← Real.log_mul (mul_ne_zero h1.ne' h3.ne') (inv_ne_zero h2.ne')]
        congr 1
        field_simp
      rw [show 4 * ((J : ℝ) + 1) + 3 = 4 * (J : ℝ) + 7 by ring]
      linarith
theorem first_block_sharpened_quarter_harmonic_sum_le (J : ℕ) :
    1 + (∑ k ∈ Finset.range J,
        (1 : ℝ) / ((k : ℝ) + 5 / 4)) ≤
      Real.log (4 * (J : ℝ) + 5) := by
  have ht := centered_quarter_harmonic_tail_le J
  let A : ℝ := (4 * (J : ℝ) + 3) / 3
  let C : ℝ := 4 * (J : ℝ) + 5
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hprod : Real.exp 1 * A < C := by
    have he := Real.exp_one_lt_three
    dsimp [A, C]
    have hm := mul_lt_mul_of_pos_right he
      (by positivity : (0 : ℝ) < (4 * (J : ℝ) + 3) / 3)
    nlinarith
  have hlog := Real.strictMonoOn_log
    (show Real.exp 1 * A ∈ Set.Ioi 0 by
      exact Set.mem_Ioi.mpr (mul_pos (Real.exp_pos 1) hA))
    (show C ∈ Set.Ioi 0 by exact Set.mem_Ioi.mpr hC)
    hprod
  rw [Real.log_mul (Real.exp_ne_zero 1) hA.ne', Real.log_exp] at hlog
  dsimp [A, C] at hlog
  linarith
theorem first_block_sharpened_main_sum_le_paper_log
    (x q D : ℝ) (J : ℕ) (hx : 0 ≤ x) (hq : 0 < q)
    (hJ : (J : ℝ) ≤ D / (2 * q) - 1 / 4) :
    x / (2 * q) *
        (1 + ∑ k ∈ Finset.range J,
          (1 : ℝ) / ((k : ℝ) + 5 / 4)) ≤
      x / (2 * q) * Real.log (2 * D / q + 4) := by
  have hbase := first_block_sharpened_quarter_harmonic_sum_le J
  have harg : 4 * (J : ℝ) + 5 ≤ 2 * D / q + 4 := by
    have hid : 4 * (D / (2 * q)) = 2 * D / q := by
      field_simp [hq.ne']
      ring
    nlinarith
  have hleftpos : (0 : ℝ) < 4 * (J : ℝ) + 5 := by positivity
  have hlog := Real.log_le_log hleftpos harg
  have hcombined :
      1 + ∑ k ∈ Finset.range J,
          (1 : ℝ) / ((k : ℝ) + 5 / 4) ≤
        Real.log (2 * D / q + 4) := hbase.trans hlog
  exact mul_le_mul_of_nonneg_left hcombined (by positivity)
end TaoFivePrimes.TypeIOrdinaryAggregation
end
section
open scoped BigOperators
set_option autoImplicit false
namespace TaoFivePrimes.TypeIOrdinaryOneHoleAggregation
open TaoFivePrimes.TypeISafeOddVinogradov
noncomputable def firstTailOddDivisors (q : ℕ) : Finset ℕ :=
  (Finset.range (⌊5 * (q : ℝ) / 2⌋₊ + 1)).filter
    (fun d : ℕ => (q : ℝ) / 2 < (d : ℝ) ∧ d.Coprime 2)
def FirstTailLocationSensitiveBound : Prop :=
  ∀ (a q : ℕ) (gamma beta C B : ℝ),
    4 ≤ q → Nat.Coprime a q →
    2 * gamma = (a : ℝ) / (q : ℝ) + beta →
    |beta| ≤ 1 / (q : ℝ) ^ 2 →
    0 ≤ C → 0 ≤ B →
    (∑ d ∈ firstTailOddDivisors q,
      safeCappedCosecant (C / (d : ℝ) + B) B
        (Real.pi * gamma * (d : ℝ))) ≤
      C / (q : ℝ) +
        B * ((2 / Real.pi) * (q : ℝ) * Real.log (4 * (q : ℝ)) +
          4 * (q : ℝ))
theorem ordinary_first_tail_envelope_bound
    (h : FirstTailLocationSensitiveBound)
    (x : ℝ) (a q : ℕ) (gamma beta : ℝ)
    (hx : 1 ≤ x) (hq : 4 ≤ q) (haq : Nat.Coprime a q)
    (hgamma : 2 * gamma = (a : ℝ) / (q : ℝ) + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ d ∈ firstTailOddDivisors q,
      safeCappedCosecant
        ((1 / 2 : ℝ) * (x / (d : ℝ)) * Real.log x +
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
        (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
        (Real.pi * gamma * (d : ℝ))) ≤
      (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x +
        TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
          TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2x : 0 ≤ Real.log (2 * x) := by
    apply Real.log_nonneg
    nlinarith
  have hC : 0 ≤ (1 / 2 : ℝ) * x * Real.log x := by positivity
  have hB : 0 ≤
      TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x := by
    dsimp [TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget]
    positivity
  have hfirst := h a q gamma beta ((1 / 2 : ℝ) * x * Real.log x)
    (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
    hq haq hgamma hbeta hC hB
  calc
    (∑ d ∈ firstTailOddDivisors q,
      safeCappedCosecant
        ((1 / 2 : ℝ) * (x / (d : ℝ)) * Real.log x +
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
        (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
        (Real.pi * gamma * (d : ℝ))) =
        ∑ d ∈ firstTailOddDivisors q,
          safeCappedCosecant
            (((1 / 2 : ℝ) * x * Real.log x) / (d : ℝ) +
              TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
            (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x)
            (Real.pi * gamma * (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      congr 2
      ring
    _ ≤ ((1 / 2 : ℝ) * x * Real.log x) / (q : ℝ) +
        TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
          ((2 / Real.pi) * (q : ℝ) * Real.log (4 * (q : ℝ)) +
            4 * (q : ℝ)) := hfirst
    _ = (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x +
        TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
          TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q := by
      simp only [TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant]
      ring
theorem ordinary_block_budget_aggregation
    (x D qR : ℝ) (q J : ℕ) (initial first : ℝ) (tail : ℕ → ℝ)
    (hx : 1 ≤ x) (hqR : qR = (q : ℝ)) (hq : 4 ≤ q)
    (hJ : (J : ℝ) ≤ D / (2 * qR) - 1 / 4)
    (hinitial : initial ≤
      (1 / 2 : ℝ) *
        TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
        TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q)
    (hfirst : first ≤
      (x * Real.log x) / (2 * qR) +
        TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
          TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q)
    (htail : ∀ k ∈ Finset.range J,
      tail k ≤
        (x * Real.log x) / (2 * qR) * (1 / ((k : ℝ) + 5 / 4)) +
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
            TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) :
    initial + first + ∑ k ∈ Finset.range J, tail k ≤
      (1 / 2 : ℝ) * (x / qR) * Real.log x *
          Real.log (2 * D / qR + 4) +
        (D / (2 * qR) + 5 / 4) *
          TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q *
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x := by
  subst qR
  have hqposN : 0 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqposN
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxlog : 0 ≤ x * Real.log x := mul_nonneg hx0 hlogx
  have hB : 0 ≤
      TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x := by
    dsimp [TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2x : 0 ≤ Real.log (2 * x) := by
      apply Real.log_nonneg
      nlinarith
    positivity
  have hK : 0 ≤
      TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q := by
    dsimp [TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant]
    have hlog : 0 ≤ Real.log (4 * (q : ℝ)) := by
      apply Real.log_nonneg
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show 1 ≤ q by omega)
      nlinarith
    positivity
  have hBK : 0 ≤
      TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
        TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q :=
    mul_nonneg hB hK
  have htailSum :
      (∑ k ∈ Finset.range J, tail k) ≤
        (x * Real.log x) / (2 * (q : ℝ)) *
            (∑ k ∈ Finset.range J, 1 / ((k : ℝ) + 5 / 4)) +
          (J : ℝ) *
            (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
              TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) := by
    calc
      (∑ k ∈ Finset.range J, tail k) ≤
          ∑ k ∈ Finset.range J,
            ((x * Real.log x) / (2 * (q : ℝ)) *
                (1 / ((k : ℝ) + 5 / 4)) +
              TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
                TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) :=
        Finset.sum_le_sum htail
      _ = (x * Real.log x) / (2 * (q : ℝ)) *
            (∑ k ∈ Finset.range J, 1 / ((k : ℝ) + 5 / 4)) +
          (J : ℝ) *
            (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
              TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmain :=
    TaoFivePrimes.TypeIOrdinaryAggregation.first_block_sharpened_main_sum_le_paper_log
      (x * Real.log x) (q : ℝ) D J hxlog hqpos hJ
  have hcount :
      (J : ℝ) + 3 / 2 ≤ D / (2 * (q : ℝ)) + 5 / 4 := by
    linarith
  have hnoise := mul_le_mul_of_nonneg_right hcount hBK
  calc
    initial + first + ∑ k ∈ Finset.range J, tail k ≤
        ((1 / 2 : ℝ) *
            TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
            TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) +
          ((x * Real.log x) / (2 * (q : ℝ)) +
            TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
              TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) +
          ((x * Real.log x) / (2 * (q : ℝ)) *
              (∑ k ∈ Finset.range J, 1 / ((k : ℝ) + 5 / 4)) +
            (J : ℝ) *
              (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
                TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q)) := by
      exact add_le_add (add_le_add hinitial hfirst) htailSum
    _ = (x * Real.log x) / (2 * (q : ℝ)) *
          (1 + ∑ k ∈ Finset.range J, 1 / ((k : ℝ) + 5 / 4)) +
        ((J : ℝ) + 3 / 2) *
          (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
            TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) := by
      ring
    _ ≤ (x * Real.log x) / (2 * (q : ℝ)) *
          Real.log (2 * D / (q : ℝ) + 4) +
        (D / (2 * (q : ℝ)) + 5 / 4) *
          (TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x *
            TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q) :=
      add_le_add hmain hnoise
    _ = (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * D / (q : ℝ) + 4) +
        (D / (2 * (q : ℝ)) + 5 / 4) *
          TaoFivePrimes.TypeIOrdinaryAggregation.oddVinogradovBlockConstant q *
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget x := by
      ring
end TaoFivePrimes.TypeIOrdinaryOneHoleAggregation
end
section
open scoped BigOperators
set_option autoImplicit false
namespace TaoFivePrimes.TypeIFirstTailLocationSensitive
open TaoFivePrimes.TypeISharpVinogradov
theorem safeCappedCosecant_eq_authoritative (A B phase : ℝ) :
    safeCappedCosecant A B phase =
      TaoFivePrimes.TypeISafeOddVinogradov.safeCappedCosecant A B phase := by
  rfl
theorem sharpFirstTailPoint_odd (q j : ℕ) : Odd (firstTailPoint q j) := by
  exact ⟨firstTailOffset q + j, by simp [firstTailPoint]⟩
theorem sharpFirstTailPoint_lower
    (q j : ℕ) (_hq : 4 ≤ q) :
    q < 2 * firstTailPoint q j := by
  unfold firstTailPoint firstTailOffset
  omega
theorem sharpFirstTailPoint_upper
    (q j : ℕ) (_hq : 4 ≤ q) (hj : j < q) :
    2 * firstTailPoint q j ≤ 5 * q := by
  unfold firstTailPoint firstTailOffset
  omega
theorem firstTailPoint_injective (q : ℕ) :
    Function.Injective (firstTailPoint q) := by
  intro j k h
  unfold firstTailPoint at h
  omega
theorem sharpFirstTail_phase_eq
    (a q j : ℕ) (beta : ℝ) :
    ((a : ℝ) / (q : ℝ) + beta) * (firstTailPoint q j : ℝ) / 2 =
      perturbedPhase a q beta (firstTailPhi a q beta) j := by
  unfold firstTailPoint firstTailPhi perturbedPhase
  push_cast
  ring
theorem firstTail_location_sensitive_odd_phase_bound
    (a q : ℕ) (gamma beta C B : ℝ)
    (hq : 4 ≤ q) (haq : Nat.Coprime a q)
    (hgamma : 2 * gamma = (a : ℝ) / (q : ℝ) + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    (∑ j ∈ Finset.range q,
      safeCappedCosecant
        (C / (firstTailPoint q j : ℝ) + B) B
        (Real.pi * gamma * (firstTailPoint q j : ℝ))) ≤
      C / (q : ℝ) +
        B * ((2 / Real.pi) * (q : ℝ) * Real.log (4 * (q : ℝ)) +
          4 * (q : ℝ)) := by
  have h := firstTail_location_sensitive_block_bound
    a q beta C B hq haq hbeta hC hB
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have hphase := sharpFirstTail_phase_eq a q j beta
  have hgamma' : gamma = ((a : ℝ) / (q : ℝ) + beta) / 2 := by
    linarith
  rw [hgamma', ← hphase]
  ring
def firstTailOddSet (q : ℕ) : Finset ℕ :=
  (Finset.range (5 * q + 1)).filter fun d =>
    q < 2 * d ∧ 2 * d ≤ 5 * q ∧ Odd d
theorem firstTailPoint_image_eq_firstTailOddSet
    (q : ℕ) (hq : 4 ≤ q) :
    (Finset.range q).image (firstTailPoint q) = firstTailOddSet q := by
  ext d
  constructor
  · intro hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hjq : j < q := Finset.mem_range.mp hj
    have hlo := sharpFirstTailPoint_lower q j hq
    have hupp := sharpFirstTailPoint_upper q j hq hjq
    simp only [firstTailOddSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hlo, hupp, sharpFirstTailPoint_odd q j⟩
  · intro hd
    have hd' := Finset.mem_filter.mp hd
    have hlo := hd'.2.1
    have hupp := hd'.2.2.1
    rcases hd'.2.2.2 with ⟨k, hk⟩
    let j : ℕ := k - firstTailOffset q
    have hklo : firstTailOffset q ≤ k := by
      unfold firstTailOffset
      omega
    have hjq : j < q := by
      dsimp [j, firstTailOffset]
      omega
    have heq : firstTailPoint q j = d := by
      dsimp [j, firstTailPoint]
      omega
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjq, heq⟩
theorem firstTail_location_sensitive_odd_set_bound
    (a q : ℕ) (gamma beta C B : ℝ)
    (hq : 4 ≤ q) (haq : Nat.Coprime a q)
    (hgamma : 2 * gamma = (a : ℝ) / (q : ℝ) + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    (∑ d ∈ firstTailOddSet q,
      safeCappedCosecant (C / (d : ℝ) + B) B
        (Real.pi * gamma * (d : ℝ))) ≤
      C / (q : ℝ) +
        B * ((2 / Real.pi) * (q : ℝ) * Real.log (4 * (q : ℝ)) +
          4 * (q : ℝ)) := by
  rw [← firstTailPoint_image_eq_firstTailOddSet q hq]
  rw [Finset.sum_image]
  · exact firstTail_location_sensitive_odd_phase_bound
      a q gamma beta C B hq haq hgamma hbeta hC hB
  · intro j hj k hk heq
    exact firstTailPoint_injective q heq
noncomputable def firstTailOddDivisors (q : ℕ) : Finset ℕ :=
  (Finset.range (⌊5 * (q : ℝ) / 2⌋₊ + 1)).filter
    (fun d : ℕ => (q : ℝ) / 2 < (d : ℝ) ∧ d.Coprime 2)
theorem firstTailOddDivisors_eq_firstTailOddSet
    (q : ℕ) (hq : 4 ≤ q) :
    firstTailOddDivisors q = firstTailOddSet q := by
  ext d
  simp only [firstTailOddDivisors, firstTailOddSet, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · intro hd
    have hfloor : d ≤ ⌊5 * (q : ℝ) / 2⌋₊ := by omega
    have hy0 : (0 : ℝ) ≤ 5 * (q : ℝ) / 2 := by positivity
    have hupperR : (d : ℝ) ≤ 5 * (q : ℝ) / 2 :=
      (Nat.le_floor_iff hy0).mp hfloor
    have hlowerR2 : (q : ℝ) < 2 * (d : ℝ) := by linarith [hd.2.1]
    have hlowerN : q < 2 * d := by exact_mod_cast hlowerR2
    have hupperN : 2 * d ≤ 5 * q := by
      exact_mod_cast (show 2 * (d : ℝ) ≤ 5 * (q : ℝ) by linarith)
    have hodd : Odd d := Nat.coprime_two_right.mp hd.2.2
    exact ⟨by omega, hlowerN, hupperN, hodd⟩
  · intro hd
    have hupperR : (d : ℝ) ≤ 5 * (q : ℝ) / 2 := by
      have hupperN := hd.2.2.1
      have hupperR2 : 2 * (d : ℝ) ≤ 5 * (q : ℝ) := by
        exact_mod_cast hupperN
      linarith
    have hfloor : d ≤ ⌊5 * (q : ℝ) / 2⌋₊ := Nat.le_floor hupperR
    have hlowerR : (q : ℝ) / 2 < (d : ℝ) := by
      have hlowerN := hd.2.1
      have hlowerR2 : (q : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hlowerN
      linarith
    have hcop : d.Coprime 2 := Nat.coprime_two_right.mpr hd.2.2.2
    exact ⟨by omega, hlowerR, hcop⟩
theorem firstTail_location_sensitive_exact_filtered_bound
    (a q : ℕ) (gamma beta C B : ℝ)
    (hq : 4 ≤ q) (haq : Nat.Coprime a q)
    (hgamma : 2 * gamma = (a : ℝ) / (q : ℝ) + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    (∑ d ∈ firstTailOddDivisors q,
      TaoFivePrimes.TypeISafeOddVinogradov.safeCappedCosecant
        (C / (d : ℝ) + B) B (Real.pi * gamma * (d : ℝ))) ≤
      C / (q : ℝ) +
        B * ((2 / Real.pi) * (q : ℝ) * Real.log (4 * (q : ℝ)) +
          4 * (q : ℝ)) := by
  rw [firstTailOddDivisors_eq_firstTailOddSet q hq]
  simpa only [← safeCappedCosecant_eq_authoritative] using
    firstTail_location_sensitive_odd_set_bound
      a q gamma beta C B hq haq hgamma hbeta hC hB
theorem firstTailLocationSensitiveBound_proved :
    TaoFivePrimes.TypeIOrdinaryOneHoleAggregation.FirstTailLocationSensitiveBound := by
  intro a q gamma beta C B hq haq hgamma hbeta hC hB
  have h := firstTail_location_sensitive_exact_filtered_bound
    a q gamma beta C B hq haq hgamma hbeta hC hB
  simpa only [firstTailOddDivisors,
    TaoFivePrimes.TypeIOrdinaryOneHoleAggregation.firstTailOddDivisors] using h
end TaoFivePrimes.TypeIFirstTailLocationSensitive
end
section
open scoped BigOperators
set_option autoImplicit false
namespace TaoFivePrimes.TypeIOrdinaryFinitePartition
def firstTailOddDivisors (M q : ℕ) : Finset ℕ :=
  (outerOddDivisors M).filter fun d => q < 2 * d ∧ 2 * d ≤ 5 * q
def laterOddDivisors (M q : ℕ) : Finset ℕ :=
  (outerOddDivisors M).filter fun d => 5 * q < 2 * d
def laterBlockIndex (q d : ℕ) : ℕ :=
  (2 * d - (5 * q + 1)) / (4 * q)
def laterBlockCount (M q : ℕ) : ℕ :=
  if 5 * q < 2 * M then laterBlockIndex q M + 1 else 0
def laterOddBlock (M q k : ℕ) : Finset ℕ :=
  (laterOddDivisors M q).filter fun d => laterBlockIndex q d = k
theorem outerOddDivisors_partition (M q : ℕ) :
    outerOddDivisors M =
      initialOddDivisors M q ∪
        (firstTailOddDivisors M q ∪ laterOddDivisors M q) := by
  ext d
  simp only [outerOddDivisors, initialOddDivisors, firstTailOddDivisors,
    laterOddDivisors, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
  constructor
  · intro hd
    by_cases h0 : 2 * d ≤ q
    · exact Or.inl ⟨hd, h0⟩
    · right
      by_cases h1 : 2 * d ≤ 5 * q
      · exact Or.inl ⟨hd, Nat.lt_of_not_ge h0, h1⟩
      · exact Or.inr ⟨hd, Nat.lt_of_not_ge h1⟩
  · rintro (h | h | h) <;> exact h.1
theorem initial_disjoint_firstTail (M q : ℕ) :
    Disjoint (initialOddDivisors M q) (firstTailOddDivisors M q) := by
  rw [Finset.disjoint_left]
  intro d hd0 hd1
  simp only [initialOddDivisors, firstTailOddDivisors,
    Finset.mem_filter] at hd0 hd1
  omega
theorem initial_disjoint_later (M q : ℕ) :
    Disjoint (initialOddDivisors M q) (laterOddDivisors M q) := by
  rw [Finset.disjoint_left]
  intro d hd0 hd1
  simp only [initialOddDivisors, laterOddDivisors,
    Finset.mem_filter] at hd0 hd1
  omega
theorem firstTail_disjoint_later (M q : ℕ) :
    Disjoint (firstTailOddDivisors M q) (laterOddDivisors M q) := by
  rw [Finset.disjoint_left]
  intro d hd0 hd1
  simp only [firstTailOddDivisors, laterOddDivisors,
    Finset.mem_filter] at hd0 hd1
  omega
theorem laterBlockIndex_mono
    {q d M : ℕ} (hdM : d ≤ M) :
    laterBlockIndex q d ≤ laterBlockIndex q M := by
  unfold laterBlockIndex
  apply Nat.div_le_div_right
  omega
theorem laterBlockIndex_lt_count
    {M q d : ℕ} (_hq : 0 < q) (hd : d ∈ laterOddDivisors M q) :
    laterBlockIndex q d < laterBlockCount M q := by
  have hd' := Finset.mem_filter.mp hd
  have houter := Finset.mem_filter.mp hd'.1
  have hdM : d ≤ M := (Finset.mem_Ioc.mp houter.1).2
  have htailM : 5 * q < 2 * M := lt_of_lt_of_le hd'.2 (Nat.mul_le_mul_left 2 hdM)
  rw [laterBlockCount, if_pos htailM]
  exact Nat.lt_succ_of_le (laterBlockIndex_mono hdM)
theorem laterOddBlock_bounds
    {M q k d : ℕ} (hq : 0 < q) (hd : d ∈ laterOddBlock M q k) :
    5 * q + 4 * q * k < 2 * d ∧
      2 * d ≤ 5 * q + 4 * q * (k + 1) := by
  have hd' := Finset.mem_filter.mp hd
  have htail := (Finset.mem_filter.mp hd'.1).2
  have hindex := hd'.2
  unfold laterBlockIndex at hindex
  have hm : 0 < 4 * q := by omega
  have hloDiv : (4 * q) * ((2 * d - (5 * q + 1)) / (4 * q)) ≤
      2 * d - (5 * q + 1) := Nat.mul_div_le _ _
  have huppDiv : 2 * d - (5 * q + 1) <
      (4 * q) * ((2 * d - (5 * q + 1)) / (4 * q) + 1) := by
    exact Nat.lt_mul_div_succ _ hm
  rw [hindex] at hloDiv huppDiv
  constructor <;> omega
theorem sum_laterOddBlocks
    (M q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (laterBlockCount M q),
        ∑ d ∈ laterOddBlock M q k, f d) =
      ∑ d ∈ laterOddDivisors M q, f d := by
  unfold laterOddBlock
  exact Finset.sum_fiberwise_of_maps_to
    (fun d hd => Finset.mem_range.mpr (laterBlockIndex_lt_count hq hd)) f
theorem sum_outerOddDivisors_eq_blocks
    (M q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ d ∈ outerOddDivisors M, f d) =
      (∑ d ∈ initialOddDivisors M q, f d) +
      (∑ d ∈ firstTailOddDivisors M q, f d) +
      ∑ k ∈ Finset.range (laterBlockCount M q),
        ∑ d ∈ laterOddBlock M q k, f d := by
  rw [outerOddDivisors_partition]
  have hdis : Disjoint (initialOddDivisors M q)
      (firstTailOddDivisors M q ∪ laterOddDivisors M q) := by
    rw [Finset.disjoint_left]
    intro d hd0 hdrest
    simp only [Finset.mem_union] at hdrest
    rcases hdrest with hd1 | hd2
    · exact Finset.disjoint_left.mp (initial_disjoint_firstTail M q) hd0 hd1
    · exact Finset.disjoint_left.mp (initial_disjoint_later M q) hd0 hd2
  rw [Finset.sum_union hdis]
  rw [Finset.sum_union (firstTail_disjoint_later M q)]
  rw [sum_laterOddBlocks M q hq f]
  ring
theorem laterBlockCount_cast_le
    (M q : ℕ) (hq : 0 < q) (hMq : q ≤ 2 * M) :
    (laterBlockCount M q : ℝ) ≤
      (M : ℝ) / (2 * (q : ℝ)) - 1 / 4 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases htail : 5 * q < 2 * M
  · rw [laterBlockCount, if_pos htail]
    unfold laterBlockIndex
    have hsub : 5 * q + 1 ≤ 2 * M := by omega
    have hdiv : 4 * q * ((2 * M - (5 * q + 1)) / (4 * q)) ≤
        2 * M - (5 * q + 1) := by
      simpa only [mul_assoc] using Nat.mul_div_le (2 * M - (5 * q + 1)) (4 * q)
    have hnat : 4 * q * (((2 * M - (5 * q + 1)) / (4 * q)) + 1) ≤
        2 * M - q := by
      rw [Nat.mul_add, Nat.mul_one]
      calc
        4 * q * ((2 * M - (5 * q + 1)) / (4 * q)) + 4 * q ≤
            (2 * M - (5 * q + 1)) + 4 * q :=
          Nat.add_le_add_right hdiv (4 * q)
        _ ≤ 2 * M - q := by omega
    have hreal0 :
        (((4 * q * (((2 * M - (5 * q + 1)) / (4 * q)) + 1) : ℕ) : ℕ) : ℝ) ≤
          ((2 * M - q : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hMq' : q ≤ 2 * M := by omega
    rw [Nat.cast_sub hMq'] at hreal0
    push_cast at hreal0
    have h4qR : (0 : ℝ) < 4 * (q : ℝ) := by positivity
    have hscaled := (div_le_div_iff_of_pos_right h4qR).2 hreal0
    calc
      ((((2 * M - (5 * q + 1)) / (4 * q)) + 1 : ℕ) : ℝ) =
          (4 * (q : ℝ) *
            ((((2 * M - (5 * q + 1)) / (4 * q)) + 1 : ℕ) : ℝ)) /
              (4 * (q : ℝ)) := by field_simp
      _ ≤ (2 * (M : ℝ) - (q : ℝ)) / (4 * (q : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hscaled
      _ = (M : ℝ) / (2 * (q : ℝ)) - 1 / 4 := by
        field_simp
        ring
  · rw [laterBlockCount, if_neg htail]
    simp only [Nat.cast_zero]
    have hMqR : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hMq
    have : (1 : ℝ) / 4 ≤ (M : ℝ) / (2 * (q : ℝ)) := by
      apply (le_div_iff₀ (show (0 : ℝ) < 2 * (q : ℝ) by positivity)).2
      nlinarith
    linarith
end TaoFivePrimes.TypeIOrdinaryFinitePartition
end
section
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace TaoFivePrimes.TypeIOrdinaryFinalAssembly
open TaoFivePrimes.TypeIOuterDAssembly
open TaoFivePrimes.TypeIOuterDEnvelope
open TaoFivePrimes.TypeIOuterDReciprocalEnvelope
open TaoFivePrimes.TypeISafeOddVinogradov
open TaoFivePrimes.TypeIOrdinaryAggregation
open TaoFivePrimes.TypeIOrdinaryOneHoleAggregation
open TaoFivePrimes.TypeIOrdinaryBlockWrappers
open TaoFivePrimes.TypeIOrdinaryFinitePartition
private theorem reciprocalBudget_nonneg (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ ordinaryReciprocalBudget x := by
  unfold ordinaryReciprocalBudget
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2x : 0 ≤ Real.log (2 * x) := by
    apply Real.log_nonneg
    nlinarith
  positivity
private theorem divisorCap_nonneg
    (x : ℝ) (d : ℕ) (hx : 1 ≤ x) (hd : 0 < d) :
    0 ≤ ordinaryDivisorCap x (d : ℝ) := by
  unfold ordinaryDivisorCap
  have hdx : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hB := reciprocalBudget_nonneg x hx
  positivity
theorem outerEnvelope_nonneg
    (x alpha : ℝ) (d : ℕ) (hx : 1 ≤ x) (hd : 0 < d) :
    0 ≤ outerEnvelope x alpha d := by
  unfold outerEnvelope
  exact safeCappedCosecant_nonneg
    (divisorCap_nonneg x d hx hd) (reciprocalBudget_nonneg x hx)
private theorem firstTail_subset_full (M q : ℕ) :
    TaoFivePrimes.TypeIOrdinaryFinitePartition.firstTailOddDivisors M q ⊆
      TaoFivePrimes.TypeIOrdinaryOneHoleAggregation.firstTailOddDivisors q := by
  intro d hd
  have hp := Finset.mem_filter.mp hd
  have ho := Finset.mem_filter.mp hp.1
  have hr := Finset.mem_Ioc.mp ho.1
  simp only [TaoFivePrimes.TypeIOrdinaryOneHoleAggregation.firstTailOddDivisors,
    Finset.mem_filter, Finset.mem_range]
  have hupperR : (d : ℝ) ≤ 5 * (q : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast (show d * 2 ≤ 5 * q by simpa [Nat.mul_comm] using hp.2.2)
  have hfloor : d ≤ ⌊5 * (q : ℝ) / 2⌋₊ :=
    Nat.le_floor hupperR
  have hlowerR : (q : ℝ) / 2 < (d : ℝ) := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast (show q < d * 2 by simpa [Nat.mul_comm] using hp.2.1)
  exact ⟨by omega, hlowerR, ho.2⟩
private theorem laterBlock_subset_full
    (M q k : ℕ) (hq : 0 < q) :
    TaoFivePrimes.TypeIOrdinaryFinitePartition.laterOddBlock M q k ⊆
      TaoFivePrimes.TypeIOrdinaryBlockWrappers.laterOddDivisors q k := by
  intro d hd
  have hb :=
    TaoFivePrimes.TypeIOrdinaryFinitePartition.laterOddBlock_bounds hq hd
  have hp := Finset.mem_filter.mp hd
  have ht := Finset.mem_filter.mp hp.1
  have ho := Finset.mem_filter.mp ht.1
  have hodd := ho.2
  simp only [TaoFivePrimes.TypeIOrdinaryBlockWrappers.laterOddDivisors,
    Finset.mem_filter, Finset.mem_range]
  have hlower : laterBlockLower q k < (d : ℝ) := by
    unfold laterBlockLower
    have hbR : ((5 * q + 4 * q * k : ℕ) : ℝ) < ((2 * d : ℕ) : ℝ) := by
      exact_mod_cast hb.1
    push_cast at hbR ⊢
    nlinarith
  have hupper : (d : ℝ) ≤ laterBlockUpper q k := by
    unfold laterBlockUpper laterBlockLower
    have hbR : ((2 * d : ℕ) : ℝ) ≤
        ((5 * q + 4 * q * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hb.2
    push_cast at hbR ⊢
    nlinarith
  have hupper0 : 0 ≤ laterBlockUpper q k := by
    unfold laterBlockUpper laterBlockLower
    positivity
  have hfloor : d ≤ ⌊laterBlockUpper q k⌋₊ :=
    Nat.le_floor hupper
  exact ⟨by omega, hlower, hodd⟩
/-- The sharp initial half block `2d ≤ q`: the pointwise bound at the
Vinogradov sharp form. -/
theorem initialHalfBlockBound_proved : InitialHalfBlockBound := by
  intro x a q M gamma beta hx hq haq hgamma hbeta
  let B : ℝ := ordinaryReciprocalBudget x
  have hB0 : 0 ≤ B := by
    dsimp [B, ordinaryReciprocalBudget]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2x : 0 ≤ Real.log (2 * x) := by
      apply Real.log_nonneg
      nlinarith
    positivity
  have hq0N : 0 < q := by omega
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0N
  let M' : ℕ := min M (q / 2)
  have hM'le : M' ≤ q / 2 := by
    dsimp [M']
    exact Nat.min_le_right M (q / 2)
  have hM'q : 2 * M' ≤ q := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hM'le
    omega
  have hM'R : (2 : ℝ) * (M' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hM'q
  have hwidth : 2 * ((M' : ℤ) : ℝ) + 1 ≤ 2 * (q : ℝ) := by
    have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    push_cast
    linarith
  change (∑ d ∈ initialOddDivisors M q,
      safeCap (ordinaryDivisorCap x (d : ℝ)) B (Real.pi * gamma * (d : ℝ))) ≤
    (1 / 2 : ℝ) * B * oddVinogradovBlockConstant q
  have key : ∀ d ∈ initialOddDivisors M q,
      safeCap (ordinaryDivisorCap x (d : ℝ)) B (Real.pi * gamma * (d : ℝ)) ≤
        TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ) := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    obtain ⟨hdout, hd2q⟩ := hdmem
    have hdout' := Finset.mem_filter.mp hdout
    obtain ⟨hdIoc, _hcop⟩ := hdout'
    have hdIoc' := Finset.mem_Ioc.mp hdIoc
    obtain ⟨_hdpos, _hdM⟩ := hdIoc'
    have hd2R : (d : ℝ) * 2 ≤ (q : ℝ) := by
      exact_mod_cast (show d * 2 ≤ q by omega)
    have hnd : ¬ ((q : ℤ) ∣ ((a * d : ℕ) : ℤ)) := by
      intro hdiv
      have hdivN : q ∣ a * d := (Int.natCast_dvd_natCast).mp hdiv
      have hdivN' : q ∣ d * a := by rwa [mul_comm] at hdivN
      have hq_dvd : q ∣ d := haq.symm.dvd_of_dvd_mul_right hdivN'
      have hq_le_d : q ≤ d := Nat.le_of_dvd (by omega) hq_dvd
      omega
    have hkey : 2 * (d : ℝ) * gamma = ((a * d : ℕ) : ℝ) / (q : ℝ) + (d : ℝ) * beta := by
      push_cast
      linear_combination (d : ℝ) * hgamma
    have hrd2 := TaoFivePrimesTypeISharpAux.rdist_two_gamma_ge a d q gamma beta
      hq0N hbeta hnd hd2R hkey
    have hsin2 : 1 / (q : ℝ) ≤
        |Real.sin (Real.pi * (2 * (d : ℝ) * gamma))| := by
      have h := TaoFivePrimesTypeISharpAux.two_rdist_le_abs_sin (2 * (d : ℝ) * gamma)
      have h2 := mul_le_mul_of_nonneg_left hrd2 (by norm_num : (0 : ℝ) ≤ 2)
      have h3 : 2 * (1 / (2 * (q : ℝ))) = 1 / (q : ℝ) := by
        field_simp
      linarith
    have harg : Real.pi * (2 * (d : ℝ) * gamma) =
        2 * (Real.pi * gamma * (d : ℝ)) := by ring
    have habs : |Real.sin (Real.pi * (2 * (d : ℝ) * gamma))| ≤
        2 * |Real.sin (Real.pi * gamma * (d : ℝ))| := by
      rw [harg, Real.sin_two_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.abs_cos_le_one (Real.pi * gamma * (d : ℝ)),
        abs_nonneg (Real.sin (Real.pi * gamma * (d : ℝ)))]
    have hsin1 : 1 / (2 * (q : ℝ)) ≤
        |Real.sin (Real.pi * gamma * (d : ℝ))| := by
      have h1' : (1 / (q : ℝ)) / 2 ≤
          |Real.sin (Real.pi * (2 * (d : ℝ) * gamma))| / 2 :=
        div_le_div_of_nonneg_right hsin2 (by norm_num : (0 : ℝ) ≤ 2)
      have h2' : |Real.sin (Real.pi * (2 * (d : ℝ) * gamma))| / 2 ≤
          |Real.sin (Real.pi * gamma * (d : ℝ))| := by
        have h3' : (2 * |Real.sin (Real.pi * gamma * (d : ℝ))|) / 2 =
            |Real.sin (Real.pi * gamma * (d : ℝ))| := by ring
        linarith [div_le_div_of_nonneg_right habs (by norm_num : (0 : ℝ) ≤ 2), h3']
      have hh : (1 / (q : ℝ)) / 2 = 1 / (2 * (q : ℝ)) := by
        rw [div_div, mul_comm]
      linarith
    have hsin_ne : Real.sin (Real.pi * gamma * (d : ℝ)) ≠ 0 := by
      intro hzero
      have hpos : 0 < 1 / (2 * (q : ℝ)) := by positivity
      rw [hzero, abs_zero] at hsin1
      linarith
    have hy : B / |Real.sin (Real.pi * gamma * (d : ℝ))| ≤ 2 * (q : ℝ) * B := by
      have hs : 0 < |Real.sin (Real.pi * gamma * (d : ℝ))| :=
        lt_of_lt_of_le (by positivity) hsin1
      rw [div_le_iff₀ hs]
      have hmul := mul_le_mul_of_nonneg_right hsin1
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0.le) hB0)
      have hL : (1 / (2 * (q : ℝ))) * (2 * (q : ℝ) * B) = B := by
        field_simp
      have hR : (2 * (q : ℝ) * B) *
          |Real.sin (Real.pi * gamma * (d : ℝ))| =
          |Real.sin (Real.pi * gamma * (d : ℝ))| * (2 * (q : ℝ) * B) := by ring
      linarith
    have hsin_ne2 : Real.sin (Real.pi * gamma * ((d : ℤ) : ℝ) + 0) ≠ 0 := by
      simpa using hsin_ne
    unfold safeCap TaoFivePrimes.TypeISafeOddVinogradov.safeCappedCosecant
      TaoFivePrimesVinogradovSharp.vmin
    rw [if_neg hsin_ne, if_neg hsin_ne2, add_zero]
    push_cast
    rw [min_eq_right hy]
    exact min_le_right _ _
  have hsum1 : (∑ d ∈ initialOddDivisors M q,
        safeCap (ordinaryDivisorCap x (d : ℝ)) B (Real.pi * gamma * (d : ℝ))) ≤
      ∑ d ∈ initialOddDivisors M q,
        TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ) :=
    Finset.sum_le_sum key
  have hsub : initialOddDivisors M q ⊆
      (Finset.Icc 1 M').filter (fun d => d.Coprime 2) := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    obtain ⟨hdout, hd2q⟩ := hdmem
    have hdout' := Finset.mem_filter.mp hdout
    obtain ⟨hdIoc, hcop⟩ := hdout'
    have hdIoc' := Finset.mem_Ioc.mp hdIoc
    obtain ⟨hdpos, hdM⟩ := hdIoc'
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, hcop⟩
    have hdM' : d ≤ M' := by
      dsimp [M']
      exact le_min hdM (by omega)
    exact hdM'
  have hsum2 : (∑ d ∈ initialOddDivisors M q,
        TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ)) ≤
      ∑ d ∈ (Finset.Icc 1 M').filter (fun d => d.Coprime 2),
        TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    exact TaoFivePrimesVinogradovSharp.vmin_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0.le) hB0) hB0 (d : ℤ)
  have hfil : (Finset.Icc 1 M').filter (fun d => d.Coprime 2) =
      (Finset.Icc 1 M').filter (fun d => Odd d) := by
    apply Finset.filter_congr
    intro d _
    exact Nat.coprime_two_right
  have hv : TaoFivePrimesVinogradovSharp.oddBlockBound q (2 * (q : ℝ) * B) B gamma 0
      (-(M' : ℝ) - 1) (M' : ℝ) := by
    intro hw
    simpa [TaoFivePrimesVinogradovSharp.vRhs] using
      TaoFivePrimes.vinogradov_odd_sharp B hB0 q hq0N (2 * (q : ℝ) * B) gamma beta 0
        (-(M' : ℝ) - 1) (M' : ℝ) (a : ℤ)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0.le) hB0)
        (by simpa using haq) (by simpa using hgamma) hbeta hw
  calc (∑ d ∈ initialOddDivisors M q,
        safeCap (ordinaryDivisorCap x (d : ℝ)) B (Real.pi * gamma * (d : ℝ)))
      ≤ ∑ d ∈ initialOddDivisors M q,
          TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ) := hsum1
    _ ≤ ∑ d ∈ (Finset.Icc 1 M').filter (fun d => d.Coprime 2),
          TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ) := hsum2
    _ = ∑ d ∈ (Finset.Icc 1 M').filter (fun d => Odd d),
          TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 (d : ℤ) := by
        rw [hfil]
    _ = ∑ z ∈ (Finset.Icc (1 : ℤ) (M' : ℤ)).filter (fun z => Odd z),
          TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 z :=
        TaoFivePrimesVinogradovSharp.sum_nat_odd_eq_int_odd M'
          (fun z => TaoFivePrimesVinogradovSharp.vmin (2 * (q : ℝ) * B) B gamma 0 z)
    _ ≤ 2 * (q : ℝ) * B + (1 / Real.pi) * B * (q : ℝ) * Real.log (4 * (q : ℝ)) :=
        TaoFivePrimesVinogradovSharp.odd_symm_min_sum_le q (2 * (q : ℝ) * B) B gamma
          (M' : ℤ) hwidth hv
    _ = (1 / 2 : ℝ) * B * oddVinogradovBlockConstant q := by
        unfold oddVinogradovBlockConstant
        ring

/-- **Paper-constant form of the sharp Type I block summation** (natural `a`),
with the initial half block supplied by `initialHalfBlockBound_proved`. -/
theorem outerEnvelopeSum_le_paper_nat
    (x alpha beta U V : ℝ) (a q : ℕ)
    (hq : 4 ≤ q) (haq : Nat.Coprime a q)
    (halpha : 4 * alpha = (a : ℝ) / (q : ℝ) + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (hU40 : 40 ≤ U) (hV40 : 40 ≤ V)
    (hUx : U < x) (hVx : V < x)
    (hUV : U * V ≤ x / 4) (hUV2 : x ≤ U * V ^ 2) :
    (∑ d ∈ outerOddDivisors ⌊U * V⌋₊, outerEnvelope x alpha d) ≤
      0.5 * (x / (q : ℝ)) * Real.log x *
          Real.log (2 * U * V / (q : ℝ) + 4) +
        0.89 * (U * V + (5 / 2 : ℝ) * (q : ℝ)) *
          (8 + Real.log (q : ℝ)) * Real.log (2 * x) := by
  let M : ℕ := ⌊U * V⌋₊
  let gamma : ℝ := 2 * alpha
  let B : ℝ := ordinaryReciprocalBudget x
  let K : ℝ := oddVinogradovBlockConstant q
  let f : ℕ → ℝ := fun d => outerEnvelope x alpha d
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hq0N : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0N
  have hgamma : 2 * gamma = (a : ℝ) / (q : ℝ) + beta := by
    dsimp [gamma]
    linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    exact reciprocalBudget_nonneg x hx
  have hK : 0 ≤ K := by
    dsimp [K, oddVinogradovBlockConstant]
    have hlog : 0 ≤ Real.log (4 * (q : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      nlinarith
    positivity
  have hD0 : 0 ≤ U * V := mul_nonneg hU0 (by linarith)
  have hpartition := sum_outerOddDivisors_eq_blocks M q hq0N f
  have hinitial :
      (∑ d ∈ initialOddDivisors M q, f d) ≤ (1 / 2 : ℝ) * B * K := by
    dsimp [f, outerEnvelope, gamma, B, K]
    exact initialHalfBlockBound_proved x a q M (2 * alpha) beta hx hq haq hgamma hbeta
  have hfirstFull := ordinary_first_tail_envelope_bound
    TaoFivePrimes.TypeIFirstTailLocationSensitive.firstTailLocationSensitiveBound_proved
    x a q gamma beta hx hq haq hgamma hbeta
  have hfirst :
      (∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.firstTailOddDivisors M q,
        f d) ≤
      (x * Real.log x) / (2 * (q : ℝ)) + B * K := by
    have hsub := firstTail_subset_full M q
    have hmono :
        (∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.firstTailOddDivisors M q,
          f d) ≤
        ∑ d ∈ TaoFivePrimes.TypeIOrdinaryOneHoleAggregation.firstTailOddDivisors q,
          f d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hdBig hdSmall
      have hdmem := Finset.mem_filter.mp hdBig
      have hdposR : (0 : ℝ) < (d : ℝ) := by linarith [hdmem.2.1]
      have hdpos : 0 < d := by exact_mod_cast hdposR
      exact outerEnvelope_nonneg x alpha d hx hdpos
    calc
      _ ≤ ∑ d ∈ TaoFivePrimes.TypeIOrdinaryOneHoleAggregation.firstTailOddDivisors q,
          f d := hmono
      _ ≤ (x * Real.log x) / (2 * (q : ℝ)) + B * K := by
        dsimp [f, outerEnvelope, gamma, B, K] at hfirstFull ⊢
        unfold safeCap
        simpa [ordinaryDivisorCap, div_eq_mul_inv, mul_assoc, mul_comm,
          mul_left_comm] using hfirstFull
  have htail : ∀ k ∈ Finset.range (laterBlockCount M q),
      (∑ d ∈ laterOddBlock M q k, f d) ≤
        (x * Real.log x) / (2 * (q : ℝ)) *
            (1 / ((k : ℝ) + 5 / 4)) + B * K := by
    intro k hk
    have hsub := laterBlock_subset_full M q k hq0N
    have hmono :
        (∑ d ∈ laterOddBlock M q k, f d) ≤
          ∑ d ∈ TaoFivePrimes.TypeIOrdinaryBlockWrappers.laterOddDivisors q k,
            f d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hdBig hdSmall
      have hdmem := Finset.mem_filter.mp hdBig
      have hlower0 : 0 < laterBlockLower q k := by
        unfold laterBlockLower
        positivity
      have hdposR : (0 : ℝ) < (d : ℝ) :=
        hlower0.trans hdmem.2.1
      have hdpos : 0 < d := by exact_mod_cast hdposR
      exact outerEnvelope_nonneg x alpha d hx hdpos
    have hb := later_ordinary_envelope_bound
      x a q k gamma beta hx hq haq hgamma hbeta
    calc
      _ ≤ ∑ d ∈ TaoFivePrimes.TypeIOrdinaryBlockWrappers.laterOddDivisors q k,
          f d := hmono
      _ ≤ (x * Real.log x) / (2 * (q : ℝ)) *
            (1 / ((k : ℝ) + 5 / 4)) + B * K := by
        dsimp [f, outerEnvelope, gamma, B, K] at hb ⊢
        exact hb
  have hraw :
      (∑ d ∈ outerOddDivisors M, f d) ≤
        (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
            Real.log (2 * (U * V) / (q : ℝ) + 4) +
          ((U * V) / (2 * (q : ℝ)) + 5 / 4) * K * B := by
    by_cases hqM : q ≤ 2 * M
    · have hJ0 := laterBlockCount_cast_le M q hq0N hqM
      have hMleD : (M : ℝ) ≤ U * V := by
        dsimp [M]
        exact Nat.floor_le hD0
      have hJ : (laterBlockCount M q : ℝ) ≤
          (U * V) / (2 * (q : ℝ)) - 1 / 4 := by
        have hmono := div_le_div_of_nonneg_right hMleD (by positivity :
          (0 : ℝ) ≤ 2 * (q : ℝ))
        linarith
      have hblocks := ordinary_block_budget_aggregation
        x (U * V) (q : ℝ) q (laterBlockCount M q)
        (∑ d ∈ initialOddDivisors M q, f d)
        (∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.firstTailOddDivisors M q,
          f d)
        (fun k => ∑ d ∈ laterOddBlock M q k, f d)
        hx rfl hq hJ hinitial hfirst htail
      rw [hpartition]
      exact hblocks
    · have hallInitial : outerOddDivisors M = initialOddDivisors M q := by
        ext d
        simp only [TaoFivePrimes.TypeIOrdinaryFinitePartition.initialOddDivisors,
          Finset.mem_filter]
        constructor
        · intro hd
          have hr := Finset.mem_filter.mp hd
          have hdM := (Finset.mem_Ioc.mp hr.1).2
          exact ⟨hd, by omega⟩
        · exact fun hd => hd.1
      rw [hallInitial]
      have hmainNonneg :
          0 ≤ (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
            Real.log (2 * (U * V) / (q : ℝ) + 4) := by
        have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
        have hquot : 0 ≤ 2 * (U * V) / (q : ℝ) := by positivity
        have harg : 1 ≤ 2 * (U * V) / (q : ℝ) + 4 := by linarith
        have hlogarg : 0 ≤ Real.log (2 * (U * V) / (q : ℝ) + 4) :=
          Real.log_nonneg harg
        positivity
      have hcoef : (1 / 2 : ℝ) ≤ (U * V) / (2 * (q : ℝ)) + 5 / 4 := by
        have hquot : 0 ≤ (U * V) / (2 * (q : ℝ)) := by positivity
        linarith
      have hBK : 0 ≤ B * K := mul_nonneg hB hK
      have hnoise := mul_le_mul_of_nonneg_right hcoef hBK
      calc
        (∑ d ∈ initialOddDivisors M q, f d) ≤ (1 / 2 : ℝ) * B * K := hinitial
        _ ≤ ((U * V) / (2 * (q : ℝ)) + 5 / 4) * K * B := by
          calc
            (1 / 2 : ℝ) * B * K = (1 / 2 : ℝ) * (B * K) := by ring
            _ ≤ ((U * V) / (2 * (q : ℝ)) + 5 / 4) * (B * K) := hnoise
            _ = ((U * V) / (2 * (q : ℝ)) + 5 / 4) * K * B := by ring
        _ ≤ (1 / 2 : ℝ) * (x / (q : ℝ)) * Real.log x *
              Real.log (2 * (U * V) / (q : ℝ) + 4) +
            ((U * V) / (2 * (q : ℝ)) + 5 / 4) * K * B :=
          le_add_of_nonneg_left hmainNonneg
  have hpaper := raw_ordinary_typeI_bound_implies_paper_constants
    (∑ d ∈ outerOddDivisors M, f d) x (U * V) q hx hD0 hq1 hraw
  simpa only [mul_assoc] using hpaper
end TaoFivePrimes.TypeIOrdinaryFinalAssembly
end
end

/-- The divisor sets of the statement and of the ordinary finite partition agree. -/
theorem theorem51Divisors_eq_outerOddDivisors (U V : ℝ) :
    TaoFivePrimes.theorem51Divisors U V =
      TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors ⌊U * V⌋₊ := by
  ext d
  simp only [TaoFivePrimes.theorem51Divisors,
    TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- `outerEnvelope` is even in the phase parameter. -/
theorem outerEnvelope_neg_alpha (x alpha : ℝ) (d : ℕ) :
    TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x (-alpha) d =
      TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x alpha d := by
  unfold TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope
    TaoFivePrimes.TypeIOrdinaryFinalAssembly.safeCap
    TaoFivePrimes.TypeISafeOddVinogradov.safeCappedCosecant
  have harg : Real.pi * (2 * (-alpha)) * (d : ℝ) =
      -(Real.pi * (2 * alpha) * (d : ℝ)) := by ring
  rw [harg, Real.sin_neg, abs_neg]
  simp only [neg_eq_zero]

/-- Pointwise envelope + odd divisor summation. -/
theorem theorem51TypeI_le_outerEnvelope_sum
    (x alpha U V : ℝ) (c : ℕ → ℂ)
    (hx : 0 < x) (hU40 : 40 ≤ U) (hV40 : 40 ≤ V)
    (hUx : U < x) (hVx : V < x) (hUV : U * V ≤ x / 4) (hUV2 : x ≤ U * V ^ 2)
    (hc : ∀ d ∈ TaoFivePrimes.theorem51Divisors U V, ‖c d‖ ≤ 1) :
    TaoFivePrimes.theorem51TypeI x alpha U V c ≤
      ∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors ⌊U * V⌋₊,
        TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x alpha d := by
  let F : ℕ → ℝ := fun d => ‖∑' n : ℤ,
    (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + c d * (Real.log d : ℂ)) *
      (TaoFivePrimes.eta0 (d * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
      TaoFivePrimes.expCircle (alpha * d * ((2 * n + 1 : ℤ) : ℝ))‖
  change (∑ d ∈ TaoFivePrimes.theorem51Divisors U V, F d) ≤
    ∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors ⌊U * V⌋₊,
      TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x alpha d
  calc (∑ d ∈ TaoFivePrimes.theorem51Divisors U V, F d)
      ≤ ∑ d ∈ TaoFivePrimes.theorem51Divisors U V,
          TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x alpha d := by
        apply Finset.sum_le_sum
        intro d hd
        have h := TaoFivePrimes.theorem51_typeI_pointwise_envelope x alpha U V hx hU40
          hV40 hUx hVx hUV hUV2 c hc d hd
        simpa [F, TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope,
          TaoFivePrimes.TypeIOrdinaryFinalAssembly.safeCap,
          TaoFivePrimes.TypeISafeOddVinogradov.safeCappedCosecant,
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryDivisorCap,
          TaoFivePrimes.TypeIOrdinaryAggregation.ordinaryReciprocalBudget] using h
    _ = ∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors ⌊U * V⌋₊,
          TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x alpha d := by
        rw [theorem51Divisors_eq_outerOddDivisors U V]

/-- Sharp Type I envelope for target
`71275065-0ae3-45b1-9749-c3f91c28b93e`: the summation is the sharp one, with
no additive `4` inside the first logarithm. -/
theorem solution
    (x alpha beta : ℝ) (a : ℤ) (q : ℕ) (hq : 4 ≤ q)
    (haq : Nat.Coprime a.natAbs q)
    (halpha : 4 * alpha = (a : ℝ) / q + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (U V : ℝ) (hU40 : 40 ≤ U) (hV40 : 40 ≤ V) (hUx : U < x) (hVx : V < x)
    (hUV : U * V ≤ x / 4) (hUV2 : x ≤ U * V ^ 2)
    (c : ℕ → ℂ) (hc : ∀ d ∈ TaoFivePrimes.theorem51Divisors U V, ‖c d‖ ≤ 1) :
    TaoFivePrimes.theorem51TypeI x alpha U V c ≤
      0.5 * (x / q) * Real.log x * Real.log (2 * U * V / q + 4)
        + 0.89 * (U * V + (5 / 2) * q) * (8 + Real.log q) * Real.log (2 * x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hsum := theorem51TypeI_le_outerEnvelope_sum x alpha U V c hx0 hU40 hV40
    hUx hVx hUV hUV2 hc
  by_cases ha : 0 ≤ a
  · have hcast : ((a.natAbs : ℕ) : ℝ) = (a : ℝ) := by
      have h1 : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg ha
      calc ((a.natAbs : ℕ) : ℝ) = (((a.natAbs : ℕ) : ℤ) : ℝ) := by simp
        _ = (a : ℝ) := by rw [h1]
    have halpha' : 4 * alpha = ((a.natAbs : ℕ) : ℝ) / (q : ℝ) + beta := by
      rw [hcast]
      exact halpha
    exact hsum.trans (TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelopeSum_le_paper_nat x alpha beta U V a.natAbs q hq haq
      halpha' hbeta hU40 hV40 hUx hVx hUV hUV2)
  · push_neg at ha
    have hcast : ((a.natAbs : ℕ) : ℝ) = -(a : ℝ) := by
      have h1 : ((a.natAbs : ℕ) : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt ha)
      calc ((a.natAbs : ℕ) : ℝ) = (((a.natAbs : ℕ) : ℤ) : ℝ) := by simp
        _ = ((-a : ℤ) : ℝ) := by rw [h1]
        _ = -(a : ℝ) := by simp
    have halpha' : 4 * (-alpha) = ((a.natAbs : ℕ) : ℝ) / (q : ℝ) + (-beta) := by
      rw [hcast]
      linear_combination (-1) * halpha
    have hbeta' : |(-beta)| ≤ 1 / (q : ℝ) ^ 2 := by simpa using hbeta
    have hsum2 := TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelopeSum_le_paper_nat x (-alpha) (-beta) U V a.natAbs q hq
      haq halpha' hbeta' hU40 hV40 hUx hVx hUV hUV2
    have heven :
        (∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors ⌊U * V⌋₊,
            TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x (-alpha) d) =
          ∑ d ∈ TaoFivePrimes.TypeIOrdinaryFinitePartition.outerOddDivisors ⌊U * V⌋₊,
            TaoFivePrimes.TypeIOrdinaryFinalAssembly.outerEnvelope x alpha d :=
      Finset.sum_congr rfl (fun d _ => outerEnvelope_neg_alpha x alpha d)
    rw [heven] at hsum2
    exact hsum.trans hsum2
