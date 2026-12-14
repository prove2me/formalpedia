-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_8_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:52.025477+00:00
-- url     : https://prove2.me/submissions/ae570aa8-de94-4e7c-b6ea-a73d37b2b76c

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_2a.hex_a6.Def_RamanujanLostNotebook_PartI_ch06_ch6Mu
import Definitions.hex_c4.hex_89.Def_RamanujanLostNotebook_PartI_ch06_ch6PeriodicDen
import Definitions.hex_42.hex_9d.Def_RamanujanLostNotebook_PartI_ch06_ch6PeriodicNum
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_8_2`

Title: Corrected elementary periodic fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.8.2, p. 174, eq. (6.8.3)–(6.8.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology
open scoped BigOperators

noncomputable section

/-- The generalized Fibonacci sequence attached to `a > 0`. -/
def e682F (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => a * e682F a (j + 1) + e682F a j

/-- The generalized Fibonacci sequence is positive from index 1. -/
lemma e682F_pos (a : ℝ) (ha : 0 < a) : ∀ j : ℕ, 1 ≤ j → 0 < e682F a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases j with _ | j
    · omega
    rcases j with _ | j
    · simp [e682F]
    · rcases j with _ | j
      · simp [e682F]; exact ha
      · rw [e682F]
        have h1 : 0 < e682F a (j+2) := ih (j+2) (by omega) (by omega)
        have h2 : 0 < e682F a (j+1) := ih (j+1) (by omega) (by omega)
        exact add_pos (mul_pos ha h1) h2

/-- The closed form of the generalized Fibonacci sequence. -/
lemma e682F_eq (a : ℝ) (ha : 0 < a) (j : ℕ) :
    e682F a j = (Real.sqrt (a^2+4))⁻¹ *
      (((a + Real.sqrt (a^2+4))/2)^j - ((a - Real.sqrt (a^2+4))/2)^j) := by
  set s := Real.sqrt (a^2+4) with hs
  set rp := (a+s)/2 with hrp
  set rm := (a-s)/2 with hrm
  have hs2 : s^2 = a^2+4 := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by positivity)
  have hsum : rp + rm = a := by rw [hrp, hrm]; ring
  have hprod : rp * rm = -1 := by rw [hrp, hrm]; nlinarith [hs2]
  have hrp2 : rp^2 = a*rp + 1 := by nlinarith [hsum, hprod]
  have hrm2 : rm^2 = a*rm + 1 := by nlinarith [hsum, hprod]
  have hpow : ∀ j, rp^(j+2) = a*rp^(j+1) + rp^j := by
    intro j
    have h : rp^(j+2) = rp^j * rp^2 := by rw [pow_add]
    rw [h, hrp2, pow_succ]
    ring
  have hmpow : ∀ j, rm^(j+2) = a*rm^(j+1) + rm^j := by
    intro j
    have h : rm^(j+2) = rm^j * rm^2 := by rw [pow_add]
    rw [h, hrm2, pow_succ]
    ring
  have hmain : ∀ j, e682F a j = (rp^j - rm^j)/s := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases j with _ | j
      · simp [e682F]
      rcases j with _ | j
      · simp [e682F]
        field_simp [hs0.ne']
        rw [hrp, hrm]
        ring
      · rw [e682F, ih (j+1) (by omega), ih j (by omega)]
        rw [hpow j, hmpow j]
        field_simp [hs0.ne']
        ring
  rw [hmain j]
  rw [hrp, hrm, hs]
  ring

/-- `ch6Mu a j` is the reciprocal of the generalized Fibonacci value. -/
lemma e682Mu_eq (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j) :
    ch6Mu a j = (e682F a j)⁻¹ := by
  rw [ch6Mu, e682F_eq a ha j]
  rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The period matrix entries. -/
def e682A (a b c : ℝ) (n : ℕ) : ℝ := e682F a n
def e682B (a b c : ℝ) (n : ℕ) : ℝ := b * e682F a (n-1) + c * e682F a n
def e682C (a b c : ℝ) (n : ℕ) : ℝ := e682F a (n+1)
def e682D (a b c : ℝ) (n : ℕ) : ℝ := b * e682F a n + c * e682F a (n+1)

/-- The positive fixed point of the period Möbius map. -/
def e682Z (a b c : ℝ) (n : ℕ) : ℝ :=
  (-c + (1 - b) * ch6Mu a (n+1) / ch6Mu a n +
    Real.sqrt ((c + (1 + b) * ch6Mu a (n+1) / ch6Mu a n)^2 +
      4 * b * (-1 : ℝ)^n * ch6Mu a (n+1)^2)) / 2

/-- The negative fixed point of the period Möbius map. -/
def e682Zneg (a b c : ℝ) (n : ℕ) : ℝ :=
  (-c + (1 - b) * ch6Mu a (n+1) / ch6Mu a n -
    Real.sqrt ((c + (1 + b) * ch6Mu a (n+1) / ch6Mu a n)^2 +
      4 * b * (-1 : ℝ)^n * ch6Mu a (n+1)^2)) / 2

lemma e682_cassini (a : ℝ) (m : ℕ) :
    e682F a (m+1+1) * e682F a m - e682F a (m+1)^2 = (-1)^(m+1) := by
  induction m with
  | zero => simp [e682F]
  | succ m ih =>
    have h1 : e682F a (m+1+1+1) = a * e682F a (m+1+1) + e682F a (m+1) := rfl
    have h2 : e682F a (m+1+1) = a * e682F a (m+1) + e682F a m := rfl
    rw [h1]; rw [h2] at ih ⊢
    linear_combination (-1:ℝ) * ih

lemma e682_mu_ratio (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    ch6Mu a (n+1) / ch6Mu a n = e682F a n / e682F a (n+1) := by
  rw [e682Mu_eq a ha (n+1) (by omega), e682Mu_eq a ha n hn, inv_div_inv]

lemma e682ABCD_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    0 < e682A a b c n ∧ 0 < e682B a b c n ∧ 0 < e682C a b c n ∧ 0 < e682D a b c n := by
  have h0 : ∀ j, 0 ≤ e682F a j := by
    intro j; rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [e682F]
    · exact (e682F_pos a ha j hj).le
  have hn1 := e682F_pos a ha n hn
  have hn2 := e682F_pos a ha (n+1) (by omega)
  exact ⟨hn1, add_pos_of_nonneg_of_pos (mul_nonneg hb.le (h0 _)) (mul_pos hc hn1), hn2,
    add_pos (mul_pos hb hn1) (mul_pos hc hn2)⟩

lemma e682Z_eq (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    e682Z a b c n = ((e682A a b c n - e682D a b c n) / e682C a b c n +
      Real.sqrt (((e682A a b c n - e682D a b c n) / e682C a b c n)^2 +
        4 * (e682B a b c n / e682C a b c n))) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hF2 : e682F a (m+1+1) ≠ 0 := (e682F_pos a ha _ (by omega)).ne'
  have hcas := e682_cassini a m
  unfold e682Z
  rw [mul_div_assoc, mul_div_assoc, e682_mu_ratio a ha (m+1) (by omega),
    e682Mu_eq a ha (m+1+1) (by omega), ← hcas]
  congr 2
  · simp only [e682A, e682C, e682D]; field_simp; ring
  · congr 1
    simp only [e682A, e682B, e682C, e682D, Nat.add_sub_cancel]; field_simp; ring

lemma e682_roots (A B C D e s : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (he : e = (A - D) / C) (hs : s = Real.sqrt (e^2 + 4 * (B / C))) :
    (e - s)/2 < 0 ∧ (e - s)/2 < (e + s)/2 ∧
    C*((e+s)/2)^2 + (D - A)*((e+s)/2) - B = 0 ∧ C*((e-s)/2)^2 + (D - A)*((e-s)/2) - B = 0 ∧
    |A - C*((e+s)/2)| < A - C*((e-s)/2) := by
  have hBC : 0 < B / C := div_pos hB hC
  have hs2 : s^2 = e^2 + 4*(B/C) := by
    rw [hs]; exact Real.sq_sqrt (add_nonneg (sq_nonneg e) (by linarith))
  have hs0 : 0 < s := by
    rw [hs]; exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg e) (by linarith))
  have hlt : e^2 < s^2 := by rw [hs2]; nlinarith [hBC]
  obtain ⟨he1, he2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq hlt hs0.le)
  have hCe : C * e = A - D := by rw [he]; field_simp [hC.ne']
  have hCb : C * (B / C) = B := by field_simp [hC.ne']
  have hCs : 0 < C * s := mul_pos hC hs0
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · linear_combination (C/4) * hs2 + ((e+s)/2) * hCe + hCb
  · linear_combination (C/4) * hs2 + ((e-s)/2) * hCe + hCb
  · have h1 : A - C*((e+s)/2) = (A + D - C*s)/2 := by linear_combination (-1/2:ℝ) * hCe
    have h2 : A - C*((e-s)/2) = (A + D + C*s)/2 := by linear_combination (-1/2:ℝ) * hCe
    rw [h1, h2, abs_lt]; constructor <;> linarith

/-- Generic real Möbius contraction toward the attracting fixed point. -/
lemma e682_mob (A B C D z w : ℝ) (hC : 0 < C) (hD : 0 < D) (hw : w < 0) (hzw : w < z)
    (hz : C * z ^ 2 + (D - A) * z - B = 0) (hw' : C * w ^ 2 + (D - A) * w - B = 0)
    (hρ : |A - C * z| < A - C * w) (N : ℕ) (hN : 0 < N) (r : ℕ → ℝ) (hr0 : ∀ j, 0 ≤ r j)
    (hstep : ∀ j, r (j + N) = (A * r j + B) / (C * r j + D)) :
    Tendsto r atTop (𝓝 z) := by
  have hAw : 0 < A - C * w := lt_of_le_of_lt (abs_nonneg _) hρ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = (A - C*z)/(A - C*w) := ⟨_, rfl⟩
  have hρ1 : |ρ| < 1 := by rw [hρdef, abs_div, abs_of_pos hAw, div_lt_one hAw]; exact hρ
  have key : ∀ x, 0 ≤ x → ((A*x+B)/(C*x+D) - z) / ((A*x+B)/(C*x+D) - w)
      = ρ * ((x - z)/(x - w)) := by
    intro x hx
    have hQ : C*x + D ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hC.le hx) hD).ne'
    have hmz : (A*x+B)/(C*x+D) - z = (A - C*z)*(x - z)/(C*x+D) := by
      rw [eq_div_iff hQ, sub_mul, div_mul_cancel₀ _ hQ]; linear_combination (-1:ℝ) * hz
    have hmw : (A*x+B)/(C*x+D) - w = (A - C*w)*(x - w)/(C*x+D) := by
      rw [eq_div_iff hQ, sub_mul, div_mul_cancel₀ _ hQ]; linear_combination (-1:ℝ) * hw'
    rw [hmz, hmw, div_div_div_cancel_right₀ hQ, mul_div_mul_comm, hρdef]
  have iter : ∀ i k, (r (i + N*k) - z)/(r (i + N*k) - w) = ρ^k * ((r i - z)/(r i - w)) := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + N*(k+1) = (i + N*k) + N by ring, hstep, key _ (hr0 _), ih, pow_succ]; ring
  have bound : ∀ j, ‖(r j - z)/(r j - w)‖ ≤
      |ρ|^(j / N) * ∑ i ∈ Finset.range N, |(r i - z)/(r i - w)| := by
    intro j
    have h := iter (j % N) (j / N)
    rw [Nat.mod_add_div] at h
    rw [Real.norm_eq_abs, h, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (s := Finset.range N)
        (f := fun i => |(r i - z)/(r i - w)|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.mod_lt _ hN))) (pow_nonneg (abs_nonneg _) _)
  have hpow : Tendsto (fun j : ℕ => |ρ|^(j / N) *
      ∑ i ∈ Finset.range N, |(r i - z)/(r i - w)|) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg ρ) hρ1).comp
      (Nat.tendsto_div_const_atTop hN.ne')).mul_const
        (∑ i ∈ Finset.range N, |(r i - z)/(r i - w)|)
    rw [zero_mul] at h; exact h
  have hT : Tendsto (fun j => (r j - z)/(r j - w)) atTop (𝓝 0) := squeeze_zero_norm bound hpow
  have h1 : Tendsto (fun j => z - w * ((r j - z)/(r j - w))) atTop (𝓝 (z - w * 0)) :=
    tendsto_const_nhds.sub (hT.const_mul w)
  have h2 : Tendsto (fun j => 1 - (r j - z)/(r j - w)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hT
  have h3 := h1.div h2 (by norm_num)
  simp only [mul_zero, sub_zero, div_one] at h3
  refine h3.congr (fun j => ?_)
  show (z - w * ((r j - z)/(r j - w))) / (1 - (r j - z)/(r j - w)) = r j
  have hx : 0 < r j - w := by linarith [hr0 j]
  have hne : 1 - (r j - z)/(r j - w) ≠ 0 := by
    rw [one_sub_div hx.ne']; exact div_ne_zero (by intro h; linarith) hx.ne'
  have ht : (r j - z)/(r j - w) * (r j - w) = r j - z := div_mul_cancel₀ _ hx.ne'
  rw [div_eq_iff hne]
  linear_combination ht

/-! Real mirror of the continuants. -/
def e682u (b : ℝ) (n j : ℕ) : ℝ := if j % (n+1) = 0 then b else 1
def e682d (a c : ℝ) (n j : ℕ) : ℝ := if j = 0 then 0 else if j % (n+1) = 0 then c else a
def e682step (dd uu : ℝ) (s : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((s.1.2, dd * s.1.2 + uu * s.1.1), (s.2.2, dd * s.2.2 + uu * s.2.1))
def e682K (a b c : ℝ) (n : ℕ) : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((1, 0), (0, 1))
  | j + 1 => e682step (e682d a c n (j+1)) (e682u b n (j+1)) (e682K a b c n j)

lemma e682K_cast (a b c : ℝ) (n j : ℕ) :
    ch6Continuants (ch6PeriodicNum b n) (ch6PeriodicDen a c n) j =
      ((((e682K a b c n j).1.1 : ℂ), ((e682K a b c n j).1.2 : ℂ)),
       (((e682K a b c n j).2.1 : ℂ), ((e682K a b c n j).2.2 : ℂ))) := by
  induction j with
  | zero => simp [ch6Continuants, e682K, ch6PeriodicDen]
  | succ j ih =>
    have hu : ch6PeriodicNum b n (j+1) = ((e682u b n (j+1) : ℝ) : ℂ) := by
      unfold ch6PeriodicNum e682u; split_ifs <;> simp
    have hd : ch6PeriodicDen a c n (j+1) = ((e682d a c n (j+1) : ℝ) : ℂ) := by
      unfold ch6PeriodicDen e682d; split_ifs <;> simp
    rw [ch6Continuants, ih, hu, hd]
    simp only [e682K, e682step, Complex.ofReal_add, Complex.ofReal_mul]

lemma e682ud_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n j : ℕ) :
    0 < e682u b n (j+1) ∧ 0 < e682d a c n (j+1) := by
  constructor
  · unfold e682u; split_ifs <;> linarith
  · unfold e682d
    by_cases h1 : j + 1 = 0
    · omega
    · rw [if_neg h1]
      by_cases h2 : (j+1) % (n+1) = 0
      · rw [if_pos h2]; exact hc
      · rw [if_neg h2]; exact ha

lemma e682K_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n j : ℕ) :
    0 ≤ (e682K a b c n j).1.1 ∧ 0 ≤ (e682K a b c n j).1.2 ∧
    0 ≤ (e682K a b c n j).2.1 ∧ 0 < (e682K a b c n j).2.2 := by
  induction j with
  | zero => simp [e682K]
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨hu, hd⟩ := e682ud_pos a b c ha hb hc n j
    simp only [e682K, e682step]
    exact ⟨h2, add_nonneg (mul_nonneg hd.le h2) (mul_nonneg hu.le h1), h4.le,
      add_pos_of_pos_of_nonneg (mul_pos hd h4) (mul_nonneg hu.le h3)⟩

lemma e682K_fib (a b c : ℝ) (n : ℕ) : ∀ r, r + 1 ≤ n →
    e682K a b c n (r+1) = ((e682F a r, e682F a (r+1)), (e682F a (r+1), e682F a (r+1+1))) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hmod : (0+1) % (n+1) = 0+1 := Nat.mod_eq_of_lt (by omega)
    have hd : e682d a c n (0+1) = a := by unfold e682d; rw [hmod]; simp
    have hu : e682u b n (0+1) = 1 := by unfold e682u; rw [hmod]; simp
    rw [show e682K a b c n (0+1) = e682step (e682d a c n (0+1)) (e682u b n (0+1))
      (e682K a b c n 0) from rfl, hd, hu]
    simp [e682step, e682K, e682F]
  | succ r ih =>
    intro hr
    have hmod : (r+1+1) % (n+1) = r+1+1 := Nat.mod_eq_of_lt (by omega)
    have hd : e682d a c n (r+1+1) = a := by unfold e682d; rw [hmod]; simp
    have hu : e682u b n (r+1+1) = 1 := by unfold e682u; rw [hmod]; simp
    have e1 : e682F a (r+1+1) = a * e682F a (r+1) + e682F a r := rfl
    have e2 : e682F a (r+1+1+1) = a * e682F a (r+1+1) + e682F a (r+1) := rfl
    rw [show e682K a b c n (r+1+1) = e682step (e682d a c n (r+1+1)) (e682u b n (r+1+1))
      (e682K a b c n (r+1)) from rfl, ih (by omega), hd, hu]
    simp only [e682step, one_mul]
    rw [← e1, ← e2]

lemma e682K_period0 (a b c : ℝ) (n : ℕ) (hn : 0 < n) : e682K a b c n (n+1) =
    ((e682A a b c n, e682B a b c n), (e682C a b c n, e682D a b c n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hK := e682K_fib a b c (m+1) m (by omega)
  have hd : e682d a c (m+1) (m+1+1) = c := by simp [e682d]
  have hu : e682u b (m+1) (m+1+1) = b := by simp [e682u]
  rw [show e682K a b c (m+1) (m+1+1) = e682step (e682d a c (m+1) (m+1+1))
    (e682u b (m+1) (m+1+1)) (e682K a b c (m+1) (m+1)) from rfl, hK, hd, hu]
  simp only [e682step, e682A, e682B, e682C, e682D, Nat.add_sub_cancel]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (try dsimp only) <;> ring

lemma e682K_period (a b c : ℝ) (n : ℕ) (hn : 0 < n) (j : ℕ) :
    e682K a b c n (j + (n+1)) =
      ((e682A a b c n * (e682K a b c n j).1.1 + e682B a b c n * (e682K a b c n j).2.1,
        e682A a b c n * (e682K a b c n j).1.2 + e682B a b c n * (e682K a b c n j).2.2),
       (e682C a b c n * (e682K a b c n j).1.1 + e682D a b c n * (e682K a b c n j).2.1,
        e682C a b c n * (e682K a b c n j).1.2 + e682D a b c n * (e682K a b c n j).2.2)) := by
  induction j with
  | zero => rw [zero_add, e682K_period0 a b c n hn]; simp [e682K]
  | succ j ih =>
    have hL : e682K a b c n (j+1+(n+1)) = e682step (e682d a c n (j+1+(n+1)))
        (e682u b n (j+1+(n+1))) (e682K a b c n (j+(n+1))) := by
      rw [show j + 1 + (n+1) = j + (n+1) + 1 by omega]; rfl
    have hd : e682d a c n (j+1+(n+1)) = e682d a c n (j+1) := by
      unfold e682d; rw [Nat.add_mod_right]; simp
    have hu : e682u b n (j+1+(n+1)) = e682u b n (j+1) := by
      unfold e682u; rw [Nat.add_mod_right]
    have hR : e682K a b c n (j+1) =
        e682step (e682d a c n (j+1)) (e682u b n (j+1)) (e682K a b c n j) := rfl
    rw [hL, hd, hu, ih, hR]
    simp only [e682step]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (try dsimp only) <;> ring

lemma e682r_step (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n)
    (j : ℕ) :
    (e682K a b c n (j + (n+1))).1.2 / (e682K a b c n (j + (n+1))).2.2 =
      (e682A a b c n * ((e682K a b c n j).1.2 / (e682K a b c n j).2.2) + e682B a b c n) /
      (e682C a b c n * ((e682K a b c n j).1.2 / (e682K a b c n j).2.2) + e682D a b c n) := by
  have hq : (e682K a b c n j).2.2 ≠ 0 := (e682K_pos a b c ha hb hc n j).2.2.2.ne'
  rw [e682K_period a b c n hn j]
  dsimp only
  rw [mul_div_assoc', mul_div_assoc', div_add' _ _ _ hq, div_add' _ _ _ hq,
    div_div_div_cancel_right₀ hq]

lemma e682_ratio_cast (a b c : ℝ) (n j : ℕ) :
    (ch6Continuants (ch6PeriodicNum b n) (ch6PeriodicDen a c n) j).1.2 /
      (ch6Continuants (ch6PeriodicNum b n) (ch6PeriodicDen a c n) j).2.2 =
    (((e682K a b c n j).1.2 / (e682K a b c n j).2.2 : ℝ) : ℂ) := by
  rw [e682K_cast, Complex.ofReal_div]

/-- The finite continuants converge to the positive fixed point. -/
lemma e682_tendsto (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun j : ℕ =>
      (ch6Continuants (ch6PeriodicNum b n) (ch6PeriodicDen a c n) j).1.2 /
        (ch6Continuants (ch6PeriodicNum b n) (ch6PeriodicDen a c n) j).2.2)
      atTop (𝓝 ((e682Z a b c n : ℝ) : ℂ)) := by
  obtain ⟨hA, hB, hC, hD⟩ := e682ABCD_pos a b c ha hb hc n hn
  obtain ⟨hw, hzw, hz, hw', hρ⟩ := e682_roots _ _ _ _ _ _ hA hB hC hD rfl rfl
  have hreal : Tendsto (fun j => (e682K a b c n j).1.2 / (e682K a b c n j).2.2)
      atTop (𝓝 (e682Z a b c n)) := by
    rw [e682Z_eq a b c ha hb hc n hn]
    exact e682_mob _ _ _ _ _ _ hC hD hw hzw hz hw' hρ (n+1) (Nat.succ_pos n) _
      (fun j => div_nonneg (e682K_pos a b c ha hb hc n j).2.1
        (e682K_pos a b c ha hb hc n j).2.2.2.le)
      (e682r_step a b c ha hb hc n hn)
  exact ((Complex.continuous_ofReal.tendsto _).comp hreal).congr
    (fun j => (e682_ratio_cast a b c n j).symm)

/-- The denominators are eventually nonzero. -/
lemma e682_den_ne (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ j : ℕ in atTop,
      (ch6Continuants (ch6PeriodicNum b n) (ch6PeriodicDen a c n) j).2.2 ≠ 0 := by
  refine Filter.Eventually.of_forall (fun j => ?_)
  rw [e682K_cast]
  exact Complex.ofReal_ne_zero.2 (e682K_pos a b c ha hb hc n j).2.2.2.ne'

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
open scoped BigOperators
theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    ch6HasCF false 1 (ch6PeriodicNum b n) (ch6PeriodicDen a c n)
      (((-c + (1 - b) * ch6Mu a (n + 1) / ch6Mu a n +
        Real.sqrt ((c + (1 + b) * ch6Mu a (n + 1) / ch6Mu a n) ^ 2 +
          4 * b * (-1 : ℝ) ^ n * ch6Mu a (n + 1) ^ 2)) / 2 : ℝ) : ℂ) := by
  unfold ch6HasCF
  simp only [Bool.false_eq_true, if_false, one_mul]
  constructor
  · exact e682_den_ne a b c ha hb hc n hn
  · have h := e682_tendsto a b c ha hb hc n hn
    simpa [e682Z] using h
