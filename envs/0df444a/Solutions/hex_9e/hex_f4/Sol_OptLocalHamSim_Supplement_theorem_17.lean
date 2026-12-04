-- Prove2me | solution 1 for OptLocalHamSim.Supplement.theorem_17
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:26:02.635099+00:00
-- url     : https://prove2.me/submissions/8e03a157-69e6-448c-bf29-7b80f08e4e6d

import Mathlib
import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
import Definitions.hex_ff.hex_fe.Def_OptLocalHamSim_Supplement_hXXZ
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam

section
/-! One-dimensional continuous-time quantum walk: series on `ℤ`. -/

namespace OptLocalHamSim.Dev.T17

open Complex
open scoped BigOperators Nat

/-- Number of walks of length `k` on `ℤ` from `0` to `x`. -/
def za : ℕ → ℤ → ℕ
  | 0, x => if x = 0 then 1 else 0
  | k + 1, x => za k (x - 1) + za k (x + 1)

lemma za_le (k : ℕ) (x : ℤ) : za k x ≤ 2 ^ k := by
  induction k generalizing x with
  | zero => simp only [za]; split <;> simp
  | succ k ih =>
    have h1 := ih (x - 1)
    have h2 := ih (x + 1)
    simp only [za, pow_succ]; omega

lemma za_far (k : ℕ) (x : ℤ) (h : k < x.natAbs) : za k x = 0 := by
  induction k generalizing x with
  | zero =>
    have : x ≠ 0 := by omega
    simp [za, this]
  | succ k ih =>
    simp only [za]
    rw [ih (x - 1) (by omega), ih (x + 1) (by omega)]

lemma za_parity (k : ℕ) (x : ℤ) (h : ((k : ℤ) - x) % 2 = 1) : za k x = 0 := by
  induction k generalizing x with
  | zero =>
    have : x ≠ 0 := by omega
    simp [za, this]
  | succ k ih =>
    simp only [za]
    rw [ih (x - 1) (by omega), ih (x + 1) (by omega)]

lemma za_choose (k m : ℕ) : za k ((k : ℤ) - 2 * m) = k.choose m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [za]
    | succ m =>
      have : (((0 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      simp only [za, if_neg this, Nat.choose_zero_succ]
  | succ k ih =>
    cases m with
    | zero =>
      simp only [za, Nat.choose_zero_right]
      have e1 : (((k + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1) = (k : ℤ) - 2 * ((0 : ℕ) : ℤ) := by
        push_cast; ring
      rw [e1, ih 0, za_far k _ (by omega), Nat.choose_zero_right]
    | succ m =>
      simp only [za]
      have e1 : (((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 1) = (k : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have e2 : (((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 1) = (k : ℤ) - 2 * (m : ℤ) := by
        push_cast; ring
      rw [e1, e2, ih, ih, Nat.choose_succ_succ, add_comm]

lemma za_ballot (k : ℕ) (x : ℤ) :
    x * (za (k + 1) x : ℤ) = ((k : ℤ) + 1) * ((za k (x - 1) : ℤ) - (za k (x + 1) : ℤ)) := by
  induction k generalizing x with
  | zero =>
    simp only [za]
    by_cases h1 : x = 1
    · subst h1; norm_num
    by_cases h2 : x = -1
    · subst h2; norm_num
    have h3 : x - 1 ≠ 0 := by omega
    have h4 : x + 1 ≠ 0 := by omega
    simp [h3, h4]
  | succ k ih =>
    have h1 := ih (x - 1)
    have h2 := ih (x + 1)
    have e1 : x - 1 - 1 = x - 2 := by ring
    have e2 : x - 1 + 1 = x := by ring
    have e3 : x + 1 - 1 = x := by ring
    have e4 : x + 1 + 1 = x + 2 := by ring
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    have d1 : (za (k + 1) (x - 1) : ℤ) = za k (x - 2) + za k x := by
      simp only [za, e1, e2]; push_cast; ring
    have d2 : (za (k + 1) (x + 1) : ℤ) = za k x + za k (x + 2) := by
      simp only [za, e3, e4]; push_cast; ring
    have d3 : (za (k + 1 + 1) x : ℤ) = za (k+1) (x - 1) + za (k+1) (x + 1) := by
      conv_lhs => rw [za]
      push_cast; ring
    rw [d3]
    push_cast
    linear_combination h1 + h2 - ((k:ℤ) + 1) * d1 + ((k:ℤ) + 1) * d2

/-- The Taylor term. -/
noncomputable def zterm (t : ℝ) (x : ℤ) (k : ℕ) : ℂ :=
  (-(I * t)) ^ k / (k ! : ℂ) * (za k x : ℂ)

/-- Amplitude of the walk on `ℤ`. -/
noncomputable def zg (t : ℝ) (x : ℤ) : ℂ := ∑' k, zterm t x k

lemma norm_zterm_le (t : ℝ) (x : ℤ) (k : ℕ) : ‖zterm t x k‖ ≤ (2 * |t|) ^ k / (k ! : ℝ) := by
  unfold zterm
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_natCast, mul_pow,
    div_mul_eq_mul_div, mul_comm (|t| ^ k)]
  gcongr
  exact_mod_cast za_le k x

lemma summable_zterm (t : ℝ) (x : ℤ) : Summable (zterm t x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (2 * |t|)) (norm_zterm_le t x)

lemma zg_rec (t : ℝ) (x : ℤ) :
    (x : ℂ) * zg t x = -(I * t) * (zg t (x - 1) - zg t (x + 1)) := by
  unfold zg
  rw [← Summable.tsum_sub (summable_zterm t _) (summable_zterm t _), ← tsum_mul_left,
    ← tsum_mul_left]
  rw [((summable_zterm t x).mul_left (x : ℂ)).tsum_eq_zero_add]
  have h0 : (x : ℂ) * zterm t x 0 = 0 := by
    unfold zterm
    by_cases h : x = 0
    · subst h; simp
    · simp [za, h]
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  have hb := za_ballot k x
  have hb' : (x : ℂ) * (za (k + 1) x : ℂ)
      = ((k : ℂ) + 1) * ((za k (x - 1) : ℂ) - (za k (x + 1) : ℂ)) := by exact_mod_cast hb
  unfold zterm
  rw [Nat.factorial_succ, pow_succ]
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  rw [show (x : ℂ) * ((-(I * ↑t)) ^ k * -(I * ↑t) / (((k:ℂ) + 1) * (k ! : ℂ)) * (za (k + 1) x : ℂ))
      = (-(I * ↑t)) ^ k * -(I * ↑t) / (((k:ℂ) + 1) * (k ! : ℂ)) * ((x:ℂ) * (za (k + 1) x : ℂ)) by ring, hb']
  field_simp

lemma zg_neg_time (t : ℝ) (x : ℤ) : zg (-t) x = (-1) ^ x.natAbs * zg t x := by
  unfold zg
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  by_cases h : ((k : ℤ) - x) % 2 = 1
  · simp [zterm, za_parity k x h]
  · have hk : (-1 : ℂ) ^ k = (-1) ^ x.natAbs := by
      have : Even k ↔ Even x.natAbs := by
        rw [Nat.even_iff, Nat.even_iff]; omega
      rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow, (this.mp he).neg_one_pow]
      · have : Odd x.natAbs := Nat.not_even_iff_odd.mp (fun h' => Nat.not_even_iff_odd.mpr ho (this.mpr h'))
        rw [ho.neg_one_pow, this.neg_one_pow]
    unfold zterm
    have : (-(I * ((-t : ℝ) : ℂ))) = (-1) * (-(I * (t : ℂ))) := by push_cast; ring
    rw [this, mul_pow, hk]; ring

lemma norm_zg_abs_time (t : ℝ) (x : ℤ) : ‖zg t x‖ = ‖zg (|t|) x‖ := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, zg_neg_time, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-! ### The real (Bessel) form for `x = ν ≥ 0`. -/

noncomputable def jterm (t : ℝ) (ν m : ℕ) : ℝ :=
  (-1) ^ m * t ^ (ν + 2 * m) / ((m ! : ℝ) * ((ν + m)! : ℝ))

noncomputable def jb (t : ℝ) (ν : ℕ) : ℝ := ∑' m, jterm t ν m

lemma zterm_support (t : ℝ) (ν : ℕ) :
    Function.support (zterm t (ν : ℤ)) ⊆ Set.range (fun m : ℕ => ν + 2 * m) := by
  intro k hk
  rw [Function.mem_support] at hk
  have h1 : ν ≤ k := by
    by_contra h
    apply hk
    simp [zterm, za_far k (ν : ℤ) (by omega)]
  have h2 : (k - ν) % 2 = 0 := by
    by_contra h
    apply hk
    simp [zterm, za_parity k (ν : ℤ) (by omega)]
  exact ⟨(k - ν) / 2, by dsimp; omega⟩

lemma zterm_eq_jterm (t : ℝ) (ν m : ℕ) :
    zterm t (ν : ℤ) (ν + 2 * m) = (-I) ^ ν * (jterm t ν m : ℂ) := by
  have hz : za (ν + 2 * m) (ν : ℤ) = (ν + 2 * m).choose m := by
    have := za_choose (ν + 2 * m) m
    have e : (((ν + 2 * m : ℕ) : ℤ) - 2 * (m : ℤ)) = (ν : ℤ) := by push_cast; ring
    rwa [e] at this
  have hc : (((ν + 2 * m).choose m : ℕ) : ℂ)
      = ((ν + 2 * m)! : ℂ) / ((m ! : ℂ) * ((ν + m)! : ℂ)) := by
    rw [Nat.cast_choose ℂ (by omega : m ≤ ν + 2 * m)]
    have : ν + 2 * m - m = ν + m := by omega
    rw [this]
  have hI : (-(I * (t:ℂ))) ^ (ν + 2 * m) = (-I) ^ ν * ((-1) ^ m * (t : ℂ) ^ (ν + 2 * m)) := by
    have : (-(I * (t:ℂ))) = (-I) * (t : ℂ) := by ring
    rw [this, mul_pow, pow_add (-I), pow_mul (-I)]
    have : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
    rw [this]; ring
  have hf : (((ν + 2 * m)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold zterm jterm
  rw [hz, hc, hI]
  push_cast
  field_simp

lemma summable_jterm (t : ℝ) (ν : ℕ) : Summable (jterm t ν) := by
  have hinj : Function.Injective (fun m : ℕ => ν + 2 * m) := fun a b h => by
    simp at h; omega
  have h := ((summable_zterm t (ν:ℤ)).comp_injective hinj).mul_left (I ^ ν)
  have : (fun m => I ^ ν * (zterm t (ν:ℤ) ∘ fun m => ν + 2 * m) m)
      = fun m => ((jterm t ν m : ℝ) : ℂ) := by
    funext m
    simp only [Function.comp_apply, zterm_eq_jterm, ← mul_assoc, ← mul_pow]
    simp [I_mul_I]
  rw [this] at h
  exact Complex.summable_ofReal.mp h

lemma zg_eq_jb (t : ℝ) (ν : ℕ) : zg t (ν : ℤ) = (-I) ^ ν * (jb t ν : ℂ) := by
  have hinj : Function.Injective (fun m : ℕ => ν + 2 * m) := fun a b h => by
    simp at h; omega
  unfold zg jb
  rw [← Function.Injective.tsum_eq hinj (zterm_support t ν), Complex.ofReal_tsum, ← tsum_mul_left]
  exact tsum_congr fun m => zterm_eq_jterm t ν m

lemma jb_rec (t : ℝ) (ν : ℕ) :
    ((ν : ℝ) + 1) * jb t (ν + 1) = t * (jb t ν + jb t (ν + 2)) := by
  have h := zg_rec t ((ν : ℤ) + 1)
  have e1 : (ν : ℤ) + 1 - 1 = (ν : ℤ) := by ring
  have e2 : (ν : ℤ) + 1 + 1 = ((ν + 2 : ℕ) : ℤ) := by push_cast; ring
  have e3 : (ν : ℤ) + 1 = ((ν + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2] at h
  rw [e3] at h
  rw [zg_eq_jb, zg_eq_jb, zg_eq_jb] at h
  have h' : (-I) ^ (ν+1) * ((((ν : ℝ) + 1) * jb t (ν + 1) : ℝ) : ℂ)
      = (-I) ^ (ν+1) * (((t * (jb t ν + jb t (ν + 2))) : ℝ) : ℂ) := by
    have hI2 : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
    push_cast at h ⊢
    have : (-I) ^ (ν + 2) = (-I) ^ ν * (-1) := by rw [pow_add, hI2]
    rw [this] at h
    rw [pow_succ (-I)] at h ⊢
    linear_combination h
  have hne : (-I) ^ (ν+1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)
  exact_mod_cast mul_left_cancel₀ hne h'

/-- For large order the first term dominates. -/
lemma jb_large (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) (h : 4 * t ^ 2 ≤ N) :
    |jb t N - t ^ N / (N ! : ℝ)| ≤ (1/3) * (t ^ N / (N ! : ℝ)) := by
  set L : ℝ := t ^ N / (N ! : ℝ) with hL
  have hL0 : 0 ≤ L := by positivity
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hbound : ∀ m, ‖jterm t N (m+1)‖ ≤ L * (1/4) ^ (m+1) := by
    intro m
    unfold jterm
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg ht _), abs_of_nonneg (by positivity)]
    have hfac : (N ! : ℝ) * (N:ℝ) ^ (m+1) ≤ ((m+1)! : ℝ) * ((N + (m+1))! : ℝ) := by
      have h1 : N ! * N ^ (m+1) ≤ (N + (m+1))! := by
        calc N ! * N ^ (m+1) ≤ N ! * (N+1) ^ (m+1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ ≤ (N + (m+1))! := Nat.factorial_mul_pow_le_factorial
      have h2 : (N + (m+1))! ≤ (m+1)! * (N + (m+1))! :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact_mod_cast le_trans h1 h2
    have hpow : t ^ (N + 2 * (m+1)) = t ^ N * (t^2) ^ (m+1) := by
      rw [pow_add, pow_mul]
    rw [hpow]
    have ht2 : t^2 ≤ (N:ℝ) * (1/4) := by linarith
    have hpw : (t^2) ^ (m+1) ≤ (N:ℝ)^(m+1) * (1/4)^(m+1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (sq_nonneg t) ht2 _
    calc t ^ N * (t ^ 2) ^ (m + 1) / (((m + 1)! : ℝ) * ((N + (m + 1))! : ℝ))
        ≤ t ^ N * ((N:ℝ)^(m+1) * (1/4)^(m+1)) / ((N ! : ℝ) * (N:ℝ) ^ (m+1)) := by
          apply div_le_div₀ (by positivity)
          · exact mul_le_mul_of_nonneg_left hpw (pow_nonneg ht _)
          · positivity
          · exact hfac
      _ = L * (1/4)^(m+1) := by
          rw [hL]
          have : (N:ℝ)^(m+1) ≠ 0 := by positivity
          have : (N ! : ℝ) ≠ 0 := by positivity
          field_simp
  have hs := summable_jterm t N
  have h0 : jterm t N 0 = L := by simp [jterm, hL]
  have hsplit : jb t N = L + ∑' m, jterm t N (m+1) := by
    unfold jb
    rw [hs.tsum_eq_zero_add, h0]
  have hgeo : HasSum (fun m : ℕ => L * (1/4:ℝ) ^ (m+1)) (L * (1/3)) := by
    have := (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).mul_left (L * (1/4))
    have e : L * (1 / 4) * (1 - 1 / 4 : ℝ)⁻¹ = L * (1/3) := by ring
    rw [e] at this
    refine this.congr_fun fun m => ?_
    rw [pow_succ]; ring
  rw [hsplit, add_sub_cancel_left, ← Real.norm_eq_abs, mul_comm (1/3 : ℝ)]
  exact tsum_of_norm_bounded hgeo hbound

/-- The key descending induction. -/
lemma jb_desc (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 1 ≤ N) (hlarge : 4 * t ^ 2 ≤ N)
    (htN : 2 * t ≤ N) (ν : ℕ) (hνN : ν ≤ N) (h2 : 2 * t ≤ ν) (hν : 1 ≤ ν) :
    t ^ ν / (ν ! : ℝ) / 2 * Real.exp (-(4 * t^2 * (1/((ν:ℝ)+1) - 1/((N:ℝ)+1)))) ≤ jb t ν
      ∧ 0 ≤ jb t (ν+1) ∧ jb t (ν+1) ≤ 2 * t / ((ν:ℝ)+1) * jb t ν := by
  induction hk : N - ν generalizing ν with
  | zero =>
    have : ν = N := by omega
    subst this
    have h1 := jb_large t ht.le ν hν hlarge
    have h3 := jb_large t ht.le (ν+1) (by omega) (by push_cast; linarith)
    rw [abs_le] at h1 h3
    set L : ℝ := t ^ ν / (ν ! : ℝ) with hL
    have hL0 : 0 < L := by positivity
    have hL' : t ^ (ν+1) / ((ν+1)! : ℝ) = L * (t / ((ν:ℝ)+1)) := by
      rw [hL, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [hL'] at h3
    set r : ℝ := t / ((ν:ℝ)+1) with hr
    have hr0 : 0 ≤ r := by positivity
    have hj : (2/3) * L ≤ jb t ν := by linarith [h1.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith
    · have : 0 ≤ L * r := mul_nonneg hL0.le hr0
      linarith [h3.1]
    · have e : 2 * t / ((ν:ℝ)+1) = 2 * r := by rw [hr]; ring
      rw [e]
      have hLr : 0 ≤ L * r := mul_nonneg hL0.le hr0
      have a : jb t (ν+1) ≤ (4/3) * (L * r) := by linarith [h3.2]
      have b : 2 * r * ((2/3) * L) ≤ 2 * r * jb t ν :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      have c : 2 * r * ((2/3) * L) = (4/3) * (L * r) := by ring
      linarith
  | succ k ih =>
    have hνN' : ν + 1 ≤ N := by omega
    have h2' : 2 * t ≤ ((ν+1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨hlow, hpos, hup⟩ := ih (ν+1) hνN' h2' (by omega) (by omega)
    have hν1 : (0:ℝ) < (ν:ℝ) + 1 := by positivity
    have hν2 : (0:ℝ) < (ν:ℝ) + 2 := by positivity
    have e12 : (((ν+1 : ℕ)) : ℝ) + 1 = (ν:ℝ) + 2 := by push_cast; ring
    rw [e12] at hlow hup
    have ej : ν + 1 + 1 = ν + 2 := rfl
    rw [ej] at hpos hup
    have hj1 : 0 < jb t (ν+1) := lt_of_lt_of_le (by positivity) hlow
    have hrec := jb_rec t ν
    set J0 := jb t ν
    set J1 := jb t (ν+1)
    set J2 := jb t (ν+2)
    set x : ℝ := 2 * t^2 / (((ν:ℝ)+1) * ((ν:ℝ)+2)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hxhalf : x ≤ 1/2 := by
      rw [hx, div_le_iff₀ (by positivity)]
      have : 4 * t^2 ≤ (ν:ℝ)^2 := by nlinarith
      nlinarith
    have hJ0 : ((ν:ℝ)+1) / t * (1 - x) * J1 ≤ J0 := by
      have h5 : J0 = ((ν:ℝ)+1)/t * J1 - J2 := by
        field_simp
        linear_combination -hrec
      have h6 : ((ν:ℝ)+1) / t * (1 - x) * J1 = ((ν:ℝ)+1)/t * J1 - 2 * t / ((ν:ℝ)+2) * J1 := by
        rw [hx]; field_simp
      rw [h5, h6]; linarith
    have hhalf : ((ν:ℝ)+1) / (2*t) * J1 ≤ J0 := by
      refine le_trans ?_ hJ0
      have : ((ν:ℝ)+1) / (2*t) = ((ν:ℝ)+1) / t * (1/2) := by field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hj1.le
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine ⟨?_, hj1.le, ?_⟩
    · refine le_trans ?_ hJ0
      have hexp : Real.exp (-(2*x)) ≤ 1 - x := by
        have h1 : 1 + 2*x ≤ Real.exp (2*x) := by
          have := Real.add_one_le_exp (2*x); linarith
        rw [Real.exp_neg]
        have h2 : (Real.exp (2*x))⁻¹ ≤ (1 + 2*x)⁻¹ := inv_anti₀ (by positivity) h1
        refine le_trans h2 ?_
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      have hmono : ((ν:ℝ)+1) / t * (1 - x) *
          (t ^ (ν+1) / ((ν+1)! : ℝ) / 2 * Real.exp (-(4 * t^2 * (1/((ν:ℝ)+2) - 1/((N:ℝ)+1)))))
          ≤ ((ν:ℝ)+1) / t * (1 - x) * J1 :=
        mul_le_mul_of_nonneg_left hlow (mul_nonneg (by positivity) (by linarith))
      refine le_trans ?_ hmono
      have hfac : ((ν:ℝ)+1) / t * (t ^ (ν+1) / ((ν+1)! : ℝ)) = t ^ ν / (ν ! : ℝ) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      have heq : ((ν:ℝ)+1) / t * (1 - x) *
          (t ^ (ν+1) / ((ν+1)! : ℝ) / 2 * Real.exp (-(4 * t^2 * (1/((ν:ℝ)+2) - 1/((N:ℝ)+1)))))
          = t ^ ν / (ν ! : ℝ) / 2 *
            ((1 - x) * Real.exp (-(4 * t^2 * (1/((ν:ℝ)+2) - 1/((N:ℝ)+1))))) := by
        rw [← hfac]; ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsum : -(4 * t^2 * (1/((ν:ℝ)+1) - 1/((N:ℝ)+1)))
          = -(2*x) + -(4 * t^2 * (1/((ν:ℝ)+2) - 1/((N:ℝ)+1))) := by
        rw [hx]; field_simp; ring
      rw [hsum, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    · have : J1 = 2 * t / ((ν:ℝ)+1) * (((ν:ℝ)+1) / (2*t) * J1) := by field_simp
      calc J1 = 2 * t / ((ν:ℝ)+1) * (((ν:ℝ)+1) / (2*t) * J1) := this
        _ ≤ 2 * t / ((ν:ℝ)+1) * J0 := mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- Lower bound on the arrival amplitude. -/
lemma jb_lower (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h2 : 2 * t ≤ ℓ) :
    (t / (8 * (ℓ:ℝ))) ^ ℓ ≤ jb t ℓ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * t^2)
  set N := max M ℓ with hNdef
  have hNℓ : ℓ ≤ N := le_max_right _ _
  have hlarge : 4 * t ^ 2 ≤ N := le_trans hM (by exact_mod_cast le_max_left M ℓ)
  have htN : 2 * t ≤ N := le_trans h2 (by exact_mod_cast hNℓ)
  have h := (jb_desc t ht N (le_trans hℓ hNℓ) hlarge htN ℓ hNℓ h2 hℓ).1
  refine le_trans ?_ h
  have hℓr : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hexp : Real.exp (-(ℓ:ℝ)) ≤
      Real.exp (-(4 * t ^ 2 * (1 / ((ℓ:ℝ) + 1) - 1 / ((N:ℝ) + 1)))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have h1 : 4 * t^2 ≤ (ℓ:ℝ)^2 := by nlinarith
    have h3 : 0 ≤ 1 / ((N:ℝ) + 1) := by positivity
    calc 4 * t ^ 2 * (1 / ((ℓ:ℝ) + 1) - 1 / ((N:ℝ) + 1))
        ≤ 4 * t^2 * (1 / ((ℓ:ℝ) + 1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (ℓ:ℝ)^2 * (1 / ((ℓ:ℝ) + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ℓ := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hfac : t^ℓ / (ℓ:ℝ)^ℓ ≤ t ^ ℓ / (ℓ ! : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le_pow ℓ
  have he : (3:ℝ)⁻¹ ^ ℓ ≤ Real.exp (-(ℓ:ℝ)) := by
    have : Real.exp (-(ℓ:ℝ)) = (Real.exp 1)⁻¹ ^ ℓ := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    rw [this]
    apply pow_le_pow_left₀ (by norm_num)
    exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  have hhalf : (3/8 : ℝ)^ℓ ≤ 1/2 := by
    calc (3/8 : ℝ)^ℓ ≤ (3/8)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ
      _ ≤ 1/2 := by norm_num
  have key : (t / (8 * (ℓ:ℝ))) ^ ℓ = t^ℓ / (ℓ:ℝ)^ℓ * ((3:ℝ)⁻¹ ^ ℓ * (3/8)^ℓ) := by
    rw [← mul_pow, ← div_pow, ← mul_pow]
    congr 1
    field_simp
  rw [key]
  calc t^ℓ / (ℓ:ℝ)^ℓ * ((3:ℝ)⁻¹ ^ ℓ * (3/8)^ℓ)
      ≤ t ^ ℓ / (ℓ ! : ℝ) * (Real.exp (-(ℓ:ℝ)) * (1/2)) := by
        apply mul_le_mul hfac _ (by positivity) (by positivity)
        exact mul_le_mul he hhalf (by positivity) (Real.exp_pos _).le
    _ = t ^ ℓ / (ℓ ! : ℝ) / 2 * Real.exp (-(ℓ:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

lemma zg_lower (t : ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ht : 0 < |t|) (h2 : 2 * |t| ≤ ℓ) :
    (|t| / (8 * (ℓ:ℝ))) ^ ℓ ≤ ‖zg t (ℓ:ℤ)‖ := by
  rw [norm_zg_abs_time, zg_eq_jb, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (jb_lower _ ht ℓ hℓ h2) (le_abs_self _)

end OptLocalHamSim.Dev.T17
end

section
/-! Skew-adjoint evolutions, a Duhamel estimate, and the walk on a finite path. -/

namespace OptLocalHamSim.Dev.T17

open Complex
open scoped BigOperators Nat

section Evo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def prop (A : E →L[ℂ] E) (u : ℝ) : E →L[ℂ] E := NormedSpace.exp ((u:ℂ) • A)

lemma prop_zero (A : E →L[ℂ] E) : prop A 0 = 1 := by
  simp [prop, NormedSpace.exp_zero]

lemma prop_norm (A : E →L[ℂ] E) (hA : star A = -A) (u : ℝ) (v : E) : ‖prop A u v‖ = ‖v‖ := by
  have hmem : (u:ℂ) • A ∈ skewAdjoint (E →L[ℂ] E) := by
    rw [skewAdjoint.mem_iff, star_smul, hA, smul_neg]
    simp
  have hU : prop A u ∈ unitary (E →L[ℂ] E) := by
    unfold prop
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hmem
  exact ContinuousLinearMap.norm_map_of_mem_unitary hU v

lemma prop_hasDerivAt (A : E →L[ℂ] E) (u : ℝ) :
    HasDerivAt (fun s : ℝ => prop A s) (prop A u * A) u := by
  have h : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • A)) (NormedSpace.exp ((u:ℂ) • A) * A)
      (u:ℂ) := hasDerivAt_exp_smul_const (𝕂 := ℂ) A (u:ℂ)
  have h2 := h.scomp u (Complex.ofRealCLM.hasDerivAt (x := u))
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h2
  exact h2

lemma prop_comm (A : E →L[ℂ] E) (u : ℝ) : prop A u * A = A * prop A u := by
  have : Commute A (prop A u) := by
    unfold prop
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    exact ((Commute.refl A).smul_right (u:ℂ)).exp_right
  exact this.eq.symm

lemma prop_apply_hasDerivAt (A : E →L[ℂ] E) {χ : ℝ → E} {χ' : E} {c : ℝ → ℝ} {c' u : ℝ}
    (hc : HasDerivAt c c' u) (hχ : HasDerivAt χ χ' u) :
    HasDerivAt (fun s => prop A (c s) (χ s))
      (c' • prop A (c u) (A (χ u)) + prop A (c u) χ') u := by
  have h1 : HasDerivAt (fun s => prop A (c s)) (c' • (prop A (c u) * A)) u :=
    (prop_hasDerivAt A (c u)).scomp u hc
  have h2 := ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h1)
  have h3 := h2.clm_apply hχ
  exact h3

lemma prop_add_apply (A : E →L[ℂ] E) (a b : ℝ) (v : E) :
    prop A (a + b) v = prop A a (prop A b v) := by
  have : prop A (a+b) = prop A a * prop A b := by
    unfold prop
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    rw [← NormedSpace.exp_add_of_commute, ← add_smul, ofReal_add]
    exact ((Commute.refl A).smul_right _).smul_left _
  rw [this]; rfl

lemma duhamel (A : E →L[ℂ] E) (hA : star A = -A) (χ χ' : ℝ → E) (t C : ℝ) (ht : 0 ≤ t)
    (hχ : ∀ u, HasDerivAt χ (χ' u) u)
    (hres : ∀ u ∈ Set.Icc 0 t, ‖χ' u - A (χ u)‖ ≤ C) :
    ‖prop A t (χ 0) - χ t‖ ≤ C * t := by
  set f : ℝ → E := fun s => prop A (-s) (χ s) with hf
  have hd : ∀ u, HasDerivAt f (prop A (-u) (χ' u - A (χ u))) u := by
    intro u
    have h := prop_apply_hasDerivAt A (c := fun s => -s) ((hasDerivAt_id u).neg) (hχ u)
    have e : prop A (-u) (χ' u - A (χ u))
        = (-1 : ℝ) • prop A (-u) (A (χ u)) + prop A (-u) (χ' u) := by
      rw [map_sub, neg_one_smul]; abel
    rw [e]
    exact h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (f' := fun u => prop A (-u) (χ' u - A (χ u))) (a := 0) (b := t) (C := C)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by
      rw [prop_norm A hA]
      exact hres x ⟨hx.1, hx.2.le⟩) t ⟨ht, le_rfl⟩
  rw [sub_zero] at hmv
  have h0 : f 0 = χ 0 := by simp [hf, prop_zero]
  have h1 : prop A t (f t) = χ t := by
    simp only [hf]
    rw [← prop_add_apply, add_neg_cancel, prop_zero]; rfl
  have : ‖prop A t (χ 0) - χ t‖ = ‖f t - f 0‖ := by
    rw [norm_sub_rev (f t), h0, ← h1, ← map_sub, prop_norm A hA]
  rw [this]; exact hmv

end Evo

/-! ### The finite path -/

variable (b : ℕ)

def padj (j k : Fin (2*b+1)) : ℕ := if j.val + 1 = k.val ∨ k.val + 1 = j.val then 1 else 0

def center : Fin (2*b+1) := ⟨b, by omega⟩

def pw : ℕ → Fin (2*b+1) → ℕ
  | 0, j => if j = center b then 1 else 0
  | k+1, j => ∑ k', padj b j k' * pw k k'

noncomputable def pmat : Matrix (Fin (2*b+1)) (Fin (2*b+1)) ℂ :=
  Matrix.of fun j k => -I * (padj b j k : ℂ)

noncomputable def pop : EuclideanSpace ℂ (Fin (2*b+1)) →L[ℂ] EuclideanSpace ℂ (Fin (2*b+1)) :=
  Matrix.toEuclideanCLM (n := Fin (2*b+1)) (𝕜 := ℂ) (pmat b)

noncomputable def pstate (t : ℝ) : EuclideanSpace ℂ (Fin (2*b+1)) :=
  prop (pop b) t (EuclideanSpace.single (center b) 1)

noncomputable def phi (t : ℝ) (j : Fin (2*b+1)) : ℂ := pstate b t j

lemma padj_symm (j k) : padj b j k = padj b k j := by
  unfold padj; congr 1; exact propext Or.comm

lemma pop_star : star (pop b) = -pop b := by
  have : star (pmat b) = -pmat b := by
    ext j k
    simp [pmat, Matrix.star_apply, padj_symm b k j]
  unfold pop
  rw [← map_star, this, map_neg]

lemma pop_apply (v : EuclideanSpace ℂ (Fin (2*b+1))) (j) :
    pop b v j = ∑ k, -I * (padj b j k : ℂ) * v k := by
  unfold pop
  rfl

lemma phi_zero (j) : phi b 0 j = if j = center b then 1 else 0 := by
  unfold phi pstate
  rw [prop_zero]
  simp

lemma phi_sum_sq (t : ℝ) : ∑ j, ‖phi b t j‖^2 = 1 := by
  have h := prop_norm (pop b) (pop_star b) t (EuclideanSpace.single (center b) 1)
  have h2 := EuclideanSpace.norm_sq_eq (pstate b t)
  unfold phi
  rw [← h2]
  unfold pstate
  rw [h]; simp

lemma phi_hasDerivAt (t : ℝ) (j) :
    HasDerivAt (fun s => phi b s j) (∑ k, -I * (padj b j k : ℂ) * phi b t k) t := by
  have h := prop_apply_hasDerivAt (pop b) (c := fun s => s) (hasDerivAt_id t)
    (hasDerivAt_const t (EuclideanSpace.single (center b) (1:ℂ)))
  simp only [one_smul, map_zero, add_zero] at h
  have h2 := (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h)
  have e : prop (pop b) t (pop b (EuclideanSpace.single (center b) 1))
      = pop b (pstate b t) := by
    have := DFunLike.congr_fun (prop_comm (pop b) t) (EuclideanSpace.single (center b) 1)
    exact this
  rw [e] at h2
  have e2 : (∑ k, -I * (padj b j k : ℂ) * phi b t k) = pop b (pstate b t) j := by
    rw [pop_apply]; rfl
  rw [e2]
  exact h2

lemma pop_pw (k : ℕ) :
    (pop b ^ k) (EuclideanSpace.single (center b) 1)
      = (-I)^k • WithLp.toLp 2 (fun j => (pw b k j : ℂ)) := by
  induction k with
  | zero =>
    ext j
    simp [pw]
  | succ k ih =>
    rw [pow_succ']
    change pop b ((pop b ^ k) _) = _
    rw [ih, map_smul]
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [pop_apply]
    simp only [pw, Nat.cast_sum, Nat.cast_mul]
    rw [pow_succ, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def pterm (t : ℝ) (j : Fin (2*b+1)) (k : ℕ) : ℂ :=
  (-(I * t)) ^ k / (k ! : ℂ) * (pw b k j : ℂ)

lemma phi_hasSum (t : ℝ) (j) : HasSum (pterm b t j) (phi b t j) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t:ℂ) • pop b)
  have h2 := h.mapL ((EuclideanSpace.proj (𝕜 := ℂ) j).comp
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin (2*b+1)))
      (EuclideanSpace.single (center b) (1:ℂ))))
  refine (h2.congr_fun fun k => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smul_apply, smul_pow, pop_pw]
  unfold pterm
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  have : (-(I * (t:ℂ)))^k = (t:ℂ)^k * (-I)^k := by rw [← mul_pow]; ring_nf
  rw [this]
  ring

lemma sum_padj_le (j) : ∑ k, padj b j k ≤ 2 := by
  unfold padj
  rw [Finset.sum_boole, Nat.cast_id]
  have : (Finset.univ.filter fun k : Fin (2*b+1) => j.val + 1 = k.val ∨ k.val + 1 = j.val).card
      ≤ ({j.val + 1, j.val - 1} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn (fun k => k.val)
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro a _ c _ h; exact Fin.ext h
  exact le_trans this Finset.card_le_two

lemma pw_le (k : ℕ) (j) : pw b k j ≤ 2^k := by
  induction k generalizing j with
  | zero => simp only [pw]; split <;> simp
  | succ k ih =>
    simp only [pw]
    calc ∑ k', padj b j k' * pw b k k' ≤ ∑ k', padj b j k' * 2^k :=
          Finset.sum_le_sum fun k' _ => Nat.mul_le_mul_left _ (ih k')
      _ = (∑ k', padj b j k') * 2^k := by rw [Finset.sum_mul]
      _ ≤ 2 * 2^k := Nat.mul_le_mul_right _ (sum_padj_le b j)
      _ = 2^(k+1) := by ring

/-- Sum over the neighbours on a path. -/
lemma sum_padj_int (f : ℤ → ℕ) (j : Fin (2*b+1))
    (h0 : f (-(b:ℤ) - 1) = 0) (h1 : f ((b:ℤ)+1) = 0) :
    ∑ k : Fin (2*b+1), padj b j k * f ((k.val:ℤ) - b) = f ((j.val:ℤ) - b - 1) + f ((j.val:ℤ) - b + 1) := by
  have hj := j.isLt
  have split : ∀ k : Fin (2*b+1), padj b j k * f ((k.val:ℤ) - b)
      = (if k.val + 1 = j.val then f ((j.val:ℤ) - b - 1) else 0)
        + (if k.val = j.val + 1 then f ((j.val:ℤ) - b + 1) else 0) := by
    intro k
    unfold padj
    by_cases a : k.val + 1 = j.val
    · have a2 : ¬ k.val = j.val + 1 := by omega
      have e : (k.val:ℤ) - b = (j.val:ℤ) - b - 1 := by omega
      simp [a, a2, e]
    · by_cases c : k.val = j.val + 1
      · have c' : j.val + 1 = k.val := c.symm
        have e : (k.val:ℤ) - b = (j.val:ℤ) - b + 1 := by omega
        rw [if_pos (Or.inl c'), if_neg a, if_pos c, e, one_mul, zero_add]
      · have c' : ¬ j.val + 1 = k.val := fun h => c h.symm
        simp [a, c, c']
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : j.val = 0
    · have e : (j.val:ℤ) - b - 1 = -(b:ℤ) - 1 := by omega
      rw [e, h0]; simp
    · rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (2*b+1))]
      · rw [if_pos]; show j.val - 1 + 1 = j.val; omega
      · intro k _ hk
        rw [if_neg]; intro hc; apply hk; apply Fin.ext; show k.val = j.val - 1; omega
      · simp
  · by_cases h : j.val = 2*b
    · have e : (j.val:ℤ) - b + 1 = (b:ℤ) + 1 := by omega
      rw [e, h1]; simp
    · rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (2*b+1))]
      · rw [if_pos rfl]
      · intro k _ hk
        rw [if_neg]; intro hc; apply hk; exact Fin.ext hc
      · simp

lemma pw_eq_za (k : ℕ) (hk : k ≤ b) (j : Fin (2*b+1)) : pw b k j = za k ((j.val:ℤ) - b) := by
  induction k generalizing j with
  | zero =>
    have : (j = center b) ↔ ((j.val:ℤ) - b = 0) := by
      rw [Fin.ext_iff]; simp only [center]; omega
    simp only [pw, za, this]
  | succ k ih =>
    simp only [pw, za]
    have : ∀ k', pw b k k' = za k ((k'.val:ℤ) - b) := fun k' => ih (by omega) k'
    simp_rw [this]
    exact sum_padj_int b (za k) j (za_far _ _ (by omega)) (za_far _ _ (by omega))

/-- The tail of the exponential series. -/
noncomputable def tail (b : ℕ) (t : ℝ) : ℝ := ∑' k, (2 * |t|)^(k+b) / ((k+b)! : ℝ)

lemma tail_summable (t : ℝ) : Summable (fun k => (2 * |t|)^(k+b) / ((k+b)! : ℝ)) :=
  (summable_nat_add_iff b).mpr (Real.summable_pow_div_factorial (2*|t|))

lemma tail_nonneg (t : ℝ) : 0 ≤ tail b t := tsum_nonneg fun _ => by positivity

lemma tail_mono {u t : ℝ} (h : |u| ≤ |t|) : tail b u ≤ tail b t := by
  refine Summable.tsum_le_tsum (fun k => ?_) (tail_summable b u) (tail_summable b t)
  gcongr

lemma tail_bound (t : ℝ) (h : 12 * |t| ≤ b) (hb : 1 ≤ b) : tail b t ≤ 2 * (6 * |t| / b)^b := by
  set x := 2 * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hterm : ∀ k, x^(k+b) / ((k+b)! : ℝ) ≤ x^b / (b ! : ℝ) * (1/2)^k := by
    intro k
    have hfac : (b ! : ℝ) * ((b:ℝ)+1)^k ≤ ((k+b)! : ℝ) := by
      rw [add_comm k b]
      exact_mod_cast (Nat.factorial_mul_pow_le_factorial (m := b) (n := k))
    have hxb : x ≤ ((b:ℝ)+1) * (1/2) := by
      rw [hx]; have := abs_nonneg t; nlinarith
    calc x^(k+b) / ((k+b)! : ℝ) ≤ x^(k+b) / ((b ! : ℝ) * ((b:ℝ)+1)^k) :=
          div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity) hfac
      _ ≤ (x^b * (((b:ℝ)+1) * (1/2))^k) / ((b ! : ℝ) * ((b:ℝ)+1)^k) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [pow_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxb k) (pow_nonneg hx0 _)
      _ = x^b / (b ! : ℝ) * (1/2)^k := by
          have h9 : ((b:ℝ)+1)^k ≠ 0 := by positivity
          rw [mul_pow ((b:ℝ)+1) (1/2:ℝ), show x^b * (((b:ℝ)+1)^k * (1/2:ℝ)^k) = (x^b * (1/2:ℝ)^k) * ((b:ℝ)+1)^k by ring,
            mul_div_mul_right _ _ h9]
          ring
  have h1 : tail b t ≤ x^b / (b ! : ℝ) * 2 := by
    refine Summable.tsum_le_of_sum_le (tail_summable b t) fun s => ?_
    calc ∑ k ∈ s, x^(k+b) / ((k+b)! : ℝ) ≤ ∑ k ∈ s, x^b / (b ! : ℝ) * (1/2)^k :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = x^b / (b ! : ℝ) * ∑ k ∈ s, (1/2:ℝ)^k := by rw [Finset.mul_sum]
      _ ≤ x^b / (b ! : ℝ) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_hasSum s (fun _ _ => by positivity) hasSum_geometric_two
  have h2 : x^b / (b ! : ℝ) ≤ (6 * |t| / b)^b := by
    have he : (b:ℝ)^b / (b ! : ℝ) ≤ 3^b := by
      refine le_trans (Real.pow_div_factorial_le_exp (b:ℝ) hbr.le b) ?_
      have : Real.exp b = Real.exp 1 ^ b := by rw [← Real.exp_nat_mul, mul_one]
      rw [this]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
    have : x^b / (b ! : ℝ) = (x/b)^b * ((b:ℝ)^b / (b ! : ℝ)) := by
      rw [div_pow]
      have : (b:ℝ)^b ≠ 0 := by positivity
      field_simp
    rw [this]
    have e : (6 * |t| / b)^b = (x/b)^b * 3^b := by
      rw [← mul_pow]; congr 1; rw [hx]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  linarith

lemma norm_pterm_le (t : ℝ) (j) (k : ℕ) : ‖pterm b t j k‖ ≤ (2 * |t|) ^ k / (k ! : ℝ) := by
  unfold pterm
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_natCast, mul_pow,
    div_mul_eq_mul_div, mul_comm (|t| ^ k)]
  gcongr
  exact_mod_cast pw_le b k j

/-- A series whose terms vanish below `b` and are bounded by `c (2|t|)^k / k!`. -/
lemma norm_le_tail (f : ℕ → ℂ) (s : ℂ) (hf : HasSum f s) (t c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ k < b, f k = 0) (h1 : ∀ k, ‖f k‖ ≤ c * ((2 * |t|) ^ k / (k ! : ℝ))) :
    ‖s‖ ≤ c * tail b t := by
  have hs : s = ∑' k, f (k+b) := by
    have h := hf.summable.sum_add_tsum_nat_add b
    rw [hf.tsum_eq, Finset.sum_eq_zero (fun k hk => h0 k (Finset.mem_range.mp hk)), zero_add] at h
    exact h.symm
  rw [hs]
  have h2 : HasSum (fun k => c * ((2 * |t|)^(k+b) / ((k+b)! : ℝ))) (c * tail b t) :=
    (tail_summable b t).hasSum.mul_left c
  exact tsum_of_norm_bounded h2 fun k => h1 (k+b)

lemma phi_end (t : ℝ) (j : Fin (2*b+1)) (hj : j.val = 0 ∨ j.val = 2*b) : ‖phi b t j‖ ≤ tail b t := by
  have h := norm_le_tail b (pterm b t j) _ (phi_hasSum b t j) t 1 zero_le_one (fun k hk => by
    unfold pterm
    rw [pw_eq_za b k hk.le, za_far k _ (by omega)]
    simp) (fun k => by rw [one_mul]; exact norm_pterm_le b t j k)
  rwa [one_mul] at h

lemma phi_sub_zg (t : ℝ) (j : Fin (2*b+1)) :
    ‖phi b t j - zg t ((j.val:ℤ) - b)‖ ≤ 2 * tail b t := by
  have hs := (phi_hasSum b t j).sub (summable_zterm t ((j.val:ℤ) - b)).hasSum
  refine norm_le_tail b _ _ hs t 2 (by norm_num) (fun k hk => ?_) (fun k => ?_)
  · unfold pterm zterm
    rw [pw_eq_za b k hk.le, sub_self]
  · refine le_trans (norm_sub_le _ _) ?_
    have h1 := norm_pterm_le b t j k
    have h2 := norm_zterm_le t ((j.val:ℤ) - b) k
    linarith

end OptLocalHamSim.Dev.T17
end

section
/-! The causal cone of a nearest-neighbour circuit. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.T17

open ConstDepthUnitary OptLocalHamSim

section Wire

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A one-wire operator with an arbitrary `2 × 2` matrix. -/
def wop (v : W) (m : Matrix Bool Bool ℂ) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if ∀ w, w ≠ v → x w = y w then m (x v) (y v) else 0

lemma agree_iff_update (v : W) (x y : W → Bool) :
    (∀ w, w ≠ v → x w = y w) ↔ y = Function.update x v (y v) := by
  constructor
  · intro h
    funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw]; exact (h w hw).symm
  · intro h w hw
    have := congrFun h w
    rw [Function.update_of_ne hw] at this
    exact this.symm

lemma sum_agree (v : W) (x : W → Bool) (F : (W → Bool) → ℂ) :
    (∑ z : W → Bool, if ∀ w, w ≠ v → x w = z w then F z else 0)
      = ∑ a : Bool, F (Function.update x v a) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => Function.update x v a) (fun a _ => ?_) (fun a _ c _ h => ?_)
    (fun z hz => ?_) (fun a _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro w hw; rw [Function.update_of_ne hw]
  · have := congrFun h v; simpa using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨z v, Finset.mem_univ _, ((agree_iff_update v x z).mp hz).symm⟩

lemma wop_mul_apply (v : W) (m : Matrix Bool Bool ℂ) (M : Matrix (W → Bool) (W → Bool) ℂ) (x y) :
    (wop v m * M) x y = ∑ a, m (x v) a * M (Function.update x v a) y := by
  rw [Matrix.mul_apply]
  simp only [wop, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree v x (fun z => m (x v) (z v) * M z y)]
  simp

lemma wop_one (v : W) : wop v (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [wop]
  · rw [Matrix.one_apply_ne h]
    simp only [wop, Matrix.of_apply]
    split
    · rename_i ha
      rw [Matrix.one_apply_ne]
      intro hv
      apply h
      funext w
      by_cases hw : w = v
      · subst hw; exact hv
      · exact ha w hw
    · rfl

lemma wop_add (v : W) (m n : Matrix Bool Bool ℂ) : wop v (m + n) = wop v m + wop v n := by
  ext x y
  simp only [wop, Matrix.of_apply, Matrix.add_apply]
  split <;> simp

lemma wop_zero (v : W) : wop v (0 : Matrix Bool Bool ℂ) = 0 := by
  ext x y; simp [wop]

lemma wop_mul (v : W) (m n : Matrix Bool Bool ℂ) : wop v m * wop v n = wop v (m * n) := by
  ext x y
  rw [wop_mul_apply]
  have h : ∀ a, (∀ w, w ≠ v → Function.update x v a w = y w) ↔ (∀ w, w ≠ v → x w = y w) :=
    fun a => forall_congr' fun w => imp_congr_right fun hw => by rw [Function.update_of_ne hw]
  simp only [wop, Matrix.of_apply, h, Function.update_self, Matrix.mul_apply]
  split <;> simp

lemma wop_star (v : W) (m : Matrix Bool Bool ℂ) : star (wop v m) = wop v (star m) := by
  ext x y
  simp only [Matrix.star_apply, wop, Matrix.of_apply]
  have : (∀ w, w ≠ v → y w = x w) ↔ (∀ w, w ≠ v → x w = y w) :=
    forall_congr' fun w => imp_congr_right fun _ => eq_comm
  simp only [this]
  split <;> simp

lemma wop_comm {v w : W} (h : v ≠ w) (m n : Matrix Bool Bool ℂ) :
    Commute (wop v m) (wop w n) := by
  unfold Commute SemiconjBy
  have key : ∀ (v w : W), v ≠ w → ∀ (m n : Matrix Bool Bool ℂ) (x y : W → Bool),
      (wop v m * wop w n) x y =
        if (∀ u, u ≠ v → u ≠ w → x u = y u) then m (x v) (y v) * n (x w) (y w) else 0 := by
    intro v w h m n x y
    rw [wop_mul_apply]
    have e : ∀ a, (∀ u, u ≠ w → Function.update x v a u = y u)
        ↔ (a = y v ∧ ∀ u, u ≠ v → u ≠ w → x u = y u) := by
      intro a
      constructor
      · intro hh
        refine ⟨by simpa using hh v h, fun u h1 h2 => ?_⟩
        have := hh u h2
        rwa [Function.update_of_ne h1] at this
      · rintro ⟨ha, hh⟩ u hu
        by_cases h1 : u = v
        · subst h1; simpa using ha
        · rw [Function.update_of_ne h1]; exact hh u h1 hu
    simp only [wop, Matrix.of_apply, e, Function.update_of_ne h.symm]
    by_cases hP : ∀ u, u ≠ v → u ≠ w → x u = y u
    · rw [if_pos hP]
      have h1 : ∀ a : Bool, (a = y v ∧ ∀ u, u ≠ v → u ≠ w → x u = y u) ↔ a = y v :=
        fun a => and_iff_left hP
      simp only [h1]
      rw [Finset.sum_eq_single (y v)]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · rw [if_neg hP]
      simp only [hP, and_false, if_false, mul_zero, Finset.sum_const_zero]
  ext x y
  rw [key v w h, key w v h.symm]
  have : (∀ u, u ≠ v → u ≠ w → x u = y u) ↔ (∀ u, u ≠ w → u ≠ v → x u = y u) :=
    forall_congr' fun u => ⟨fun f a c => f c a, fun f a c => f c a⟩
  simp only [this, mul_comm]

def P0 : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = false ∧ b = false then 1 else 0
def P1 : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = true ∧ b = true then 1 else 0
def PX : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = !b then 1 else 0

lemma cnot_eq {p q : W} (h : p ≠ q) :
    (Gate.two p q h cnot).matrix = wop p P0 + wop p P1 * wop q PX := by
  ext x y
  have e1 : (wop p P1 * wop q PX) x y = if x p = true then wop q PX x y else 0 := by
    rw [wop_mul_apply, Fintype.sum_bool]
    cases hx : x p
    · simp [P1]
    · have : Function.update x p true = x := by rw [← hx]; exact Function.update_eq_self _ _
      simp [P1, this]
  rw [Matrix.add_apply, e1]
  show (if ∀ v, v ≠ p → v ≠ q → x v = y v then cnotMat (x p, x q) (y p, y q) else 0) = _
  have hp : (∀ w, w ≠ p → x w = y w) ↔ (x q = y q ∧ ∀ v, v ≠ p → v ≠ q → x v = y v) := by
    constructor
    · intro hh; exact ⟨hh q h.symm, fun v a _ => hh v a⟩
    · rintro ⟨a, hh⟩ w hw
      by_cases hq : w = q
      · subst hq; exact a
      · exact hh w hw hq
  have hq : (∀ w, w ≠ q → x w = y w) ↔ (x p = y p ∧ ∀ v, v ≠ p → v ≠ q → x v = y v) := by
    constructor
    · intro hh; exact ⟨hh p h, fun v _ a => hh v a⟩
    · rintro ⟨a, hh⟩ w hw
      by_cases hp : w = p
      · subst hp; exact a
      · exact hh w hp hw
  simp only [wop, Matrix.of_apply, hp, hq, cnotMat, P0, PX, Prod.mk.injEq]
  by_cases hP : ∀ v, v ≠ p → v ≠ q → x v = y v
  · simp only [if_pos hP, hP, implies_true, and_true]
    cases x p <;> cases y p <;> cases x q <;> cases y q <;> simp <;> exact hP
  · simp only [if_neg hP, hP, and_false, if_false, ite_self, add_zero]

end Wire

section Circ

variable {D : ℕ} {L : Fin D → ℕ} {q K : ℕ}

lemma one_eq {W : Type} [Fintype W] [DecidableEq W] (v : W) (u : Matrix.unitaryGroup Bool ℂ) :
    (Gate.one v u).matrix = wop v (u : Matrix Bool Bool ℂ) := rfl

/-- `M` commutes with the matrix of an NN gate if it commutes with all one-wire operators on the
gate's wires. -/
lemma commute_gate (g : Gate (Wire L q K)) (hg : IsNNGate g)
    (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ)
    (h : ∀ v ∈ g.support, ∀ m, Commute M (wop v m)) : Commute M g.matrix := by
  cases g with
  | one v u => rw [one_eq]; exact h v (by simp [Gate.support]) _
  | two p p' hp u =>
    obtain ⟨rfl, _⟩ := hg
    rw [cnot_eq]
    have h1 := h p (by simp [Gate.support])
    have h2 := h p' (by simp [Gate.support])
    exact (h1 P0).add_right ((h1 P1).mul_right (h2 PX))
  | fanout _ _ _ _ => exact hg.elim

lemma wop_commute_gate (g : Gate (Wire L q K)) (hg : IsNNGate g) (v : Wire L q K)
    (hv : v ∉ g.support) (m : Matrix Bool Bool ℂ) : Commute (wop v m) g.matrix :=
  commute_gate g hg _ fun w hw _ => wop_comm (fun e : v = w => by subst e; exact hv hw) _ _

lemma gate_unitary (g : Gate (Wire L q K)) (hg : IsNNGate g) :
    g.matrix ∈ unitary (Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) := by
  cases g with
  | one v u =>
    rw [one_eq]
    have h1 := (Unitary.mem_iff.mp u.2)
    rw [Unitary.mem_iff, wop_star, wop_mul, wop_mul, h1.1, h1.2, wop_one]
    exact ⟨rfl, rfl⟩
  | two p p' hp u =>
    obtain ⟨rfl, _⟩ := hg
    rw [cnot_eq]
    have s0 : star P0 = P0 := by
      ext a c; cases a <;> cases c <;> simp [P0, Matrix.star_apply]
    have s1 : star P1 = P1 := by
      ext a c; cases a <;> cases c <;> simp [P1, Matrix.star_apply]
    have sX : star PX = PX := by
      ext a c; cases a <;> cases c <;> simp [PX, Matrix.star_apply]
    have m00 : P0 * P0 = P0 := by
      ext a c; cases a <;> cases c <;> simp [P0, Matrix.mul_apply]
    have m11 : P1 * P1 = P1 := by
      ext a c; cases a <;> cases c <;> simp [P1, Matrix.mul_apply]
    have m01 : P0 * P1 = 0 := by
      ext a c; cases a <;> cases c <;> simp [P0, P1, Matrix.mul_apply]
    have m10 : P1 * P0 = 0 := by
      ext a c; cases a <;> cases c <;> simp [P0, P1, Matrix.mul_apply]
    have mX : PX * PX = 1 := by
      ext a c; cases a <;> cases c <;> simp [PX, Matrix.mul_apply]
    have s01 : P0 + P1 = 1 := by
      ext a c; cases a <;> cases c <;> simp [P0, P1]
    have hc : ∀ m, Commute (wop p m) (wop p' PX) := fun m => wop_comm hp _ _
    set G := wop p P0 + wop p P1 * wop p' PX with hG
    have hstar : star G = G := by
      rw [hG, star_add, star_mul, wop_star, wop_star, wop_star, s0, s1, sX, (hc P1).eq]
    have hsq : G * G = 1 := by
      have a1 : wop p P0 * (wop p P1 * wop p' PX) = 0 := by
        rw [← mul_assoc, wop_mul, m01, wop_zero, zero_mul]
      have a2 : (wop p P1 * wop p' PX) * wop p P0 = 0 := by
        rw [mul_assoc, ← (hc P0).eq, ← mul_assoc, wop_mul, m10, wop_zero, zero_mul]
      have a3 : (wop p P1 * wop p' PX) * (wop p P1 * wop p' PX) = wop p P1 := by
        rw [mul_assoc, ← mul_assoc (wop p' PX), ← (hc P1).eq, mul_assoc (wop p P1) (wop p' PX),
          ← mul_assoc (wop p P1), wop_mul, wop_mul, m11, mX, wop_one, mul_one]
      rw [hG, add_mul, mul_add, mul_add, wop_mul, m00, a1, a2, a3, add_zero, zero_add,
        ← wop_add, s01, wop_one]
    rw [Unitary.mem_iff, hstar]
    exact ⟨hsq, hsq⟩
  | fanout _ _ _ _ => exact hg.elim

/-- `M` is local on `S`. -/
def Local (S : Set (Wire L q K)) (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) : Prop :=
  ∀ v ∉ S, ∀ m, Commute (wop v m) M

/-- Wires within distance `r` of the sites `B`. -/
def ball (B : Set (Site L)) (r : ℕ) : Set (Wire L q K) :=
  {v | ∃ x ∈ B, l1dist (wireSite v) x ≤ r}

lemma l1dist_triangle (x y z : Site L) : l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by omega

lemma l1dist_self (x : Site L) : l1dist x x = 0 := by simp [l1dist]

lemma l1dist_comm (x y : Site L) : l1dist x y = l1dist y x := by
  unfold l1dist
  exact Finset.sum_congr rfl fun j _ => by omega

lemma gate_grow (g : Gate (Wire L q K)) (hg : IsNNGate g) (B : Set (Site L)) (r : ℕ)
    (h : ∃ v ∈ g.support, v ∈ ball B r) : ∀ v ∈ g.support, v ∈ ball (q := q) (K := K) B (r+1) := by
  obtain ⟨w, hw, x, hx, hd⟩ := h
  intro v hv
  refine ⟨x, hx, le_trans (l1dist_triangle _ (wireSite w) _) ?_⟩
  have : l1dist (wireSite v) (wireSite w) ≤ 1 := by
    cases g with
    | one a u =>
      simp only [Gate.support, Finset.mem_singleton] at hv hw
      rw [hv, hw, l1dist_self]; omega
    | two p p' hp u =>
      obtain ⟨_, hd1⟩ := hg
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · rw [l1dist_self]; omega
      · exact hd1
      · rw [l1dist_comm]; exact hd1
      · rw [l1dist_self]; omega
    | fanout _ _ _ _ => exact hg.elim
  omega

lemma commute_list_prod {α : Type*} [Monoid α] (a : α) (l : List α) (h : ∀ x ∈ l, Commute a x) :
    Commute a l.prod := Commute.list_prod_right l a h

lemma layer_step (l : Layer (Wire L q K)) (hl : ∀ g ∈ l.gates, IsNNGate g) (B : Set (Site L)) (r : ℕ)
    (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) (hM : Local (ball B r) M) :
    Local (ball B (r+1)) (star l.matrix * M * l.matrix)
      ∧ l.matrix ∈ unitary (Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) := by
  classical
  set near : Gate (Wire L q K) → Bool := fun g => decide (∃ v ∈ g.support, v ∈ ball B r) with hnear
  set N := ((l.gates.filter near).map Gate.matrix).prod with hN
  set F := ((l.gates.filter (fun g => !near g)).map Gate.matrix).prod with hF
  have hpair : (l.gates.map Gate.matrix).Pairwise Commute := by
    rw [List.pairwise_map]
    refine l.disjoint.imp_of_mem ?_
    intro g g' hg hg' hdis
    refine commute_gate g' (hl g' hg') _ (fun v hv m => ?_)
    have : v ∉ g.support := fun h => (Finset.disjoint_left.mp hdis h) hv
    exact (wop_commute_gate g (hl g hg) v this m).symm
  have hLF : l.matrix = F * N := by
    have hperm : (l.gates.filter (fun g => !near g) ++ l.gates.filter near).Perm l.gates :=
      (List.perm_append_comm).trans (List.filter_append_perm near l.gates)
    unfold Layer.matrix
    rw [hF, hN, ← List.prod_append, ← List.map_append]
    exact ((hperm.map Gate.matrix).symm).prod_eq' hpair
  have hU : ∀ s : List (Gate (Wire L q K)), (∀ g ∈ s, IsNNGate g) →
      (s.map Gate.matrix).prod ∈ unitary (Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) := by
    intro s hs
    refine Submonoid.list_prod_mem _ (fun x hx => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact gate_unitary g (hs g hg)
  have hFU : F ∈ unitary (Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) :=
    hU _ fun g hg => hl g (List.mem_filter.mp hg).1
  have hFM : Commute M F := by
    refine commute_list_prod _ _ (fun x hx => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
    refine commute_gate g (hl g hg1) _ (fun v hv m => ?_)
    have : v ∉ ball (q := q) (K := K) B r := by
      intro hc
      simp only [hnear, Bool.not_eq_true', decide_eq_false_iff_not] at hg2
      exact hg2 ⟨v, hv, hc⟩
    exact (hM v this m).symm
  have hred : star l.matrix * M * l.matrix = star N * M * N := by
    rw [hLF, star_mul]
    have : star F * M * F = M := by
      rw [mul_assoc, hFM.eq, ← mul_assoc, (Unitary.mem_iff.mp hFU).1, one_mul]
    calc star N * star F * M * (F * N) = star N * (star F * M * F) * N := by
          simp only [mul_assoc]
      _ = star N * M * N := by rw [this]
  refine ⟨?_, ?_⟩
  · intro v hv m
    rw [hred]
    have hvN : ∀ m', Commute (wop v m') N := by
      intro m'
      refine commute_list_prod _ _ (fun x hx => ?_)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      refine wop_commute_gate g (hl g hg1) v (fun hc => hv ?_) m'
      have : ∃ v ∈ g.support, v ∈ ball B r := by simpa [hnear] using hg2
      exact gate_grow g (hl g hg1) B r this v hc
    have hvNs : Commute (wop v m) (star N) := by
      have h := (hvN (star m)).star_star
      rwa [wop_star, star_star] at h
    have hvM : Commute (wop v m) M := by
      refine hM v (fun hc => hv ?_) m
      obtain ⟨x, hx, hd⟩ := hc
      exact ⟨x, hx, by omega⟩
    exact (hvNs.mul_right hvM).mul_right (hvN m)
  · rw [hLF]
    exact mul_mem hFU (hU _ fun g hg => hl g (List.mem_filter.mp hg).1)

lemma circuit_cone (C : Circuit (Wire L q K)) (hC : IsNN C) (B : Set (Site L)) (r : ℕ)
    (M : Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) (hM : Local (ball B r) M) :
    Local (ball B (r + C.length)) (star C.matrix * M * C.matrix)
      ∧ C.matrix ∈ unitary (Matrix (Wire L q K → Bool) (Wire L q K → Bool) ℂ) := by
  induction C generalizing r M with
  | nil =>
    simp only [Circuit.matrix, star_one, one_mul, mul_one, List.length_nil, add_zero]
    exact ⟨hM, one_mem _⟩
  | cons l ls ih =>
    have hls : IsNN ls := fun l' hl' => hC l' (List.mem_cons_of_mem _ hl')
    have hl : ∀ g ∈ l.gates, IsNNGate g := hC l (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ih hls r M hM
    obtain ⟨h3, h4⟩ := layer_step l hl B _ _ h1
    refine ⟨?_, ?_⟩
    · have : star (Circuit.matrix (l :: ls)) * M * Circuit.matrix (l :: ls)
          = star l.matrix * (star (Circuit.matrix ls) * M * Circuit.matrix ls) * l.matrix := by
        simp only [Circuit.matrix, star_mul, mul_assoc]
      rw [this, List.length_cons, ← add_assoc]
      exact h3
    · exact mul_mem h2 h4

/-! ### The distinguishability bound -/

/-- Diagonal projector onto "some wire of `w ∘ e` in `B` is excited". -/
noncomputable def pdiag {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    Matrix α α ℂ := Matrix.diagonal fun a => if p a then 1 else 0

noncomputable def evW (B : Finset (Site L)) (w : Wire L 1 K → Bool) : Prop :=
  ∃ x ∈ B, w (Sum.inl (x, 0)) = true

noncomputable def evD (B : Finset (Site L)) (w : Dat L 1 → Bool) : Prop :=
  ∃ x ∈ B, w (x, 0) = true

noncomputable instance (B : Finset (Site L)) : DecidablePred (evW (K := K) B) := Classical.decPred _
noncomputable instance (B : Finset (Site L)) : DecidablePred (evD B) := Classical.decPred _

lemma pdiag_local (B : Finset (Site L)) :
    Local (ball (↑B) 0) (pdiag (evW (K := K) B)) := by
  intro v hv m
  have hind : ∀ (x : Wire L 1 K → Bool) a, evW B (Function.update x v a) ↔ evW B x := by
    intro x a
    unfold evW
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [Function.update_of_ne]
    intro he
    apply hv
    refine ⟨s, hs, ?_⟩
    rw [← he]
    show l1dist s s ≤ 0
    rw [l1dist_self]
  unfold Commute SemiconjBy pdiag
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [wop, Matrix.of_apply]
  split
  · rename_i h
    have e := (agree_iff_update v x y).mp h
    have : evW B y ↔ evW B x := by rw [e]; exact hind x _
    simp only [this, mul_comm]
  · simp

lemma wop_PX_mulVec {W : Type} [Fintype W] [DecidableEq W] (v : W) (x : W → Bool) :
    wop v PX *ᵥ Pi.single x 1 = Pi.single (Function.update x v (!(x v))) 1 := by
  funext y
  rw [Matrix.mulVec_single_one]
  show wop v PX y x = _
  rw [Pi.single_apply]
  by_cases h : y = Function.update x v (!(x v))
  · rw [if_pos h, h]
    simp only [wop, Matrix.of_apply, Function.update_self]
    rw [if_pos (fun w hw => Function.update_of_ne hw _ _)]
    simp [PX]
  · rw [if_neg h]
    simp only [wop, Matrix.of_apply]
    split
    · rename_i ha
      simp only [PX, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hy
      apply h
      funext w
      by_cases hw : w = v
      · subst hw; simpa using hy
      · rw [Function.update_of_ne hw]; exact ha w hw
    · rfl

lemma flips_mulVec {W : Type} [Fintype W] [DecidableEq W] (l : List W) (hl : l.Nodup) :
    (l.map fun v => wop v PX).prod *ᵥ Pi.single (fun _ => false) 1
      = Pi.single (fun w => decide (w ∈ l)) 1 := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec, List.not_mem_nil, decide_false]
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hs, wop_PX_mulVec]
    have : Function.update (fun w => decide (w ∈ s)) a (!(decide (a ∈ s)))
        = fun w => decide (w ∈ a :: s) := by
      funext w
      by_cases hw : w = a
      · subst hw; simp [ha]
      · rw [Function.update_of_ne hw]; simp [hw]
    rw [this]

/-- Norm of a vector given as a function. -/
noncomputable def nv {α : Type*} [Fintype α] (f : α → ℂ) : ℝ := ‖WithLp.toLp 2 f‖

lemma nv_sq {α : Type*} [Fintype α] (f : α → ℂ) : nv f ^ 2 = ∑ a, ‖f a‖^2 := by
  unfold nv; rw [EuclideanSpace.norm_sq_eq]

lemma nv_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ nv f := norm_nonneg _

lemma nv_add_le {α : Type*} [Fintype α] (f g : α → ℂ) : nv (f + g) ≤ nv f + nv g := by
  unfold nv; rw [WithLp.toLp_add]; exact norm_add_le _ _

lemma nv_sub_rev {α : Type*} [Fintype α] (f g : α → ℂ) : nv (f - g) = nv (g - f) := by
  unfold nv; rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

lemma nv_pdiag_le {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (f : α → ℂ) : nv (pdiag p *ᵥ f) ≤ nv f := by
  have h : nv (pdiag p *ᵥ f) ^ 2 ≤ nv f ^ 2 := by
    rw [nv_sq, nv_sq]
    refine Finset.sum_le_sum fun a _ => ?_
    unfold pdiag
    rw [Matrix.mulVec_diagonal]
    split
    · simp
    · simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (nv_nonneg _) h

lemma nv_unitary {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) (f : α → ℂ) : nv (U *ᵥ f) = nv f := by
  have h := ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ)) hU) (WithLp.toLp 2 f)
  rwa [Matrix.toEuclideanCLM_toLp] at h

lemma nv_single {α : Type*} [Fintype α] [DecidableEq α] (a : α) : nv (Pi.single a (1:ℂ)) = 1 := by
  unfold nv
  rw [PiLp.toLp_single]
  simp

lemma iota_mulVec (f : (Dat L 1 → Bool) → ℂ) (w : Wire L 1 K → Bool) :
    ((iota0 (L := L) (q := 1) (K := K)) *ᵥ f) w
      = if ∀ a, w (Sum.inr a) = false then f (fun x => w (Sum.inl x)) else 0 := by
  unfold Matrix.mulVec dotProduct iota0
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split
  · rename_i h
    rw [Finset.sum_eq_single (fun x => w (Sum.inl x))]
    · rw [if_pos ⟨fun _ => rfl, h⟩]
    · intro d _ hd
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hd (funext fun x => (h1 x).symm)
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun d _ => by rw [if_neg (fun c => h c.2)]

lemma iota_nv (f : (Dat L 1 → Bool) → ℂ) :
    nv ((iota0 (L := L) (q := 1) (K := K)) *ᵥ f) = nv f := by
  have h : nv ((iota0 (L := L) (q := 1) (K := K)) *ᵥ f) ^ 2 = nv f ^ 2 := by
    rw [nv_sq, nv_sq]
    let e : (Dat L 1 → Bool) → (Wire L 1 K → Bool) := fun d => Sum.elim d (fun _ => false)
    have he : Function.Injective e := fun a c hac => by
      funext x; exact congrFun hac (Sum.inl x)
    symm
    refine Finset.sum_of_injOn e he.injOn (by simp) (fun w _ hw => ?_) (fun d _ => ?_)
    · rw [iota_mulVec, if_neg, norm_zero, zero_pow two_ne_zero]
      intro hc
      apply hw
      refine ⟨fun x => w (Sum.inl x), by simp, ?_⟩
      funext v
      cases v with
      | inl x => rfl
      | inr a => exact (hc a).symm
    · rw [iota_mulVec]; simp [e]
  exact (sq_eq_sq₀ (nv_nonneg _) (nv_nonneg _)).mp h

lemma iota_pdiag (B : Finset (Site L)) (f : (Dat L 1 → Bool) → ℂ) :
    pdiag (evW (K := K) B) *ᵥ ((iota0 (L := L) (q := 1) (K := K)) *ᵥ f)
      = (iota0 (L := L) (q := 1) (K := K)) *ᵥ (pdiag (evD B) *ᵥ f) := by
  funext w
  have e : evW B w ↔ evD B (fun x => w (Sum.inl x)) := Iff.rfl
  unfold pdiag
  rw [Matrix.mulVec_diagonal, iota_mulVec, iota_mulVec]
  by_cases h : ∀ a, w (Sum.inr a) = false
  · simp only [if_pos h, Matrix.mulVec_diagonal, e]
  · simp only [if_neg h, mul_zero]

lemma flip_norm {α : Type} [Fintype α] [DecidableEq α] (P U F : Matrix α α ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) (hF : F ∈ unitary (Matrix α α ℂ))
    (hc : Commute (star U * P * U) F) (g : α → ℂ) :
    nv (P *ᵥ (U *ᵥ (F *ᵥ g))) = nv (P *ᵥ (U *ᵥ g)) := by
  set Q := star U * P * U with hQ
  have hUQ : U * Q = P * U := by
    rw [hQ, mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp hU).2, one_mul]
  have h1 : P * (U * F) = U * (F * Q) := by
    rw [← mul_assoc, ← hUQ, mul_assoc, hc.eq]
  have h2 : Q = star U * (P * U) := by rw [hQ, mul_assoc]
  have e1 : P *ᵥ (U *ᵥ (F *ᵥ g)) = U *ᵥ (F *ᵥ (Q *ᵥ g)) := by
    simp only [Matrix.mulVec_mulVec]; rw [h1]
  have e2 : Q *ᵥ g = star U *ᵥ (P *ᵥ (U *ᵥ g)) := by
    simp only [Matrix.mulVec_mulVec]; rw [← h2]
  rw [e1, nv_unitary U hU, nv_unitary F hF, e2, nv_unitary _ (Unitary.star_mem hU)]

lemma causal (C : Circuit (Wire L 1 K)) (hC : IsNN C)
    (V : Matrix (Dat L 1 → Bool) (Dat L 1 → Bool) ℂ) (ε : ℝ)
    (happ : ‖(C.matrix * iota0 (L := L) (q := 1) (K := K) - iota0 (L := L) (q := 1) (K := K) * V :
      Matrix (Wire L 1 K → Bool) (Dat L 1 → Bool) ℂ)‖ ≤ ε)
    (B : Finset (Site L)) (S : Finset (Dat L 1)) (hSB : ∀ s ∈ S, ∀ x ∈ B, C.depth < l1dist s.1 x)
    (hvac : pdiag (evD B) *ᵥ (V *ᵥ Pi.single (fun _ => false) 1) = 0) :
    nv (pdiag (evD B) *ᵥ (V *ᵥ Pi.single (fun d => decide (d ∈ S)) 1)) ≤ 2 * ε := by
  set I := iota0 (L := L) (q := 1) (K := K) with hI
  set P := pdiag (evW (K := K) B) with hP
  have herr : ∀ f : (Dat L 1 → Bool) → ℂ, nv f = 1 →
      nv (C.matrix *ᵥ (I *ᵥ f) - I *ᵥ (V *ᵥ f)) ≤ ε := by
    intro f hf
    have h := Matrix.l2_opNorm_mulVec (C.matrix * I - I * V) (WithLp.toLp 2 f)
    have e : (C.matrix * I - I * V) *ᵥ f = C.matrix *ᵥ (I *ᵥ f) - I *ᵥ (V *ᵥ f) := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change nv ((C.matrix * I - I * V) *ᵥ f) ≤ _ * nv f at h
    rw [e, hf, mul_one] at h
    exact le_trans h happ
  set e0 : (Dat L 1 → Bool) → ℂ := Pi.single (fun _ => false) 1 with he0
  set eS : (Dat L 1 → Bool) → ℂ := Pi.single (fun d => decide (d ∈ S)) 1 with heS
  set lS : List (Wire L 1 K) := S.toList.map Sum.inl with hlS
  set F := (lS.map fun v => wop v PX).prod with hF
  have hnodup : lS.Nodup := (Finset.nodup_toList S).map Sum.inl_injective
  have hzero : I *ᵥ e0 = Pi.single (fun _ => false) 1 := by
    funext w
    rw [hI, iota_mulVec, he0]
    simp only [Pi.single_apply]
    have : w = (fun _ => false) ↔ (∀ a, w (Sum.inr a) = false)
        ∧ (fun x => w (Sum.inl x)) = (fun _ => false) := by
      constructor
      · rintro rfl; exact ⟨fun _ => rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext v
        cases v with
        | inl x => exact congrFun h2 x
        | inr a => exact h1 a
    simp only [this, ite_and]
  have hFS : F *ᵥ (I *ᵥ e0) = I *ᵥ eS := by
    letI : BEq (Wire L 1 K) := instBEqOfDecidableEq
    rw [hzero, hF, flips_mulVec lS hnodup]
    funext w
    rw [hI, iota_mulVec, heS]
    simp only [Pi.single_apply]
    have : w = (fun v : Wire L 1 K => decide (v ∈ lS)) ↔ (∀ a, w (Sum.inr a) = false)
        ∧ (fun x => w (Sum.inl x)) = (fun d => decide (d ∈ S)) := by
      have m1 : ∀ x : Dat L 1, (Sum.inl x : Wire L 1 K) ∈ lS ↔ x ∈ S := fun x => by
        simp [hlS]
      have m2 : ∀ a : Anc L K, (Sum.inr a : Wire L 1 K) ∉ lS := fun a => by simp [hlS]
      constructor
      · rintro rfl
        refine ⟨fun a => by simpa using m2 a, funext fun x => ?_⟩
        simp only [m1]
      · rintro ⟨h1, h2⟩
        funext v
        cases v with
        | inl x => simp only [m1]; exact congrFun h2 x
        | inr a => rw [h1 a]; simp [m2 a]
    simp only [this, ite_and]
  obtain ⟨hQ, hU⟩ := circuit_cone C hC (↑B) 0 P (pdiag_local B)
  rw [zero_add] at hQ
  set U := C.matrix with hUdef
  set Q := star U * P * U with hQdef
  have hFQ : Commute Q F := by
    refine commute_list_prod _ _ (fun x hx => ?_)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    refine (hQ _ ?_ _).symm
    rintro ⟨x, hx, hd⟩
    have := hSB s (Finset.mem_toList.mp hs) x hx
    change l1dist s.1 x ≤ C.length at hd
    unfold Circuit.depth at this
    omega
  have hFU : F ∈ unitary (Matrix (Wire L 1 K → Bool) (Wire L 1 K → Bool) ℂ) := by
    refine Submonoid.list_prod_mem _ (fun x hx => ?_)
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    have sX : star PX = PX := by
      ext a c; cases a <;> cases c <;> simp [PX, Matrix.star_apply]
    have mX : PX * PX = 1 := by
      ext a c; cases a <;> cases c <;> simp [PX, Matrix.mul_apply]
    rw [Unitary.mem_iff, wop_star, sX, wop_mul, mX, wop_one]
    exact ⟨rfl, rfl⟩
  have hflip : nv (P *ᵥ (U *ᵥ (I *ᵥ eS))) = nv (P *ᵥ (U *ᵥ (I *ᵥ e0))) := by
    rw [← hFS]
    exact flip_norm P U F hU hFU (hQdef ▸ hFQ) _
  have hI1 : nv e0 = 1 := nv_single _
  have hI2 : nv eS = 1 := nv_single _
  have hb : nv (P *ᵥ (U *ᵥ (I *ᵥ e0))) ≤ ε := by
    have hz : P *ᵥ (I *ᵥ (V *ᵥ e0)) = 0 := by
      rw [hP, hI, iota_pdiag, hvac, Matrix.mulVec_zero]
    have : P *ᵥ (U *ᵥ (I *ᵥ e0)) = P *ᵥ (U *ᵥ (I *ᵥ e0) - I *ᵥ (V *ᵥ e0)) := by
      rw [Matrix.mulVec_sub, hz, sub_zero]
    rw [this]
    exact le_trans (nv_pdiag_le _ _) (herr e0 hI1)
  have hfin : nv (pdiag (evD B) *ᵥ (V *ᵥ eS)) = nv (P *ᵥ (I *ᵥ (V *ᵥ eS))) := by
    rw [hP, hI, iota_pdiag, iota_nv]
  rw [hfin]
  have hsplit : P *ᵥ (I *ᵥ (V *ᵥ eS))
      = P *ᵥ (I *ᵥ (V *ᵥ eS) - U *ᵥ (I *ᵥ eS)) + P *ᵥ (U *ᵥ (I *ᵥ eS)) := by
    rw [← Matrix.mulVec_add, sub_add_cancel]
  rw [hsplit]
  refine le_trans (nv_add_le _ _) ?_
  have h1 : nv (P *ᵥ (I *ᵥ (V *ᵥ eS) - U *ᵥ (I *ᵥ eS))) ≤ ε := by
    refine le_trans (nv_pdiag_le _ _) ?_
    rw [nv_sub_rev]
    exact herr eS hI2
  rw [hflip]
  linarith

end Circ

end OptLocalHamSim.Dev.T17
end

section
/-! The XXZ Hamiltonian on dilute configurations. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.T17

open OptLocalHamSim OptLocalHamSim.Supplement Complex

variable {D ℓ : ℕ}

abbrev St (D ℓ : ℕ) : Type := Site (fun _ : Fin D => ℓ)
abbrev Cf (D ℓ : ℕ) : Type := Dat (fun _ : Fin D => ℓ) 1 → Bool

/-- Basis vector. -/
noncomputable def ket (w : Cf D ℓ) : Cf D ℓ → ℂ := Pi.single w 1

noncomputable def swp (w : Cf D ℓ) (x y : St D ℓ) : Cf D ℓ := w ∘ Equiv.swap (x, 0) (y, 0)

noncomputable def zz (w : Cf D ℓ) (x y : St D ℓ) : ℂ := if w (x,0) = w (y,0) then 1 else -1

lemma pauliOn_pair (x y : St D ℓ) (h : x ≠ y) (m : Matrix Bool Bool ℂ) (v w : Cf D ℓ) :
    pauliOn {x, y} m v w = if (∀ j : Dat (fun _ : Fin D => ℓ) 1, j.1 ∉ ({x,y} : Finset (St D ℓ)) → v j = w j)
      then m (v (x,0)) (w (x,0)) * m (v (y,0)) (w (y,0)) else 0 := by
  unfold pauliOn
  rw [Matrix.of_apply]
  split <;> rename_i hh
  · rw [Finset.prod_pair h]
  · rfl

lemma term_mulVec (x y : St D ℓ) (h : x ≠ y) (hb : IsBond ({x,y} : Finset (St D ℓ))) (Δ : ℝ) (w : Cf D ℓ) :
    xxzTerm (L := fun _ : Fin D => ℓ) 1 Δ {x,y} *ᵥ ket w
      = (if w (x,0) ≠ w (y,0) then ket (swp w x y) else 0) + ((Δ:ℂ) * zz w x y) • ket w := by
  funext v
  have hne : ((x, 0) : Dat (fun _ : Fin D => ℓ) 1) ≠ (y, 0) := fun e => h (congrArg Prod.fst e)
  have hj : ∀ j : Dat (fun _ : Fin D => ℓ) 1, j.1 ∉ ({x,y} : Finset (St D ℓ)) ↔ j ≠ (x,0) ∧ j ≠ (y,0) := by
    intro j
    have e : ∀ s : St D ℓ, j = (s, 0) ↔ j.1 = s := by
      intro s
      constructor
      · intro hh; rw [hh]
      · intro hh; exact Prod.ext hh (Subsingleton.elim _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Ne, e]
  have lhs : (xxzTerm (L := fun _ : Fin D => ℓ) 1 Δ {x,y} *ᵥ ket w) v
      = xxzTerm (L := fun _ : Fin D => ℓ) 1 Δ {x,y} v w := by
    unfold ket
    rw [Matrix.mulVec_single_one]; rfl
  rw [lhs]
  unfold xxzTerm
  rw [if_pos hb]
  simp only [ofReal_one, one_smul, Matrix.add_apply, Matrix.smul_apply, pauliOn_pair x y h,
    smul_eq_mul]
  have rhs : ((if w (x,0) ≠ w (y,0) then ket (swp w x y) else 0) + ((Δ:ℂ) * zz w x y) • ket w) v
      = (if w (x,0) ≠ w (y,0) ∧ v = swp w x y then 1 else 0)
        + (Δ:ℂ) * zz w x y * (if v = w then 1 else 0) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply, ite_and]
    split <;> simp [Pi.single_apply]
  rw [rhs]
  have hsx : swp w x y (x,0) = w (y,0) := by simp [swp]
  have hsy : swp w x y (y,0) = w (x,0) := by simp [swp]
  have hso : ∀ j, j ≠ (x,0) → j ≠ (y,0) → swp w x y j = w j := by
    intro j h1 h2; simp [swp, Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases hag : ∀ j : Dat (fun _ : Fin D => ℓ) 1, j.1 ∉ ({x,y} : Finset (St D ℓ)) → v j = w j
  · simp only [if_pos hag]
    have ev : v = w ↔ v (x,0) = w (x,0) ∧ v (y,0) = w (y,0) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext j
        by_cases a : j = (x,0)
        · rw [a]; exact h1
        by_cases c : j = (y,0)
        · rw [c]; exact h2
        exact hag j ((hj j).mpr ⟨a, c⟩)
    have es : v = swp w x y ↔ v (x,0) = w (y,0) ∧ v (y,0) = w (x,0) := by
      constructor
      · intro e; rw [e]; exact ⟨hsx, hsy⟩
      · rintro ⟨h1, h2⟩
        funext j
        by_cases a : j = (x,0)
        · rw [a, hsx]; exact h1
        by_cases c : j = (y,0)
        · rw [c, hsy]; exact h2
        rw [hso j a c]
        exact hag j ((hj j).mpr ⟨a, c⟩)
    simp only [ev, es, zz]
    cases v (x,0) <;> cases v (y,0) <;> cases w (x,0) <;> cases w (y,0) <;>
      simp [CompNonlocal.pauli] <;> ring
  · simp only [if_neg hag]
    have h1 : v ≠ w := fun e => hag (fun j _ => by rw [e])
    have h2 : v ≠ swp w x y := by
      intro e
      apply hag
      intro j hjj
      obtain ⟨a, c⟩ := (hj j).mp hjj
      rw [e, hso j a c]
    simp [h1, h2]

lemma pauli_herm (k : Fin 3) (a c : Bool) :
    star (CompNonlocal.pauli k c a) = CompNonlocal.pauli k a c := by
  fin_cases k <;> cases a <;> cases c <;> simp [CompNonlocal.pauli]

lemma pauliOn_herm (Z : Finset (St D ℓ)) (k : Fin 3) :
    star (pauliOn Z (CompNonlocal.pauli k)) = pauliOn Z (CompNonlocal.pauli k) := by
  ext v w
  rw [Matrix.star_apply]
  simp only [pauliOn, Matrix.of_apply]
  have : (∀ j : Dat (fun _ : Fin D => ℓ) 1, j.1 ∉ Z → w j = v j)
      ↔ (∀ j : Dat (fun _ : Fin D => ℓ) 1, j.1 ∉ Z → v j = w j) :=
    forall_congr' fun _ => imp_congr_right fun _ => eq_comm
  simp only [this]
  split
  · rw [star_prod]
    exact Finset.prod_congr rfl fun s _ => pauli_herm _ _ _
  · simp

lemma ham_star (Δ : ℝ) :
    star (hXXZ (fun _ : Fin D => ℓ) 1 Δ) = hXXZ (fun _ : Fin D => ℓ) 1 Δ := by
  unfold hXXZ Ham
  rw [star_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold xxzTerm
  split
  · simp only [ofReal_one, one_smul, star_add, star_smul, pauliOn_herm]
    simp
  · simp

lemma ham_scale (J Δ : ℝ) :
    hXXZ (fun _ : Fin D => ℓ) J Δ = (J:ℂ) • hXXZ (fun _ : Fin D => ℓ) 1 Δ := by
  unfold hXXZ Ham
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold xxzTerm
  split
  · simp only [ofReal_one, one_smul]
  · simp

open Classical in
noncomputable def bonds (D ℓ : ℕ) : Finset (Finset (St D ℓ)) := Finset.univ.filter IsBond

lemma ham_sum (Δ : ℝ) (v : Cf D ℓ → ℂ) :
    hXXZ (fun _ : Fin D => ℓ) 1 Δ *ᵥ v
      = ∑ Z ∈ bonds D ℓ, xxzTerm (L := fun _ : Fin D => ℓ) 1 Δ Z *ᵥ v := by
  classical
  unfold hXXZ Ham bonds
  rw [Matrix.sum_mulVec, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ => ?_
  split
  · rfl
  · rename_i h
    unfold xxzTerm
    rw [if_neg h, Matrix.zero_mulVec]

lemma l1_ne {x y : St D ℓ} (h : l1dist x y = 1) : x ≠ y := by
  intro e; rw [e, l1dist_self] at h; exact absurd h zero_ne_one

/-- Excitations exactly on the sites `W`. -/
def cfg (W : Finset (St D ℓ)) : Cf D ℓ := fun d => decide (d.1 ∈ W)

lemma cfg_inj : Function.Injective (cfg (D := D) (ℓ := ℓ)) := by
  intro A B h
  ext x
  have := congrFun h (x, 0)
  simpa [cfg] using this

/-! ### Neighbours of interior sites -/

def Interior (p : St D ℓ) : Prop := ∀ r, 1 ≤ (p r).val ∧ (p r).val + 2 ≤ ℓ

def nbv (v : ℕ) (s : Bool) : ℕ := if s then v + 1 else v - 1

def nb (p : St D ℓ) (a : Fin D × Bool) : St D ℓ :=
  Function.update p a.1
    (if h : nbv (p a.1).val a.2 < ℓ then ⟨nbv (p a.1).val a.2, h⟩ else p a.1)

lemma nb_val_same (p : St D ℓ) (hp : Interior p) (a : Fin D × Bool) :
    (nb p a a.1).val = nbv (p a.1).val a.2 := by
  have : nbv (p a.1).val a.2 < ℓ := by
    have := hp a.1; unfold nbv; split <;> omega
  simp [nb, this]

lemma nb_val_other (p : St D ℓ) (a : Fin D × Bool) (r : Fin D) (h : r ≠ a.1) :
    nb p a r = p r := by
  simp [nb, Function.update_of_ne h]

lemma l1dist_single {p z : St D ℓ} (r : Fin D) (h : ∀ r', r' ≠ r → z r' = p r') :
    l1dist p z = Int.natAbs ((p r : ℤ) - (z r : ℤ)) := by
  unfold l1dist
  refine Finset.sum_eq_single r (fun r' _ hr => ?_) (by simp)
  rw [h r' hr, sub_self]; rfl

lemma nb_adj (p : St D ℓ) (hp : Interior p) (a : Fin D × Bool) : l1dist p (nb p a) = 1 := by
  rw [l1dist_single a.1 (fun r hr => nb_val_other p a r hr), nb_val_same p hp]
  have := hp a.1
  unfold nbv; split <;> omega

lemma nb_inj (p : St D ℓ) (hp : Interior p) : Function.Injective (nb p) := by
  intro a c h
  have h1 : a.1 = c.1 := by
    by_contra hne
    have e1 := nb_val_same p hp a
    rw [h, nb_val_other p c a.1 hne] at e1
    have := hp a.1
    unfold nbv at e1; split at e1 <;> omega
  have e1 := nb_val_same p hp a
  have e2 := nb_val_same p hp c
  rw [h, h1, e2] at e1
  refine Prod.ext h1 ?_
  have := hp c.1
  revert e1
  unfold nbv
  cases a.2 <;> cases c.2 <;> simp <;> omega

lemma nb_exists (p z : St D ℓ) (hp : Interior p) (h : l1dist p z = 1) : ∃ a, z = nb p a := by
  have : ∃ r, (p r : ℤ) ≠ (z r : ℤ) := by
    by_contra hc
    push Not at hc
    have : l1dist p z = 0 := by
      unfold l1dist
      exact Finset.sum_eq_zero fun r _ => by rw [hc r, sub_self]; rfl
    omega
  obtain ⟨r, hr⟩ := this
  have hsum : Int.natAbs ((p r : ℤ) - (z r : ℤ))
      + ∑ r' ∈ Finset.univ.erase r, Int.natAbs ((p r' : ℤ) - (z r' : ℤ)) = 1 := by
    rw [Finset.add_sum_erase _ (fun r' => Int.natAbs ((p r' : ℤ) - (z r' : ℤ))) (Finset.mem_univ r)]
    exact h
  have h0 : ∑ r' ∈ Finset.univ.erase r, Int.natAbs ((p r' : ℤ) - (z r' : ℤ)) = 0 := by omega
  have h1 : Int.natAbs ((p r : ℤ) - (z r : ℤ)) = 1 := by omega
  have hoth : ∀ r', r' ≠ r → z r' = p r' := by
    intro r' hr'
    have := Finset.sum_eq_zero_iff.mp h0 r' (Finset.mem_erase.mpr ⟨hr', Finset.mem_univ _⟩)
    apply Fin.ext; omega
  refine ⟨(r, decide ((z r).val = (p r).val + 1)), ?_⟩
  funext r'
  apply Fin.ext
  by_cases hr' : r' = r
  · subst hr'
    have e := nb_val_same p hp (r', decide ((z r').val = (p r').val + 1))
    dsimp only at e
    rw [e]
    unfold nbv
    by_cases c : (z r').val = (p r').val + 1
    · simp [c]
    · simp only [c, decide_false, Bool.false_eq_true, if_false]; omega
  · rw [hoth r' hr', nb_val_other p _ r' hr']

lemma pair_bond (p : St D ℓ) (hp : Interior p) (a) : IsBond ({p, nb p a} : Finset (St D ℓ)) :=
  ⟨p, nb p a, nb_adj p hp a, rfl⟩

lemma bonds_containing (p : St D ℓ) (hp : Interior p) :
    (bonds D ℓ).filter (fun Z => p ∈ Z) = Finset.univ.image (fun a => ({p, nb p a} : Finset (St D ℓ))) := by
  classical
  ext Z
  simp only [bonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y, hxy, rfl⟩, hmem⟩
    rcases Finset.mem_insert.mp hmem with e | e
    · subst e
      obtain ⟨a, ha⟩ := nb_exists p y hp hxy
      exact ⟨a, by rw [ha]⟩
    · rw [Finset.mem_singleton] at e
      subst e
      rw [l1dist_comm] at hxy
      obtain ⟨a, ha⟩ := nb_exists p x hp hxy
      exact ⟨a, by rw [ha, Finset.pair_comm]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨pair_bond p hp a, Finset.mem_insert_self _ _⟩

lemma pair_nb_inj (p : St D ℓ) (hp : Interior p) :
    Function.Injective (fun a => ({p, nb p a} : Finset (St D ℓ))) := by
  intro a c h
  apply nb_inj p hp
  have : nb p a ∈ ({p, nb p c} : Finset (St D ℓ)) := by
    have h' : ({p, nb p a} : Finset (St D ℓ)) = {p, nb p c} := h
    rw [← h']; simp
  rcases Finset.mem_insert.mp this with e | e
  · exact absurd e.symm (l1_ne (nb_adj p hp a))
  · exact Finset.mem_singleton.mp e

lemma card_bonds_containing (p : St D ℓ) (hp : Interior p) :
    ((bonds D ℓ).filter (fun Z => p ∈ Z)).card = 2 * D := by
  rw [bonds_containing p hp, Finset.card_image_of_injective _ (pair_nb_inj p hp)]
  simp [mul_comm]

/-- Action of the Hamiltonian on a configuration of interior, pairwise non-adjacent excitations. -/
lemma ham_cfg (Δ : ℝ) (W : Finset (St D ℓ)) (hint : ∀ p ∈ W, Interior p)
    (hsep : ∀ p ∈ W, ∀ q ∈ W, l1dist p q ≠ 1) :
    hXXZ (fun _ : Fin D => ℓ) 1 Δ *ᵥ ket (cfg W)
      = ((Δ:ℂ) * ((bonds D ℓ).card - 2 * (W.card * (2 * D)))) • ket (cfg W)
        + ∑ p ∈ W, ∑ a : Fin D × Bool, ket (cfg (insert (nb p a) (W.erase p))) := by
  classical
  -- decompose each bond term
  have hbond : ∀ Z ∈ bonds D ℓ, xxzTerm (L := fun _ : Fin D => ℓ) 1 Δ Z *ᵥ ket (cfg W)
      = (∑ p ∈ W, ∑ a : Fin D × Bool, if Z = {p, nb p a} ∧ nb p a ∉ W then
            ket (cfg (insert (nb p a) (W.erase p))) else 0)
        + ((Δ:ℂ) * (1 - 2 * ∑ p ∈ W, if p ∈ Z then (1:ℂ) else 0)) • ket (cfg W) := by
    intro Z hZ
    have hZb : IsBond Z := (Finset.mem_filter.mp hZ).2
    obtain ⟨x, y, hxy, rfl⟩ := hZb
    have hne := l1_ne hxy
    have hnot : ¬ (x ∈ W ∧ y ∈ W) := fun ⟨a, c⟩ => hsep x a y c hxy
    rw [term_mulVec x y hne (Finset.mem_filter.mp hZ).2]
    have hz : zz (cfg W) x y = 1 - 2 * ∑ p ∈ W, if p ∈ ({x,y} : Finset (St D ℓ)) then (1:ℂ) else 0 := by
      have : (∑ p ∈ W, if p ∈ ({x,y} : Finset (St D ℓ)) then (1:ℂ) else 0)
          = (if x ∈ W then 1 else 0) + (if y ∈ W then 1 else 0) := by
        have : ∀ p, (if p ∈ ({x,y} : Finset (St D ℓ)) then (1:ℂ) else 0)
            = (if p = x then 1 else 0) + (if p = y then 1 else 0) := by
          intro p
          by_cases h1 : p = x
          · subst h1; simp [hne]
          · by_cases h2 : p = y
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      rw [this]
      unfold zz cfg
      by_cases h1 : x ∈ W
      · have h2 : y ∉ W := fun c => hnot ⟨h1, c⟩
        simp [h1, h2]; norm_num
      · by_cases h2 : y ∈ W
        · simp [h1, h2]; norm_num
        · simp [h1, h2]
    rw [hz]
    congr 1
    -- hopping part
    have key : ∀ u v : St D ℓ, u ∈ W → v ∉ W → l1dist u v = 1 → ({x,y} : Finset (St D ℓ)) = {u,v} →
        (∑ p ∈ W, ∑ a : Fin D × Bool, if ({x,y} : Finset (St D ℓ)) = {p, nb p a} ∧ nb p a ∉ W then
            ket (cfg (insert (nb p a) (W.erase p))) else 0)
          = ket (cfg (insert v (W.erase u))) := by
      intro u v hu hv huv he
      obtain ⟨a0, ha0⟩ := nb_exists u v (hint u hu) huv
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single a0]
        · rw [← ha0, if_pos ⟨he, hv⟩]
        · intro a _ ha
          rw [if_neg]
          rintro ⟨h1, _⟩
          apply ha
          apply pair_nb_inj u (hint u hu)
          show ({u, nb u a} : Finset (St D ℓ)) = {u, nb u a0}
          rw [← h1, he, ha0]
        · simp
      · intro p hp hpu
        refine Finset.sum_eq_zero fun a _ => if_neg ?_
        rintro ⟨h1, _⟩
        have : p ∈ ({u,v} : Finset (St D ℓ)) := by rw [← he, h1]; simp
        rcases Finset.mem_insert.mp this with e | e
        · exact hpu e
        · rw [Finset.mem_singleton] at e; exact hv (e ▸ hp)
      · exact fun h => absurd hu h
    have hsw : ∀ u v : St D ℓ, u ∈ W → v ∉ W → swp (cfg W) u v = cfg (insert v (W.erase u)) := by
      intro u v hu hv
      have huv : u ≠ v := fun e => hv (e ▸ hu)
      funext d
      have hd : ∀ s : St D ℓ, d = (s, 0) ↔ d.1 = s := fun s =>
        ⟨fun h => by rw [h], fun h => Prod.ext h (Subsingleton.elim _ _)⟩
      unfold swp
      rw [Function.comp_apply, Equiv.swap_apply_def]
      unfold cfg
      by_cases h1 : d.1 = u
      · rw [if_pos ((hd u).mpr h1)]
        simp [h1, huv, hv]
      · rw [if_neg (fun c => h1 ((hd u).mp c))]
        by_cases h2 : d.1 = v
        · rw [if_pos ((hd v).mpr h2)]
          simp [h2, hu]
        · rw [if_neg (fun c => h2 ((hd v).mp c))]
          simp [h1, h2]
    have hswc : swp (cfg W) x y = swp (cfg W) y x := by
      unfold swp; rw [Equiv.swap_comm]
    by_cases h1 : x ∈ W
    · have h2 : y ∉ W := fun c => hnot ⟨h1, c⟩
      rw [if_pos (by simp [cfg, h1, h2]), hsw x y h1 h2, key x y h1 h2 hxy rfl]
    · by_cases h2 : y ∈ W
      · rw [if_pos (by simp [cfg, h1, h2]), hswc, hsw y x h2 h1,
          key y x h2 h1 (by rwa [l1dist_comm]) (Finset.pair_comm _ _)]
      · rw [if_neg (by simp [cfg, h1, h2])]
        symm
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun a _ => if_neg ?_
        rintro ⟨e, _⟩
        have : p ∈ ({x,y} : Finset (St D ℓ)) := by rw [e]; simp
        rcases Finset.mem_insert.mp this with c | c
        · exact h1 (c ▸ hp)
        · rw [Finset.mem_singleton] at c; exact h2 (c ▸ hp)
  rw [ham_sum, Finset.sum_congr rfl hbond, Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [← Finset.sum_smul, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_comm]
    have : ∀ p ∈ W, (∑ Z ∈ bonds D ℓ, if p ∈ Z then (1:ℂ) else 0) = 2 * D := by
      intro p hp
      rw [Finset.sum_boole, card_bonds_containing p (hint p hp)]
      push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hz : nb p a ∈ W
    · exact absurd (nb_adj p (hint p hp) a) (hsep p hp _ hz)
    · simp only [hz, not_false_eq_true, and_true]
      rw [Finset.sum_ite_eq' (bonds D ℓ), if_pos]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair_bond p (hint p hp) a⟩

end OptLocalHamSim.Dev.T17
end

section
/-! Separated probes: the product reference state and the main inequality. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.T17

open OptLocalHamSim OptLocalHamSim.Supplement Complex ConstDepthUnitary

variable {D ℓ K b : ℕ}

abbrev Off (D b : ℕ) : Type := Fin D → Fin (2*b+1)

/-- Admissible probe centres. -/
structure Probes (D ℓ K b : ℕ) where
  c : Fin K → Fin D → ℕ
  lo : ∀ i r, b + 1 ≤ c i r
  hi : ∀ i r, c i r + b + 2 ≤ ℓ
  sep : ∀ i j, i ≠ j → ∃ r, c i r + 2*b+2 ≤ c j r ∨ c j r + 2*b+2 ≤ c i r

namespace Probes

variable (P : Probes D ℓ K b)

def pos (i : Fin K) (o : Off D b) : St D ℓ :=
  fun r => ⟨P.c i r - b + (o r).val, by
    show _ < ℓ
    have := P.lo i r; have := P.hi i r; have := (o r).isLt; omega⟩

lemma pos_val (i o r) : (P.pos i o r).val = P.c i r - b + (o r).val := rfl

lemma interior (i o) : Interior (P.pos i o) := by
  intro r
  have := P.lo i r; have := P.hi i r; have := (o r).isLt
  rw [pos_val]; omega

lemma far {i j : Fin K} (h : i ≠ j) (o o' : Off D b) : 2 ≤ l1dist (P.pos i o) (P.pos j o') := by
  obtain ⟨r, hr⟩ := P.sep i j h
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun r => Int.natAbs ((P.pos i o r : ℤ) - (P.pos j o' r : ℤ))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ r))
  have := P.lo i r; have := P.lo j r; have := (o r).isLt; have := (o' r).isLt
  have e1 := P.pos_val i o r
  have e2 := P.pos_val j o' r
  omega

lemma pos_eq {i j : Fin K} {o o' : Off D b} (h : P.pos i o = P.pos j o') : i = j ∧ o = o' := by
  have hij : i = j := by
    by_contra hne
    have := P.far hne o o'
    rw [h, l1dist_self] at this
    omega
  subst hij
  refine ⟨rfl, funext fun r => Fin.ext ?_⟩
  have := congrArg (fun p : St D ℓ => (p r).val) h
  simp only [pos_val] at this
  omega

def W (y : Fin K → Off D b) : Finset (St D ℓ) := Finset.univ.image fun i => P.pos i (y i)

lemma mem_W {y x} : x ∈ P.W y ↔ ∃ i, P.pos i (y i) = x := by simp [W]

lemma pos_mem_W {y i o} : P.pos i o ∈ P.W y ↔ y i = o := by
  rw [mem_W]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨rfl, h⟩ := P.pos_eq hj
    exact h
  · rintro rfl; exact ⟨i, rfl⟩

lemma W_inj : Function.Injective P.W := by
  intro y y' h
  funext i
  have : P.pos i (y i) ∈ P.W y' := by rw [← h, P.pos_mem_W]
  exact (P.pos_mem_W.mp this).symm

lemma pos_inj_i (y : Fin K → Off D b) : Function.Injective fun i => P.pos i (y i) :=
  fun _ _ h => (P.pos_eq h).1

lemma card_W (y) : (P.W y).card = K := by
  rw [W, Finset.card_image_of_injective _ (P.pos_inj_i y), Finset.card_univ, Fintype.card_fin]

lemma W_interior (y) : ∀ p ∈ P.W y, Interior p := by
  intro p hp
  obtain ⟨i, rfl⟩ := P.mem_W.mp hp
  exact P.interior _ _

lemma W_sep (y) : ∀ p ∈ P.W y, ∀ q ∈ P.W y, l1dist p q ≠ 1 := by
  intro p hp q hq
  obtain ⟨i, rfl⟩ := P.mem_W.mp hp
  obtain ⟨j, rfl⟩ := P.mem_W.mp hq
  by_cases h : i = j
  · subst h; rw [l1dist_self]; omega
  · have := P.far h (y i) (y j); omega

end Probes

/-- Move inside the cube, if possible. -/
def step (o : Off D b) (a : Fin D × Bool) : Option (Off D b) :=
  if h : nbv (o a.1).val a.2 < 2*b+1 ∧ (a.2 = false → 0 < (o a.1).val) then
    some (Function.update o a.1 ⟨nbv (o a.1).val a.2, h.1⟩) else none

lemma step_some_iff (o o' : Off D b) (a : Fin D × Bool) :
    step o a = some o' ↔ (∀ r, r ≠ a.1 → o' r = o r) ∧
      (if a.2 then (o' a.1).val = (o a.1).val + 1 else (o' a.1).val + 1 = (o a.1).val) := by
  obtain ⟨r0, s⟩ := a
  unfold step
  dsimp only
  constructor
  · intro h
    by_cases hc : nbv (o r0).val s < 2*b+1 ∧ (s = false → 0 < (o r0).val)
    · rw [dif_pos hc] at h
      have h := Option.some.inj h
      subst h
      refine ⟨fun r hr => Function.update_of_ne hr _ _, ?_⟩
      rw [Function.update_self]
      cases s
      · have := hc.2 rfl
        show nbv (o r0).val false + 1 = (o r0).val
        simp only [nbv, Bool.false_eq_true, if_false]; omega
      · show nbv (o r0).val true = (o r0).val + 1
        simp [nbv]
    · rw [dif_neg hc] at h
      exact absurd h (by simp)
  · rintro ⟨h1, h2⟩
    have hlt := (o' r0).isLt
    have hv : nbv (o r0).val s = (o' r0).val := by
      cases s
      · simp only [nbv, Bool.false_eq_true, if_false] at h2 ⊢; omega
      · simp only [nbv, if_true] at h2 ⊢; omega
    have hc : nbv (o r0).val s < 2*b+1 ∧ (s = false → 0 < (o r0).val) := by
      refine ⟨by omega, fun hs => ?_⟩
      subst hs
      simp only [Bool.false_eq_true, if_false] at h2; omega
    rw [dif_pos hc]
    congr 1
    funext r
    by_cases hr : r = r0
    · subst hr
      rw [Function.update_self]
      exact Fin.ext hv
    · rw [Function.update_of_ne hr, h1 r hr]

lemma step_symm (o o' : Off D b) (a : Fin D × Bool) :
    step o a = some o' ↔ step o' (a.1, !a.2) = some o := by
  rw [step_some_iff, step_some_iff]
  refine and_congr (forall_congr' fun r => imp_congr_right fun _ => eq_comm) ?_
  cases a.2 <;> simp [eq_comm]

lemma step_none_iff (o : Off D b) (a : Fin D × Bool) :
    step o a = none ↔ (o a.1).val = (if a.2 then 2*b else 0) := by
  obtain ⟨r0, s⟩ := a
  have hlt := (o r0).isLt
  have key : (nbv (o r0).val s < 2*b+1 ∧ (s = false → 0 < (o r0).val))
      ↔ ¬ (o r0).val = (if s then 2*b else 0) := by
    cases s
    · simp only [nbv, Bool.false_eq_true, if_false, forall_const]; omega
    · simp only [nbv, if_true, Bool.true_eq_false, false_implies, and_true]; omega
  unfold step
  dsimp only
  by_cases hc : nbv (o r0).val s < 2*b+1 ∧ (s = false → 0 < (o r0).val)
  · rw [dif_pos hc]
    simp only [reduceCtorEq, false_iff]
    exact key.mp hc
  · rw [dif_neg hc]
    simp only [true_iff]
    exact not_not.mp (fun h => hc (key.mpr h))

namespace Probes

variable (P : Probes D ℓ K b)

lemma nb_step (i : Fin K) (o o' : Off D b) (a) (h : step o a = some o') :
    nb (P.pos i o) a = P.pos i o' := by
  rw [step_some_iff] at h
  funext r
  apply Fin.ext
  by_cases hr : r = a.1
  · subst hr
    rw [nb_val_same _ (P.interior i o), pos_val, pos_val]
    have := P.lo i a.1
    unfold nbv
    cases hs : a.2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
  · rw [nb_val_other _ _ _ hr, pos_val, pos_val, h.1 r hr]

/-- A move leaving the cube lands outside every cube. -/
lemma nb_exit (i : Fin K) (o : Off D b) (a) (h : step o a = none) (j : Fin K) (o' : Off D b) :
    nb (P.pos i o) a ≠ P.pos j o' := by
  rw [step_none_iff] at h
  intro e
  have hz : l1dist (P.pos i o) (P.pos j o') = 1 := by
    rw [← e]; exact nb_adj _ (P.interior i o) a
  by_cases hij : i = j
  · subst hij
    have e1 := congrArg (fun p : St D ℓ => (p a.1).val) e
    simp only at e1
    rw [nb_val_same _ (P.interior i o), pos_val, pos_val] at e1
    have := P.lo i a.1
    have := (o' a.1).isLt
    unfold nbv at e1
    cases hs : a.2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h e1 <;> omega
  · have := P.far hij o o'; omega

lemma exit_inj (i : Fin K) (y y' : Fin K → Off D b) (a a' : Fin D × Bool)
    (h : step (y i) a = none) (h' : step (y' i) a' = none)
    (e : insert (nb (P.pos i (y i)) a) ((P.W y).erase (P.pos i (y i)))
      = insert (nb (P.pos i (y' i)) a') ((P.W y').erase (P.pos i (y' i)))) :
    y = y' ∧ a = a' := by
  set z := nb (P.pos i (y i)) a with hz
  set z' := nb (P.pos i (y' i)) a' with hz'
  have hzz : z = z' := by
    have : z ∈ insert z' ((P.W y').erase (P.pos i (y' i))) := by
      rw [← e]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp this with c | c
    · exact c
    · obtain ⟨j, hj⟩ := P.mem_W.mp (Finset.mem_of_mem_erase c)
      exact absurd hj.symm (P.nb_exit i (y i) a h j (y' j))
  have hoth : ∀ j, j ≠ i → y j = y' j := by
    intro j hj
    have : P.pos j (y j) ∈ insert z ((P.W y).erase (P.pos i (y i))) := by
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, P.pos_mem_W.mpr rfl⟩)
      exact fun c => hj (P.pos_eq c).1
    rw [e] at this
    rcases Finset.mem_insert.mp this with c | c
    · exact absurd c.symm (P.nb_exit i (y' i) a' h' j (y j))
    · exact (P.pos_mem_W.mp (Finset.mem_of_mem_erase c)).symm
  rw [step_none_iff] at h h'
  have hval : ∀ r, (z r).val = (z' r).val := fun r => by rw [hzz]
  have hr : a.1 = a'.1 := by
    by_contra hne
    have e1 := hval a.1
    rw [hz, hz', nb_val_same _ (P.interior i (y i)), nb_val_other _ _ _ hne, pos_val, pos_val] at e1
    have := P.lo i a.1
    have := (y' i a.1).isLt
    unfold nbv at e1
    cases hs : a.2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h e1 <;> omega
  have e1 := hval a.1
  rw [hz, hz', nb_val_same _ (P.interior i (y i)), pos_val] at e1
  have e2 : (nb (P.pos i (y' i)) a' a.1).val = nbv (P.c i a.1 - b + (y' i a.1).val) a'.2 := by
    rw [hr, nb_val_same _ (P.interior i (y' i)), pos_val]
  rw [e2] at e1
  rw [← hr] at h'
  have := P.lo i a.1
  have hs : a.2 = a'.2 := by
    unfold nbv at e1
    cases hs : a.2 <;> cases hs' : a'.2 <;> simp only [hs, hs', Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] at h h' e1 ⊢ <;> omega
  refine ⟨?_, Prod.ext hr hs⟩
  funext j
  by_cases hj : j = i
  · subst hj
    funext r
    apply Fin.ext
    by_cases hr' : r = a.1
    · subst hr'
      rw [h, h', hs]
    · have e3 := hval r
      rw [hz, hz', nb_val_other _ _ _ hr', nb_val_other _ _ _ (hr ▸ hr'), pos_val, pos_val] at e3
      omega
  · exact hoth j hj

end Probes

/-! ### Product amplitudes -/

noncomputable def amp (b : ℕ) (t : ℝ) (o : Off D b) : ℂ := ∏ r, phi b t (o r)

noncomputable def Amp (b : ℕ) (t : ℝ) (y : Fin K → Off D b) : ℂ := ∏ i, amp b t (y i)

noncomputable def damp (t : ℝ) (o : Off D b) : ℂ :=
  ∑ a : Fin D × Bool, (step o a).elim 0 (amp b t)

lemma amp_sum_sq (t : ℝ) : ∑ o : Off D b, ‖amp b t o‖^2 = 1 := by
  have : ∀ o : Off D b, ‖amp b t o‖^2 = ∏ r, ‖phi b t (o r)‖^2 := by
    intro o; unfold amp; rw [norm_prod, Finset.prod_pow]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun (_ : Fin D) (j : Fin (2*b+1)) => ‖phi b t j‖^2)]
  simp [phi_sum_sq]

lemma phi_deriv_sum (t : ℝ) (j : Fin (2*b+1)) :
    (∑ k, -I * (padj b j k : ℂ) * phi b t k)
      = -I * ∑ s : Bool, if h : nbv j.val s < 2*b+1 ∧ (s = false → 0 < j.val) then
          phi b t ⟨nbv j.val s, h.1⟩ else 0 := by
  have : ∀ k : Fin (2*b+1), -I * (padj b j k : ℂ) * phi b t k
      = -I * ∑ s : Bool, if h : nbv j.val s < 2*b+1 ∧ (s = false → 0 < j.val) then
          (if k = ⟨nbv j.val s, h.1⟩ then phi b t k else 0) else 0 := by
    intro k
    rw [mul_assoc]
    congr 1
    rw [Fintype.sum_bool]
    unfold padj nbv
    have hj := j.isLt
    have hk := k.isLt
    by_cases h1 : j.val + 1 = k.val
    · have hP : j.val + 1 < 2*b+1 ∧ ((true : Bool) = false → 0 < j.val) := ⟨by omega, by simp⟩
      have hkk : k = ⟨j.val + 1, hP.1⟩ := Fin.ext h1.symm
      have h2 : ¬ k.val + 1 = j.val := by omega
      rw [if_pos (Or.inl h1)]
      simp only [if_true, Bool.false_eq_true, if_false, Nat.cast_one, one_mul]
      rw [dif_pos hP, if_pos hkk]
      split <;> rename_i hQ
      · rw [if_neg, add_zero]
        intro c
        have := congrArg Fin.val c
        dsimp only at this
        have := hQ.2 (by simp)
        omega
      · rw [add_zero]
    · by_cases h2 : k.val + 1 = j.val
      · have hQ : j.val - 1 < 2*b+1 ∧ (True → 0 < j.val) :=
          ⟨by omega, fun _ => by omega⟩
        have hkk : k = ⟨j.val - 1, hQ.1⟩ := Fin.ext (by dsimp only; omega)
        rw [if_pos (Or.inr h2)]
        simp only [if_true, Bool.false_eq_true, if_false, Nat.cast_one, one_mul]
        rw [dif_pos hQ, if_pos hkk]
        split <;> rename_i hP
        · rw [if_neg, zero_add]
          intro c
          have := congrArg Fin.val c
          dsimp only at this
          omega
        · rw [zero_add]
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩), Nat.cast_zero, zero_mul]
        simp only [if_true, Bool.false_eq_true, if_false]
        symm
        have z1 : (if h : j.val + 1 < 2*b+1 ∧ ((true : Bool) = false → 0 < j.val) then
            (if k = ⟨j.val + 1, h.1⟩ then phi b t k else 0) else 0) = 0 := by
          split
          · rw [if_neg]
            intro c
            have := congrArg Fin.val c
            dsimp only at this
            omega
          · rfl
        have z2 : (if h : j.val - 1 < 2*b+1 ∧ (True → 0 < j.val) then
            (if k = ⟨j.val - 1, h.1⟩ then phi b t k else 0) else 0) = 0 := by
          split <;> rename_i hQ
          · rw [if_neg]
            intro c
            have := congrArg Fin.val c
            dsimp only at this
            have := hQ.2 (by simp)
            omega
          · rfl
        rw [z1, z2, add_zero]
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  · simp

lemma amp_hasDerivAt (σ u : ℝ) (o : Off D b) :
    HasDerivAt (fun s => amp b (σ * s) o) (-(I * σ) * damp (σ * u) o) u := by
  have hphi : ∀ j : Fin (2*b+1), HasDerivAt (fun s => phi b (σ * s) j)
      (σ • (∑ k, -I * (padj b j k : ℂ) * phi b (σ*u) k)) u := by
    intro j
    have h0 : HasDerivAt (fun s : ℝ => σ * s) σ u := by
      simpa using (hasDerivAt_id u).const_mul σ
    exact (phi_hasDerivAt b (σ*u) j).scomp u h0
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun r s => phi b (σ * s) (o r))
    (fun r _ => hphi (o r))
  have e : (∑ r : Fin D, (∏ r' ∈ Finset.univ.erase r, phi b (σ * u) (o r'))
        • (σ • (∑ k, -I * (padj b (o r) k : ℂ) * phi b (σ*u) k)))
      = -(I * σ) * damp (σ * u) o := by
    unfold damp
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [phi_deriv_sum, smul_eq_mul, Complex.real_smul]
    have : (∑ s : Bool, (step o (r, s)).elim 0 (amp b (σ*u)))
        = (∏ r' ∈ Finset.univ.erase r, phi b (σ * u) (o r'))
          * ∑ s : Bool, if h : nbv (o r).val s < 2*b+1 ∧ (s = false → 0 < (o r).val) then
              phi b (σ*u) ⟨nbv (o r).val s, h.1⟩ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold step
      dsimp only
      split <;> rename_i hh
      · simp only [Option.elim_some]
        unfold amp
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r' hr' => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
      · rw [Option.elim_none, mul_zero]
    rw [this]; ring
  rw [e] at h
  exact h

lemma Amp_hasDerivAt (σ u : ℝ) (y : Fin K → Off D b) :
    HasDerivAt (fun s => Amp b (σ * s) y)
      (-(I * σ) * ∑ i, (∏ j ∈ Finset.univ.erase i, amp b (σ*u) (y j)) * damp (σ * u) (y i)) u := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s => amp b (σ * s) (y i))
    (fun i _ => amp_hasDerivAt σ u (y i))
  have e : (∑ i, (∏ j ∈ Finset.univ.erase i, amp b (σ*u) (y j))
        • (-(I * σ) * damp (σ * u) (y i)))
      = -(I * σ) * ∑ i, (∏ j ∈ Finset.univ.erase i, amp b (σ*u) (y j)) * damp (σ * u) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
  rw [e] at h
  exact h

/-! ### The reference state -/

lemma nv_sum_ket_sq {κ α : Type*} [Fintype α] [DecidableEq α] (s : Finset κ) (e : κ → α)
    (he : Set.InjOn e s) (c : κ → ℂ) :
    nv (∑ k ∈ s, c k • (Pi.single (e k) (1:ℂ) : α → ℂ)) ^ 2 = ∑ k ∈ s, ‖c k‖^2 := by
  rw [nv_sq]
  have val : ∀ k ∈ s, (∑ k' ∈ s, c k' • (Pi.single (e k') (1:ℂ) : α → ℂ)) (e k) = c k := by
    intro k hk
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro k' hk' hne
      have : e k ≠ e k' := fun h => hne (he hk' hk h.symm)
      simp [this]
    · exact fun h => absurd hk h
  symm
  refine Finset.sum_of_injOn e he (by simp) (fun a _ ha => ?_) (fun k hk => by rw [val k hk])
  have : (∑ k' ∈ s, c k' • (Pi.single (e k') (1:ℂ) : α → ℂ)) a = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : a ≠ e k := fun h => ha ⟨k, hk, h.symm⟩
    simp [this]
  rw [this, norm_zero, zero_pow two_ne_zero]

lemma nv_smul {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) : nv (c • f) = ‖c‖ * nv f := by
  unfold nv; rw [WithLp.toLp_smul, norm_smul]

lemma nv_sum_le {α κ : Type*} [Fintype α] (s : Finset κ) (f : κ → α → ℂ) :
    nv (∑ k ∈ s, f k) ≤ ∑ k ∈ s, nv (f k) := by
  unfold nv; rw [WithLp.toLp_sum]; exact norm_sum_le _ _

namespace Probes

variable (P : Probes D ℓ K b)

noncomputable def bas (y : Fin K → Off D b) : Cf D ℓ → ℂ := ket (cfg (P.W y))

noncomputable def psi (t : ℝ) : Cf D ℓ → ℂ := ∑ y, Amp b t y • P.bas y

noncomputable def inner' (t : ℝ) : Cf D ℓ → ℂ :=
  ∑ y, Amp b t y • ∑ i, ∑ a : Fin D × Bool, (step (y i) a).elim 0
    (fun o' => P.bas (Function.update y i o'))

noncomputable def leak1 (t : ℝ) (i : Fin K) : Cf D ℓ → ℂ :=
  ∑ y, ∑ a : Fin D × Bool, if step (y i) a = none then
    Amp b t y • ket (cfg (insert (nb (P.pos i (y i)) a) ((P.W y).erase (P.pos i (y i))))) else 0

noncomputable def diagc (Δ : ℝ) (D ℓ K : ℕ) : ℂ := (Δ:ℂ) * ((bonds D ℓ).card - 2 * (K * (2 * D)))

lemma W_update (y : Fin K → Off D b) (i : Fin K) (a) (o' : Off D b) (h : step (y i) a = some o') :
    insert (nb (P.pos i (y i)) a) ((P.W y).erase (P.pos i (y i))) = P.W (Function.update y i o') := by
  rw [P.nb_step i _ _ a h]
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, mem_W]
  constructor
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨i, by rw [Function.update_self]⟩
    · have hj : j ≠ i := fun c => hne (by rw [c])
      exact ⟨j, by rw [Function.update_of_ne hj]⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; left; rw [Function.update_self]
    · right
      rw [Function.update_of_ne hj]
      exact ⟨fun c => hj (P.pos_eq c).1, j, rfl⟩

lemma ham_psi (Δ t : ℝ) :
    hXXZ (fun _ : Fin D => ℓ) 1 Δ *ᵥ P.psi t
      = diagc Δ D ℓ K • P.psi t + P.inner' t + ∑ i, P.leak1 t i := by
  have h1 : ∀ y, hXXZ (fun _ : Fin D => ℓ) 1 Δ *ᵥ P.bas y
      = diagc Δ D ℓ K • P.bas y
        + (∑ i, ∑ a : Fin D × Bool, (step (y i) a).elim 0 (fun o' => P.bas (Function.update y i o')))
        + ∑ i, ∑ a : Fin D × Bool, if step (y i) a = none then
            ket (cfg (insert (nb (P.pos i (y i)) a) ((P.W y).erase (P.pos i (y i))))) else 0 := by
    intro y
    unfold bas
    rw [ham_cfg Δ (P.W y) (P.W_interior y) (P.W_sep y), card_W, diagc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [show P.W y = Finset.univ.image fun i => P.pos i (y i) from rfl]
    rw [Finset.sum_image fun a _ c _ h => P.pos_inj_i y h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ket (cfg (insert (nb (P.pos i (y i)) a) ((P.W y).erase (P.pos i (y i))))) = _
    cases hs : step (y i) a with
    | none => rw [if_pos rfl, Option.elim_none, zero_add]
    | some o' =>
      rw [Option.elim_some, if_neg (by simp), add_zero, P.W_update y i a o' hs]
  unfold psi inner' leak1
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, h1, smul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_ite, smul_zero]

lemma inner_eq (t : ℝ) :
    P.inner' t = ∑ y, (∑ i, (∏ j ∈ Finset.univ.erase i, amp b t (y j)) * damp t (y i)) • P.bas y := by
  have hAmp : ∀ (y : Fin K → Off D b) i o, Amp b t (Function.update y i o)
      = (∏ j ∈ Finset.univ.erase i, amp b t (y j)) * amp b t o := by
    intro y i o
    unfold Amp
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have key : ∀ (i : Fin K) (a : Fin D × Bool),
      (∑ y, Amp b t y • (step (y i) a).elim 0 (fun o' => P.bas (Function.update y i o')))
        = ∑ y, ((step (y i) (a.1, !a.2)).elim 0
            (fun o => Amp b t (Function.update y i o))) • P.bas y := by
    intro i a
    have l : ∀ y : Fin K → Off D b,
        Amp b t y • (step (y i) a).elim 0 (fun o' => P.bas (Function.update y i o'))
        = ∑ o', if step (y i) a = some o' then Amp b t y • P.bas (Function.update y i o') else 0 := by
      intro y
      cases step (y i) a with
      | none => simp
      | some x => simp
    have r : ∀ y : Fin K → Off D b,
        ((step (y i) (a.1, !a.2)).elim 0 (fun o => Amp b t (Function.update y i o))) • P.bas y
        = ∑ o, if step (y i) (a.1, !a.2) = some o then
            Amp b t (Function.update y i o) • P.bas y else 0 := by
      intro y
      cases step (y i) (a.1, !a.2) with
      | none => simp
      | some x => simp
    simp_rw [l, r]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : (Fin K → Off D b) × Off D b → (Fin K → Off D b) × Off D b :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have he : Function.Involutive e := by
      intro p
      simp only [e, Function.update_idem, Function.update_self, Function.update_eq_self]
    refine Fintype.sum_equiv he.toPerm _ _ (fun p => ?_)
    simp only [Function.Involutive.coe_toPerm, e, Function.update_self, Function.update_idem,
      Function.update_eq_self]
    exact if_congr (step_symm _ _ _) rfl rfl
  unfold inner'
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [key i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  unfold damp
  rw [Finset.mul_sum]
  let f : Fin D × Bool → Fin D × Bool := fun a => (a.1, !a.2)
  have hf : Function.Involutive f := fun a => by simp [f]
  refine Fintype.sum_equiv hf.toPerm _ _ (fun a => ?_)
  show (step (y i) (f a)).elim 0 _ = _ * (step (y i) (f a)).elim 0 _
  cases step (y i) (f a) with
  | none => simp
  | some o => simp [hAmp]

lemma psi_hasDerivAt (σ u : ℝ) :
    HasDerivAt (fun s => P.psi (σ * s)) (-(I * σ) • P.inner' (σ * u)) u := by
  unfold psi
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (y : Fin K → Off D b) (s : ℝ) => Amp b (σ * s) y • P.bas y)
    (fun y _ => (Amp_hasDerivAt σ u y).smul_const (P.bas y))
  have e : -(I * σ) • P.inner' (σ * u)
      = ∑ y : Fin K → Off D b, (-(I * σ) * ∑ i, (∏ j ∈ Finset.univ.erase i, amp b (σ*u) (y j))
          * damp (σ * u) (y i)) • P.bas y := by
    rw [P.inner_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [smul_smul]
  rw [e]
  exact h

lemma nv_psi_proj (t : ℝ) (p : (Fin K → Off D b) → Prop) [DecidablePred p] :
    nv (∑ y ∈ Finset.univ.filter p, Amp b t y • P.bas y) ^ 2
      = ∑ y ∈ Finset.univ.filter p, ‖Amp b t y‖^2 := by
  unfold bas ket
  exact nv_sum_ket_sq _ (fun y => cfg (P.W y)) (fun a _ c _ h => P.W_inj (cfg_inj h)) _

lemma Amp_total (t : ℝ) : ∑ y : Fin K → Off D b, ‖Amp b t y‖^2 = 1 := by
  have : ∀ y : Fin K → Off D b, ‖Amp b t y‖^2 = ∏ i, ‖amp b t (y i)‖^2 := by
    intro y; unfold Amp; rw [norm_prod, Finset.prod_pow]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun (_ : Fin K) (o : Off D b) => ‖amp b t o‖^2)]
  simp [amp_sum_sq]

/-- The leak out of the cubes is small. -/
lemma nv_leak1 (t : ℝ) (i : Fin K) : nv (P.leak1 t i) ≤ Real.sqrt (2 * D) * tail b t := by
  classical
  set S : Finset ((Fin K → Off D b) × (Fin D × Bool)) :=
    Finset.univ.filter fun p => step (p.1 i) p.2 = none with hS
  have h1 : P.leak1 t i = ∑ p ∈ S, Amp b t p.1 • (Pi.single
      (cfg (insert (nb (P.pos i (p.1 i)) p.2) ((P.W p.1).erase (P.pos i (p.1 i))))) (1:ℂ)
      : Cf D ℓ → ℂ) := by
    unfold leak1
    rw [hS, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have h2 : nv (P.leak1 t i) ^ 2 = ∑ p ∈ S, ‖Amp b t p.1‖^2 := by
    rw [h1]
    refine nv_sum_ket_sq S _ ?_ _
    intro p hp p' hp' e
    have hp1 := (Finset.mem_filter.mp hp).2
    have hp2 := (Finset.mem_filter.mp hp').2
    obtain ⟨a, c⟩ := P.exit_inj i p.1 p'.1 p.2 p'.2 hp1 hp2 (cfg_inj e)
    exact Prod.ext a c
  have hexit : ∀ a : Fin D × Bool,
      (∑ y : Fin K → Off D b, if step (y i) a = none then ‖Amp b t y‖^2 else 0)
        ≤ tail b t ^ 2 := by
    intro a
    have e1 : (∑ y : Fin K → Off D b, if step (y i) a = none then ‖Amp b t y‖^2 else 0)
        = ∑ o : Off D b, if step o a = none then ‖amp b t o‖^2 else 0 := by
      set f : Fin K → Off D b → ℝ := fun j o =>
        if j = i then (if step o a = none then ‖amp b t o‖^2 else 0) else ‖amp b t o‖^2 with hf
      have : ∀ y : Fin K → Off D b, (if step (y i) a = none then ‖Amp b t y‖^2 else 0)
          = ∏ j, f j (y j) := by
        intro y
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have e2 : ∏ j ∈ Finset.univ.erase i, f j (y j)
            = ∏ j ∈ Finset.univ.erase i, ‖amp b t (y j)‖^2 :=
          Finset.prod_congr rfl fun j hj => by simp only [hf, if_neg (Finset.ne_of_mem_erase hj)]
        rw [e2]
        simp only [hf, if_true]
        split
        · unfold Amp
          rw [norm_prod, ← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        · rw [zero_mul]
      simp_rw [this]
      rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have e3 : ∏ j ∈ Finset.univ.erase i, ∑ o, f j o = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp only [hf, if_neg (Finset.ne_of_mem_erase hj), amp_sum_sq]
      rw [e3, mul_one]
      simp only [hf, if_true]
    rw [e1]
    set je : Fin (2*b+1) := if a.2 then ⟨2*b, by omega⟩ else ⟨0, by omega⟩ with hje
    have hje' : ∀ o : Off D b, step o a = none ↔ o a.1 = je := by
      intro o
      rw [step_none_iff, Fin.ext_iff, hje]
      cases a.2 <;> simp
    set g : Fin D → Fin (2*b+1) → ℝ := fun r j =>
      if r = a.1 then (if j = je then ‖phi b t j‖^2 else 0) else ‖phi b t j‖^2 with hg
    have : ∀ o : Off D b, (if step o a = none then ‖amp b t o‖^2 else 0) = ∏ r, g r (o r) := by
      intro o
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1)]
      have e2 : ∏ r ∈ Finset.univ.erase a.1, g r (o r)
          = ∏ r ∈ Finset.univ.erase a.1, ‖phi b t (o r)‖^2 :=
        Finset.prod_congr rfl fun r hr => by simp only [hg, if_neg (Finset.ne_of_mem_erase hr)]
      rw [e2]
      simp only [hg, if_true, hje' o]
      split
      · unfold amp
        rw [norm_prod, ← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1)]
      · rw [zero_mul]
    simp_rw [this]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1)]
    have e3 : ∏ r ∈ Finset.univ.erase a.1, ∑ j, g r j = 1 :=
      Finset.prod_eq_one fun r hr => by
        simp only [hg, if_neg (Finset.ne_of_mem_erase hr), phi_sum_sq]
    rw [e3, mul_one]
    simp only [hg, if_true]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply phi_end
    rw [hje]
    cases a.2 <;> simp
  have h3 : nv (P.leak1 t i) ^ 2 ≤ (Real.sqrt (2 * D) * tail b t)^2 := by
    rw [h2, hS, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun a _ => hexit a) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (tail_nonneg _ _)) h3

end Probes

end OptLocalHamSim.Dev.T17
end

section
/-! Assembly of the depth lower bound. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.T17

open OptLocalHamSim OptLocalHamSim.Supplement Complex ConstDepthUnitary

variable {D ℓ K b : ℕ}

/-! ### The main inequality -/

lemma prop_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : star A = -A) (v : E) (μ : ℂ) (hv : A v = μ • v) (t : ℝ) (ht : 0 ≤ t) :
    prop A t v = Complex.exp (μ * t) • v := by
  have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (μ * s) • v)
      ((Complex.exp (μ * u) * μ) • v) u := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ => μ * (s:ℂ)) μ u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul μ
    exact h1.cexp.smul_const v
  have h := duhamel A hA _ _ t 0 ht hd (fun u _ => by
    rw [map_smul, hv, smul_smul, sub_self, norm_zero])
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_smul, zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

lemma amp_zero (o : Off D b) : amp b 0 o = if o = (fun _ => center b) then 1 else 0 := by
  unfold amp
  split <;> rename_i h
  · subst h
    exact Finset.prod_eq_one fun r _ => by rw [phi_zero, if_pos rfl]
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [phi_zero, if_neg hr])

lemma psi_zero (P : Probes D ℓ K b) : P.psi 0 = P.bas (fun _ _ => center b) := by
  unfold Probes.psi
  rw [Finset.sum_eq_single (fun _ _ => center b)]
  · have : Amp b 0 (fun (_ : Fin K) (_ : Fin D) => center b) = 1 := by
      unfold Amp
      exact Finset.prod_eq_one fun i _ => by rw [amp_zero, if_pos rfl]
    rw [this, one_smul]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have : Amp b 0 y = 0 := by
      unfold Amp
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [amp_zero, if_neg hi])
    rw [this, zero_smul]
  · simp

lemma main_ineq (P : Probes D ℓ K b) (Jh Δ T : ℝ) (hJ : 0 < Jh)
    (A' : ℕ) (C : Circuit (Wire (fun _ : Fin D => ℓ) 1 A')) (hC : IsNN C) (ε : ℝ)
    (happ : ‖(C.matrix * iota0 (L := fun _ : Fin D => ℓ) (q := 1) (K := A') -
        iota0 (L := fun _ : Fin D => ℓ) (q := 1) (K := A') *
          evol (hXXZ (fun _ : Fin D => ℓ) Jh Δ) T :
        Matrix (Wire (fun _ : Fin D => ℓ) 1 A' → Bool) (Dat (fun _ : Fin D => ℓ) 1 → Bool) ℂ)‖ ≤ ε)
    (R : Finset (Off D b))
    (hR : ∀ i j, ∀ o ∈ R, C.depth < l1dist (P.pos j (fun _ => center b)) (P.pos i o)) :
    ∃ t : ℝ, |t| = Jh * |T| ∧
      Real.sqrt (1 - (1 - ∑ o ∈ R, ‖amp b t o‖^2)^K)
        ≤ 2 * ε + K * (Real.sqrt (2 * D) * tail b t) * (Jh * |T|) := by
  classical
  set θ : ℝ := Jh * |T| with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg hJ.le (abs_nonneg _)
  obtain ⟨σ, hσ1, hσT⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * θ = Jh * T := by
    rcases le_or_gt 0 T with h | h
    · exact ⟨1, by simp, by rw [hθ, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [hθ, abs_of_neg h]; ring⟩
  have habs : |σ * θ| = θ := by rw [abs_mul, hσ1, one_mul, abs_of_nonneg hθ0]
  refine ⟨σ * θ, habs, ?_⟩
  set H := hXXZ (fun _ : Fin D => ℓ) 1 Δ with hH
  set Φ := Matrix.toEuclideanCLM (n := Cf D ℓ) (𝕜 := ℂ) with hΦ
  set A := Φ ((-(I * (σ:ℂ))) • H) with hAdef
  have hAstar : star A = -A := by
    rw [hAdef, ← map_star, ← map_neg, star_smul, hH, ham_star, ← neg_smul]
    congr 2
    simp
  have hAapp : ∀ v : Cf D ℓ → ℂ, A (WithLp.toLp 2 v)
      = WithLp.toLp 2 ((-(I * (σ:ℂ))) • (H *ᵥ v)) := by
    intro v
    rw [hAdef, hΦ, Matrix.toEuclideanCLM_toLp, Matrix.smul_mulVec]
  set V := evol (hXXZ (fun _ : Fin D => ℓ) Jh Δ) T with hV
  have hVprop : ∀ v : Cf D ℓ → ℂ, prop A θ (WithLp.toLp 2 v) = WithLp.toLp 2 (V *ᵥ v) := by
    intro v
    have hcont : Continuous Φ := by
      have : Continuous (Φ.toAlgEquiv.toLinearEquiv.toLinearMap) :=
        LinearMap.continuous_of_finiteDimensional _
      exact this
    have e : Φ V = prop A θ := by
      unfold prop
      rw [hV]
      unfold evol
      let _ : NormedAlgebra ℚ (Matrix (Cf D ℓ) (Cf D ℓ) ℂ) :=
        NormedAlgebra.restrictScalars ℚ ℂ _
      rw [NormedSpace.map_exp Φ hcont, hAdef, ← map_smul, ham_scale, ← hH, smul_smul, smul_smul]
      congr 3
      have : ((σ:ℂ)) * (θ:ℂ) = (Jh:ℂ) * (T:ℂ) := by exact_mod_cast hσT
      linear_combination (I) * this
    rw [← e, hΦ, Matrix.toEuclideanCLM_toLp]
  -- the reference evolution
  set cr : ℝ := Δ * ((bonds D ℓ).card - 2 * (K * (2 * D))) with hcr
  have hdiag : Probes.diagc Δ D ℓ K = (cr:ℂ) := by
    unfold Probes.diagc; rw [hcr]; push_cast; ring
  set ph : ℝ → ℂ := fun s => Complex.exp (-(I * σ * cr) * s) with hph
  have hphn : ∀ s, ‖ph s‖ = 1 := by
    intro s
    have : -(I * σ * cr) * (s:ℂ) = ((-(σ * cr * s) : ℝ) : ℂ) * I := by push_cast; ring
    simp only [hph, this, Complex.norm_exp_ofReal_mul_I]
  set χ : ℝ → EuclideanSpace ℂ (Cf D ℓ) := fun s => ph s • WithLp.toLp 2 (P.psi (σ * s)) with hχ
  set χ' : ℝ → EuclideanSpace ℂ (Cf D ℓ) := fun s =>
    ph s • WithLp.toLp 2 (-(I * σ) • P.inner' (σ * s))
      + (ph s * -(I * σ * cr)) • WithLp.toLp 2 (P.psi (σ * s)) with hχ'
  have hder : ∀ u, HasDerivAt χ (χ' u) u := by
    intro u
    have h1 : HasDerivAt ph (ph u * -(I * σ * cr)) u := by
      have h0 : HasDerivAt (fun s : ℝ => -(I * σ * cr) * (s:ℂ)) (-(I * σ * cr)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(I * σ * cr))
      exact h0.cexp
    have h2 : HasDerivAt (fun s => WithLp.toLp 2 (P.psi (σ * s)))
        (WithLp.toLp 2 (-(I * σ) • P.inner' (σ * u))) u := by
      have h := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cf D ℓ => ℂ)).symm.toContinuousLinearMap
      have := ((h.restrictScalars ℝ).hasFDerivAt (x := P.psi (σ * u))).comp_hasDerivAt u
        (P.psi_hasDerivAt σ u)
      exact (((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cf D ℓ => ℂ)).symm.toContinuousLinearMap.restrictScalars
        ℝ).hasFDerivAt (x := P.psi (σ * u))).comp_hasDerivAt u (P.psi_hasDerivAt σ u)
    exact h1.smul h2
  set Cb : ℝ := K * (Real.sqrt (2 * D) * tail b (σ * θ)) with hCb
  have hres : ∀ u ∈ Set.Icc 0 θ, ‖χ' u - A (χ u)‖ ≤ Cb := by
    intro u hu
    have e : χ' u - A (χ u) = (ph u * (I * σ)) • WithLp.toLp 2 (∑ i, P.leak1 (σ * u) i) := by
      have eA : A (χ u) = ph u • WithLp.toLp 2 ((-(I * (σ:ℂ))) • (H *ᵥ P.psi (σ * u))) := by
        simp only [hχ]
        rw [map_smul, hAapp]
      rw [eA]
      simp only [hχ']
      rw [hH, P.ham_psi Δ, hdiag]
      simp only [WithLp.toLp_smul, WithLp.toLp_add]
      module
    rw [e, norm_smul, norm_mul, hphn, one_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hσ1, one_mul]
    refine le_trans (nv_sum_le _ _) ?_
    have : ∀ i : Fin K, nv (P.leak1 (σ * u) i) ≤ Real.sqrt (2 * D) * tail b (σ * θ) := by
      intro i
      refine le_trans (P.nv_leak1 _ i) (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      apply tail_mono
      rw [habs, abs_mul, hσ1, one_mul, abs_of_nonneg hu.1]
      exact hu.2
    refine le_trans (Finset.sum_le_sum fun i _ => this i) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hduh := duhamel A hAstar χ χ' θ Cb hθ0 hder hres
  set co : Off D b := fun _ => center b with hco
  set y0 : Fin K → Off D b := fun _ => co with hy0
  have hχ0 : χ 0 = WithLp.toLp 2 (P.bas y0) := by
    simp only [hχ, hph, mul_zero, ofReal_zero, Complex.exp_zero, one_smul]
    rw [psi_zero]
  rw [hχ0, hVprop] at hduh
  -- causal cone
  set B : Finset (St D ℓ) := (Finset.univ ×ˢ R).image (fun p : Fin K × Off D b => P.pos p.1 p.2)
    with hB
  set S : Finset (Dat (fun _ : Fin D => ℓ) 1) := Finset.univ.image (fun j => (P.pos j co, 0)) with hS
  have hSB : ∀ s ∈ S, ∀ x ∈ B, C.depth < l1dist s.1 x := by
    intro s hs x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨i, o⟩, ho, rfl⟩ := Finset.mem_image.mp hx
    exact hR i j o (Finset.mem_product.mp ho).2
  have hbas : P.bas y0 = Pi.single (fun d => decide (d ∈ S)) 1 := by
    unfold Probes.bas ket
    have : cfg (P.W y0) = fun d => decide (d ∈ S) := by
      funext d
      unfold cfg
      refine decide_eq_decide.mpr ?_
      rw [P.mem_W, hS, Finset.mem_image]
      refine exists_congr fun j => ?_
      constructor
      · intro h
        exact ⟨Finset.mem_univ _, Prod.ext h (Subsingleton.elim _ _)⟩
      · rintro ⟨_, h⟩
        exact congrArg Prod.fst h
    rw [this]
  have hvac : pdiag (evD B) *ᵥ (V *ᵥ Pi.single (fun _ => false) 1) = 0 := by
    have h0 : (Pi.single (fun _ => false) 1 : Cf D ℓ → ℂ) = ket (cfg ∅) := by
      unfold ket
      have : (cfg (∅ : Finset (St D ℓ))) = fun _ => false := by funext d; simp [cfg]
      rw [this]
    obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, H *ᵥ ket (cfg (∅ : Finset (St D ℓ))) = μ • ket (cfg ∅) := by
      have := ham_cfg (D := D) (ℓ := ℓ) Δ ∅ (by simp) (by simp)
      rw [Finset.sum_empty, add_zero] at this
      exact ⟨_, this⟩
    have hev : A (WithLp.toLp 2 (ket (cfg (∅ : Finset (St D ℓ)))))
        = (-(I * (σ:ℂ)) * μ) • WithLp.toLp 2 (ket (cfg ∅)) := by
      rw [hAapp, hμ, smul_smul, WithLp.toLp_smul]
    have h1 := prop_eigen A hAstar _ _ hev θ hθ0
    rw [hVprop, ← WithLp.toLp_smul] at h1
    have h2 := WithLp.toLp_injective 2 h1
    rw [h0, h2, Matrix.mulVec_smul]
    have : pdiag (evD B) *ᵥ ket (cfg (∅ : Finset (St D ℓ))) = 0 := by
      funext w
      unfold pdiag ket
      rw [Matrix.mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
      by_cases hw : w = cfg ∅
      · rw [if_neg, zero_mul]
        rw [hw]
        rintro ⟨x, _, hx⟩
        simp [cfg] at hx
      · rw [if_neg hw, mul_zero]
    rw [this, smul_zero]
  have hc := causal C hC V ε happ B S hSB hvac
  rw [← hbas] at hc
  -- receiver event on the reference state
  set Q : (Fin K → Off D b) → Prop := fun y => ∃ i, y i ∈ R with hQ
  have hevB : ∀ y : Fin K → Off D b, evD B (cfg (P.W y)) ↔ Q y := by
    intro y
    unfold evD cfg
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, hxW⟩
      obtain ⟨⟨i, o⟩, ho, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := P.mem_W.mp hxW
      obtain ⟨rfl, h⟩ := P.pos_eq hj
      exact ⟨j, h ▸ (Finset.mem_product.mp ho).2⟩
    · rintro ⟨i, hi⟩
      refine ⟨P.pos i (y i), Finset.mem_image.mpr ⟨(i, y i), ?_, rfl⟩, P.mem_W.mpr ⟨i, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩
  have hPpsi : pdiag (evD B) *ᵥ P.psi (σ * θ)
      = ∑ y ∈ Finset.univ.filter Q, Amp b (σ * θ) y • P.bas y := by
    unfold Probes.psi
    rw [Matrix.mulVec_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mulVec_smul]
    have : pdiag (evD B) *ᵥ P.bas y = if Q y then P.bas y else 0 := by
      funext w
      unfold pdiag Probes.bas ket
      rw [Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hw : w = cfg (P.W y)
      · subst hw
        simp only [hevB]
        split <;> simp
      · rw [if_neg hw, mul_zero]
        split <;> simp [hw]
    rw [this]
    split <;> simp
  have hnorm : nv (pdiag (evD B) *ᵥ P.psi (σ * θ))
      = Real.sqrt (1 - (1 - ∑ o ∈ R, ‖amp b (σ * θ) o‖^2)^K) := by
    have h2 : nv (pdiag (evD B) *ᵥ P.psi (σ * θ)) ^ 2
        = 1 - (1 - ∑ o ∈ R, ‖amp b (σ * θ) o‖^2)^K := by
      rw [hPpsi, P.nv_psi_proj]
      have h3 : ∑ y ∈ Finset.univ.filter (fun y => ¬ Q y), ‖Amp b (σ * θ) y‖^2
          = (1 - ∑ o ∈ R, ‖amp b (σ * θ) o‖^2)^K := by
        set f : Off D b → ℝ := fun o => if o ∈ R then 0 else ‖amp b (σ * θ) o‖^2 with hf
        have e1 : ∀ y : Fin K → Off D b, (if ¬ Q y then ‖Amp b (σ * θ) y‖^2 else 0)
            = ∏ i, f (y i) := by
          intro y
          split <;> rename_i h
          · unfold Amp
            rw [norm_prod, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [hf]
            rw [if_neg (fun c => h ⟨i, c⟩)]
          · obtain ⟨i, hi⟩ := not_not.mp h
            exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hf, if_pos hi])).symm
        have e2 : ∑ o, f o = 1 - ∑ o ∈ R, ‖amp b (σ * θ) o‖^2 := by
          have h1 := amp_sum_sq (D := D) (b := b) (σ * θ)
          have h4 : ∑ o, f o + ∑ o ∈ R, ‖amp b (σ * θ) o‖^2
              = ∑ o : Off D b, ‖amp b (σ * θ) o‖^2 := by
            have : ∑ o ∈ R, ‖amp b (σ * θ) o‖^2
                = ∑ o : Off D b, if o ∈ R then ‖amp b (σ * θ) o‖^2 else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            rw [this, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun o _ => by simp only [hf]; split <;> simp
          linarith
        rw [Finset.sum_filter]
        simp_rw [e1]
        rw [← Fintype.prod_sum (fun (_ : Fin K) (o : Off D b) => f o), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, e2]
      have h5 := Finset.sum_filter_add_sum_filter_not Finset.univ Q
        (fun y => ‖Amp b (σ * θ) y‖^2)
      rw [Probes.Amp_total, h3] at h5
      linarith
    rw [← h2, Real.sqrt_sq (nv_nonneg _)]
  rw [← hnorm]
  have hphase : nv (pdiag (evD B) *ᵥ P.psi (σ * θ))
      = nv (pdiag (evD B) *ᵥ (χ θ).ofLp) := by
    have : (χ θ).ofLp = ph θ • P.psi (σ * θ) := rfl
    rw [this, Matrix.mulVec_smul, nv_smul, hphn, one_mul]
  rw [hphase]
  have hsplit : pdiag (evD B) *ᵥ (χ θ).ofLp
      = pdiag (evD B) *ᵥ ((χ θ).ofLp - V *ᵥ P.bas y0) + pdiag (evD B) *ᵥ (V *ᵥ P.bas y0) := by
    rw [← Matrix.mulVec_add, sub_add_cancel]
  rw [hsplit]
  refine le_trans (nv_add_le _ _) ?_
  have h1 : nv (pdiag (evD B) *ᵥ ((χ θ).ofLp - V *ᵥ P.bas y0)) ≤ Cb * θ := by
    refine le_trans (nv_pdiag_le _ _) ?_
    rw [nv_sub_rev]
    unfold nv
    rw [WithLp.toLp_sub, WithLp.toLp_ofLp]
    exact hduh
  linarith

/-! ### Spreading of a single walk -/

noncomputable def Fz (b : ℕ) (t : ℝ) (x : ℤ) : ℂ :=
  if h : (x + b).toNat < 2*b+1 ∧ 0 ≤ x + b then phi b t ⟨(x+b).toNat, h.1⟩ else 0

lemma Fz_fin (t : ℝ) (j : Fin (2*b+1)) : Fz b t ((j.val:ℤ) - b) = phi b t j := by
  have e : ((j.val:ℤ) - b + b).toNat = j.val := by omega
  unfold Fz
  rw [dif_pos ⟨by rw [e]; exact j.isLt, by omega⟩]
  congr 1
  exact Fin.ext e

lemma Fz_out (t : ℝ) (x : ℤ) (h : (b:ℤ) < x ∨ x < -(b:ℤ)) : Fz b t x = 0 := by
  unfold Fz
  rw [dif_neg]
  omega

lemma sum_Icc_fin (b : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ Finset.Icc (-(b:ℤ)) b, f x = ∑ j : Fin (2*b+1), f ((j.val:ℤ) - b) := by
  symm
  refine Finset.sum_bij (fun j _ => (j.val:ℤ) - b) (fun j _ => ?_) (fun j _ k _ h => ?_)
    (fun x hx => ?_) (fun _ _ => rfl)
  · have := j.isLt; rw [Finset.mem_Icc]; omega
  · apply Fin.ext; omega
  · rw [Finset.mem_Icc] at hx
    exact ⟨⟨(x + b).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

lemma Fz_total (t : ℝ) : ∑ x ∈ Finset.Icc (-(b:ℤ)) b, ‖Fz b t x‖^2 = 1 := by
  rw [sum_Icc_fin b (fun x => ‖Fz b t x‖^2)]
  simp_rw [Fz_fin]
  exact phi_sum_sq b t

lemma sum_padj_Fz (t : ℝ) (j : Fin (2*b+1)) :
    ∑ k, (padj b j k : ℂ) * phi b t k
      = Fz b t ((j.val:ℤ) - b - 1) + Fz b t ((j.val:ℤ) - b + 1) := by
  have hj := j.isLt
  have split : ∀ k : Fin (2*b+1), (padj b j k : ℂ) * phi b t k
      = (if k.val + 1 = j.val then Fz b t ((j.val:ℤ) - b - 1) else 0)
        + (if k.val = j.val + 1 then Fz b t ((j.val:ℤ) - b + 1) else 0) := by
    intro k
    rw [← Fz_fin t k]
    unfold padj
    by_cases a : k.val + 1 = j.val
    · have a2 : ¬ k.val = j.val + 1 := by omega
      have e : (k.val:ℤ) - b = (j.val:ℤ) - b - 1 := by omega
      simp [a, a2, e]
    · by_cases c : k.val = j.val + 1
      · have c' : j.val + 1 = k.val := c.symm
        have e : (k.val:ℤ) - b = (j.val:ℤ) - b + 1 := by omega
        rw [if_pos (Or.inl c'), if_neg a, if_pos c, e, Nat.cast_one, one_mul, zero_add]
      · have c' : ¬ j.val + 1 = k.val := fun h => c h.symm
        simp [a, c, c']
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : j.val = 0
    · rw [Fz_out t ((j.val:ℤ) - b - 1) (by omega)]; simp
    · rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (2*b+1))]
      · rw [if_pos]; show j.val - 1 + 1 = j.val; omega
      · intro k _ hk
        rw [if_neg]; intro hc; apply hk; apply Fin.ext; show k.val = j.val - 1; omega
      · simp
  · by_cases h : j.val = 2*b
    · rw [Fz_out t ((j.val:ℤ) - b + 1) (by omega)]; simp
    · rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (2*b+1))]
      · rw [if_pos rfl]
      · intro k _ hk
        rw [if_neg]; intro hc; apply hk; exact Fin.ext hc
      · simp

/-- Energy conservation. -/
lemma Fz_energy (t : ℝ) (hb : 1 ≤ b) :
    ∑ x ∈ Finset.Icc (-(b:ℤ)) b, ‖Fz b t (x-1) + Fz b t (x+1)‖^2 = 2 := by
  have hconst : ‖pop b (pstate b t)‖ = ‖pop b (pstate b 0)‖ := by
    have h0 : pstate b 0 = EuclideanSpace.single (center b) 1 := by
      unfold pstate; rw [prop_zero]; rfl
    have : pop b (pstate b t) = prop (pop b) t (pop b (EuclideanSpace.single (center b) 1)) := by
      have := DFunLike.congr_fun (prop_comm (pop b) t) (EuclideanSpace.single (center b) 1)
      exact this.symm
    rw [this, prop_norm _ (pop_star b), h0]
  have key : ∀ s : ℝ, ‖pop b (pstate b s)‖^2
      = ∑ x ∈ Finset.Icc (-(b:ℤ)) b, ‖Fz b s (x-1) + Fz b s (x+1)‖^2 := by
    intro s
    rw [EuclideanSpace.norm_sq_eq, sum_Icc_fin b (fun x => ‖Fz b s (x-1) + Fz b s (x+1)‖^2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : pop b (pstate b s) j = -I * ∑ k, (padj b j k : ℂ) * phi b s k := by
      rw [pop_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]; rfl
    rw [this, sum_padj_Fz, norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [← key t, hconst, key 0]
  have h0 : ∀ x : ℤ, Fz b 0 x = if x = 0 then 1 else 0 := by
    intro x
    by_cases hx : -(b:ℤ) ≤ x ∧ x ≤ b
    · have e : x = (((x+b).toNat : ℕ) : ℤ) - b := by omega
      have hlt : (x+b).toNat < 2*b+1 := by omega
      have : Fz b 0 x = phi b 0 ⟨(x+b).toNat, hlt⟩ := by
        rw [← Fz_fin]; congr 1
      rw [this, phi_zero]
      refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff]; show (x+b).toNat = b ↔ x = 0; omega
    · rw [Fz_out 0 x (by omega), if_neg (by omega)]
  have : ∀ x : ℤ, ‖Fz b 0 (x-1) + Fz b 0 (x+1)‖^2
      = (if x = 1 then 1 else 0) + (if x = -1 then (1:ℝ) else 0) := by
    intro x
    rw [h0, h0]
    have a : (x - 1 = 0) ↔ x = 1 := by omega
    have c : (x + 1 = 0) ↔ x = -1 := by omega
    simp only [a, c]
    by_cases h1 : x = 1
    · subst h1; norm_num
    · by_cases h2 : x = -1
      · subst h2; norm_num
      · simp [h1, h2]
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (by rw [Finset.mem_Icc]; omega), if_pos (by rw [Finset.mem_Icc]; omega)]
  norm_num

lemma Fz_decay (t : ℝ) (x : ℤ) (hx : 12 * |t| ≤ x.natAbs) (h1 : 1 ≤ x.natAbs) (hb : x.natAbs ≤ b)
    (h19 : 19 * |t| ≤ x.natAbs) :
    ‖Fz b t x‖ ≤ 2 * (1/3)^x.natAbs := by
  have hj : (x+b).toNat < 2*b+1 := by omega
  have e : Fz b t x = phi b t ⟨(x+b).toNat, hj⟩ := by
    unfold Fz
    rw [dif_pos ⟨hj, by omega⟩]
  have h := norm_le_tail x.natAbs (pterm b t ⟨(x+b).toNat, hj⟩) _
    (phi_hasSum b t ⟨(x+b).toNat, hj⟩) t 1 zero_le_one (fun k hk => by
      unfold pterm
      rw [pw_eq_za b k (by omega), za_far k _ (by dsimp only; omega)]
      simp) (fun k => by rw [one_mul]; exact norm_pterm_le b t _ k)
  rw [one_mul] at h
  rw [e]
  refine le_trans h (le_trans (tail_bound _ t hx h1) ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by exact_mod_cast h1)]
  have := abs_nonneg t
  linarith

lemma sum_abs_le (b : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ x ∈ Finset.Icc (-(b:ℤ)) b, g x.natAbs ≤ 2 * ∑ n ∈ Finset.range (b+1), g n := by
  have hsub : Finset.Icc (-(b:ℤ)) b ⊆
      (Finset.range (b+1)).image (fun n : ℕ => (n:ℤ))
        ∪ (Finset.range (b+1)).image (fun n : ℕ => -(n:ℤ)) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_or_gt 0 x with h | h
    · exact Or.inl ⟨x.natAbs, Finset.mem_range.mpr (by omega), by omega⟩
    · exact Or.inr ⟨x.natAbs, Finset.mem_range.mpr (by omega), by omega⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hg _)) ?_
  have hu : ∀ s u : Finset ℤ, ∑ x ∈ s ∪ u, g x.natAbs
      ≤ ∑ x ∈ s, g x.natAbs + ∑ x ∈ u, g x.natAbs := by
    intro s u
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hg _)
  refine le_trans (hu _ _) ?_
  rw [Finset.sum_image (fun a _ c _ h => by simpa using h),
    Finset.sum_image (fun a _ c _ h => by simpa using h)]
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  linarith

/-- The mass far from the origin is negligible. -/
lemma Fz_far_mass (t : ℝ) (m : ℕ) (hm : 19 ≤ m) (hmt : 19 * |t| ≤ m) :
    ∑ x ∈ (Finset.Icc (-(b:ℤ)) b).filter (fun x => m ≤ x.natAbs), ‖Fz b t x‖^2 ≤ 1/100 := by
  set g : ℕ → ℝ := fun n => if m ≤ n then 4 * (1/9)^n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; split <;> positivity
  have h1 : ∑ x ∈ (Finset.Icc (-(b:ℤ)) b).filter (fun x => m ≤ x.natAbs), ‖Fz b t x‖^2
      ≤ ∑ x ∈ Finset.Icc (-(b:ℤ)) b, g x.natAbs := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [hg]
    split <;> rename_i h
    · rw [Finset.mem_Icc] at hx
      have hh : (19:ℝ) * |t| ≤ x.natAbs := le_trans hmt (by exact_mod_cast h)
      have := Fz_decay (b := b) t x (by linarith [abs_nonneg t]) (by omega) (by omega) hh
      have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      refine le_trans h2 (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, mul_comm x.natAbs, pow_mul]
      norm_num
    · exact le_rfl
  refine le_trans h1 (le_trans (sum_abs_le b g hg0) ?_)
  have h2 : ∑ n ∈ Finset.range (b+1), g n ≤ 4 * (1/9)^m * (9/8) := by
    have hs : Summable g := by
      refine Summable.of_nonneg_of_le hg0 (fun n => ?_)
        ((summable_geometric_of_lt_one (r := (1/9:ℝ)) (by norm_num) (by norm_num)).mul_left 4)
      simp only [hg]; split
      · exact le_rfl
      · positivity
    refine le_trans (hs.sum_le_tsum _ (fun n _ => hg0 n)) (le_of_eq_of_le
      (hs.sum_add_tsum_nat_add m).symm ?_)
    have z : ∑ n ∈ Finset.range m, g n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        simp only [hg]; rw [if_neg (by have := Finset.mem_range.mp hn; omega)]
    have e : (fun n => g (n+m)) = fun n => 4 * (1/9:ℝ)^m * (1/9)^n := by
      funext n
      simp only [hg]
      rw [if_pos (by omega), pow_add]; ring
    rw [z, zero_add, e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h3 : (1/9:ℝ)^m ≤ (1/9)^19 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h4 : (1/9:ℝ)^19 ≤ 1/10000 := by norm_num
  linarith

lemma pow_small (b : ℕ) (hb : 200 ≤ b) : (b:ℝ) * (3/100)^b ≤ 1/10^9 := by
  have h1 : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc (b:ℝ) * (3/100)^b ≤ 2^b * (3/100)^b := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (6/100)^b := by rw [← mul_pow]; norm_num
    _ ≤ (6/100)^200 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    _ ≤ 1/10^9 := by norm_num

lemma tail_small (t : ℝ) (hb : 200 * |t| ≤ b) (hb1 : 1 ≤ b) : tail b t ≤ 2 * (3/100)^b := by
  have h0 := abs_nonneg t
  refine le_trans (tail_bound b t (by linarith) hb1) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by exact_mod_cast hb1)]
  linarith

/-- A single walk travels a distance at least `|t|` with probability bounded below. -/
lemma spread (t : ℝ) (ht : 1 ≤ |t|) (hb : 200 * |t| ≤ b) :
    1/900 ≤ ∑ x ∈ (Finset.Icc (-(b:ℤ)) b).filter (fun x => |t| ≤ (x.natAbs:ℝ)), ‖Fz b t x‖^2 := by
  set θ := |t| with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hb200 : 200 ≤ b := by
    have : (200:ℝ) ≤ b := by linarith
    exact_mod_cast this
  set M : ℕ := ⌈20 * θ⌉₊ with hM
  have hM1 : 20 * θ ≤ M := Nat.le_ceil _
  have hM2 : (M:ℝ) ≤ 21 * θ := by
    have := Nat.ceil_lt_add_one (a := 20 * θ) (by positivity)
    rw [← hM] at this; linarith
  have hM20 : 20 ≤ M := by
    have : (20:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMb : M + 2 ≤ b := by
    have : (M:ℝ) + 2 ≤ b := by linarith
    exact_mod_cast this
  set I := Finset.Icc (-(M:ℤ)) M with hI
  have hIsub : I ⊆ Finset.Icc (-(b:ℤ)) b := by
    rw [hI]; apply Finset.Icc_subset_Icc <;> omega
  set δ : ℝ := 2 * tail b t with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (by norm_num) (tail_nonneg _ _)
  have hFg : ∀ x : ℤ, -(b:ℤ) ≤ x → x ≤ b → ‖Fz b t x - zg t x‖ ≤ δ := by
    intro x h1 h2
    have hj : (x+b).toNat < 2*b+1 := by omega
    have e1 : Fz b t x = phi b t ⟨(x+b).toNat, hj⟩ := by
      unfold Fz; rw [dif_pos ⟨hj, by omega⟩]
    have e2 : x = (((x+b).toNat : ℕ) : ℤ) - b := by omega
    have := phi_sub_zg b t ⟨(x+b).toNat, hj⟩
    dsimp only at this
    rw [← e2] at this
    rwa [e1]
  have hF1 : ∀ x ∈ Finset.Icc (-(b:ℤ)) b, ‖Fz b t x‖ ≤ 1 := by
    intro x hx
    have h := Finset.single_le_sum (f := fun x => ‖Fz b t x‖^2) (fun _ _ => sq_nonneg _) hx
    rw [Fz_total] at h
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h
  have hF1' : ∀ x : ℤ, ‖Fz b t x‖ ≤ 1 := by
    intro x
    by_cases h : x ∈ Finset.Icc (-(b:ℤ)) b
    · exact hF1 x h
    · rw [Finset.mem_Icc] at h
      rw [Fz_out t x (by omega), norm_zero]; exact zero_le_one
  have hpt : ∀ x ∈ I, θ^2 * ‖Fz b t (x-1) - Fz b t (x+1)‖^2 - 4 * θ * ((M + 2*θ) * δ)
      ≤ (x.natAbs:ℝ)^2 * ‖Fz b t x‖^2 := by
    intro x hx
    rw [hI, Finset.mem_Icc] at hx
    set u : ℂ := (x:ℂ) * Fz b t x with hu
    set v : ℂ := -(Complex.I * t) * (Fz b t (x-1) - Fz b t (x+1)) with hv
    have hxM : ‖(x:ℂ)‖ = (x.natAbs:ℝ) := by
      rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    have hxM' : (x.natAbs:ℝ) ≤ M := by
      have : x.natAbs ≤ M := by omega
      exact_mod_cast this
    have hun : ‖u‖ = (x.natAbs:ℝ) * ‖Fz b t x‖ := by rw [hu, norm_mul, hxM]
    have hvn : ‖v‖ = θ * ‖Fz b t (x-1) - Fz b t (x+1)‖ := by
      rw [hv, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hv2 : ‖v‖ ≤ 2 * θ := by
      rw [hvn, mul_comm 2 θ]
      apply mul_le_mul_of_nonneg_left _ hθ0
      refine le_trans (norm_sub_le _ _) ?_
      have := hF1' (x-1); have := hF1' (x+1); linarith
    have huv : ‖u - v‖ ≤ (M + 2*θ) * δ := by
      have hrec := zg_rec t x
      have e : u - v = (x:ℂ) * (Fz b t x - zg t x)
          + (Complex.I * t) * ((Fz b t (x-1) - zg t (x-1)) - (Fz b t (x+1) - zg t (x+1))) := by
        rw [hu, hv]; linear_combination hrec
      rw [e, add_mul]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · rw [norm_mul, hxM]
        exact mul_le_mul hxM' (hFg x (by omega) (by omega)) (norm_nonneg _) (Nat.cast_nonneg _)
      · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← hθ,
          mul_comm 2 θ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hθ0
        refine le_trans (norm_sub_le _ _) ?_
        have := hFg (x-1) (by omega) (by omega)
        have := hFg (x+1) (by omega) (by omega)
        linarith
    have hsq : ‖v‖^2 - 4 * θ * ((M + 2*θ) * δ) ≤ ‖u‖^2 := by
      have h1 : ‖v‖ - ‖u - v‖ ≤ ‖u‖ := by
        have := norm_sub_norm_le v u
        rw [norm_sub_rev] at this
        linarith
      have h2 : ‖v‖ * ‖u - v‖ ≤ 2 * θ * ((M + 2*θ) * δ) :=
        mul_le_mul hv2 huv (norm_nonneg _) (by positivity)
      have h3 : 0 ≤ (M + 2*θ) * δ := mul_nonneg (by positivity) hδ0
      rcases le_or_gt ‖u - v‖ ‖v‖ with h | h
      · have h4 := pow_le_pow_left₀ (sub_nonneg.mpr h) h1 2
        nlinarith [sq_nonneg ‖u - v‖]
      · have h4 : ‖v‖^2 ≤ ‖v‖ * ‖u - v‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
        have h5 : 0 ≤ θ * ((M + 2*θ) * δ) := mul_nonneg hθ0 h3
        nlinarith [sq_nonneg ‖u‖]
    rw [hvn, hun, mul_pow, mul_pow] at hsq
    exact hsq
  have hshift : ∀ c : ℤ, c = 1 ∨ c = -1 → (99/100 : ℝ) ≤ ∑ x ∈ I, ‖Fz b t (x + c)‖^2 := by
    intro c hc
    have h1 : ∑ x ∈ Finset.Icc (-((M-1 : ℕ):ℤ)) ((M-1 : ℕ):ℤ), ‖Fz b t x‖^2
        ≤ ∑ x ∈ I, ‖Fz b t (x + c)‖^2 := by
      have e : ∑ x ∈ I, ‖Fz b t (x + c)‖^2 = ∑ y ∈ I.map (addRightEmbedding c), ‖Fz b t y‖^2 := by
        rw [Finset.sum_map]; rfl
      rw [e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => sq_nonneg _)
      rw [Finset.mem_Icc] at hy
      rw [Finset.mem_map]
      refine ⟨y - c, ?_, by simp⟩
      rw [hI, Finset.mem_Icc]; omega
    refine le_trans ?_ h1
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(b:ℤ)) b)
      (fun x => M ≤ x.natAbs) (fun x => ‖Fz b t x‖^2)
    rw [Fz_total] at h2
    have h3 := Fz_far_mass (b := b) t M (by omega) (by rw [← hθ]; linarith)
    have e : (Finset.Icc (-(b:ℤ)) b).filter (fun x => ¬ M ≤ x.natAbs)
        = Finset.Icc (-((M-1 : ℕ):ℤ)) ((M-1 : ℕ):ℤ) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      omega
    rw [e] at h2
    linarith
  have hdiff : (19/10 : ℝ) ≤ ∑ x ∈ I, ‖Fz b t (x-1) - Fz b t (x+1)‖^2 := by
    have hpar : ∀ x : ℤ, ‖Fz b t (x-1) - Fz b t (x+1)‖^2
        = 2 * ‖Fz b t (x + -1)‖^2 + 2 * ‖Fz b t (x+1)‖^2 - ‖Fz b t (x-1) + Fz b t (x+1)‖^2 := by
      intro x
      have := parallelogram_law_with_norm ℝ (Fz b t (x-1)) (Fz b t (x+1))
      rw [← sub_eq_add_neg]
      simp only [sq]
      linarith
    simp_rw [hpar]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := hshift (-1) (Or.inr rfl)
    have h2 := hshift 1 (Or.inl rfl)
    have h3 : ∑ x ∈ I, ‖Fz b t (x-1) + Fz b t (x+1)‖^2 ≤ 2 := by
      rw [← Fz_energy (b := b) t (by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ => sq_nonneg _)
    linarith
  have herr : (I.card : ℝ) * (4 * θ * ((M + 2*θ) * δ)) ≤ θ^2 / 10 := by
    have hcard : (I.card : ℝ) ≤ 43 * θ := by
      have : I.card = 2*M+1 := by rw [hI, Int.card_Icc]; omega
      rw [this]; push_cast; linarith
    have hδb : δ ≤ 4 * (3/100)^b := by
      have := tail_small (b := b) t (by rw [← hθ]; exact hb) (by omega)
      rw [hδ]; linarith
    have hθb : θ * (3/100)^b ≤ 1/10^9 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (pow_small b hb200)
    have h1 : (I.card : ℝ) * (4 * θ * ((M + 2*θ) * δ))
        ≤ 43 * θ * (4 * θ * ((23 * θ) * (4 * (3/100)^b))) := by
      apply mul_le_mul hcard _ (mul_nonneg (by positivity) (mul_nonneg (by positivity) hδ0))
        (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (by linarith) hδb hδ0 (by positivity)
    refine le_trans h1 ?_
    have e : 43 * θ * (4 * θ * ((23 * θ) * (4 * (3/100:ℝ)^b)))
        = 15824 * θ^2 * (θ * (3/100)^b) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hθb (show 0 ≤ 15824 * θ^2 by positivity)
    nlinarith [sq_nonneg θ]
  have hlow : (18/10 : ℝ) * θ^2 ≤ ∑ x ∈ I, (x.natAbs:ℝ)^2 * ‖Fz b t x‖^2 := by
    have h := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    have := mul_le_mul_of_nonneg_left hdiff (sq_nonneg θ)
    nlinarith
  set p := ∑ x ∈ (Finset.Icc (-(b:ℤ)) b).filter (fun x => θ ≤ (x.natAbs:ℝ)), ‖Fz b t x‖^2 with hp
  have hup : ∑ x ∈ I, (x.natAbs:ℝ)^2 * ‖Fz b t x‖^2 ≤ θ^2 + (M:ℝ)^2 * p := by
    have h1 : ∀ x ∈ I, (x.natAbs:ℝ)^2 * ‖Fz b t x‖^2
        ≤ θ^2 * ‖Fz b t x‖^2 + (M:ℝ)^2 * (if θ ≤ (x.natAbs:ℝ) then ‖Fz b t x‖^2 else 0) := by
      intro x hx
      rw [hI, Finset.mem_Icc] at hx
      have hxM : (x.natAbs:ℝ) ≤ M := by
        have : x.natAbs ≤ M := by omega
        exact_mod_cast this
      split <;> rename_i h
      · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hxM 2
        have h2 := mul_le_mul_of_nonneg_right this (sq_nonneg ‖Fz b t x‖)
        have h3 := mul_nonneg (sq_nonneg θ) (sq_nonneg ‖Fz b t x‖)
        linarith
      · rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (not_le.mp h).le 2)
          (sq_nonneg _)
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    apply add_le_add
    · have : ∑ x ∈ I, ‖Fz b t x‖^2 ≤ 1 := by
        rw [← Fz_total (b := b) t]
        exact Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ => sq_nonneg _)
      have := mul_le_mul_of_nonneg_left this (sq_nonneg θ)
      linarith
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [hp, Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ => by split <;> positivity)
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : (M:ℝ)^2 * p ≤ 441 * θ^2 * p := by
    apply mul_le_mul_of_nonneg_right _ hp0
    have := pow_le_pow_left₀ (Nat.cast_nonneg M) hM2 2
    nlinarith
  have h6 : θ^2 * (8/10) ≤ θ^2 * (441 * p) := by nlinarith
  have hθpos : 0 < θ^2 := by positivity
  have h7 := le_of_mul_le_mul_left h6 hθpos
  linarith

/-! ### Marginals -/

lemma amp_marginal (t : ℝ) (r0 : Fin D) (S : Finset (Fin (2*b+1))) :
    ∑ o ∈ Finset.univ.filter (fun o : Off D b => o r0 ∈ S), ‖amp b t o‖^2
      = ∑ j ∈ S, ‖phi b t j‖^2 := by
  set g : Fin D → Fin (2*b+1) → ℝ := fun r j =>
    if r = r0 then (if j ∈ S then ‖phi b t j‖^2 else 0) else ‖phi b t j‖^2 with hg
  have e1 : ∀ o : Off D b, (if o r0 ∈ S then ‖amp b t o‖^2 else 0) = ∏ r, g r (o r) := by
    intro o
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
    have e2 : ∏ r ∈ Finset.univ.erase r0, g r (o r)
        = ∏ r ∈ Finset.univ.erase r0, ‖phi b t (o r)‖^2 :=
      Finset.prod_congr rfl fun r hr => by simp only [hg, if_neg (Finset.ne_of_mem_erase hr)]
    rw [e2]
    simp only [hg, if_true]
    split
    · unfold amp
      rw [norm_prod, ← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
    · rw [zero_mul]
  rw [Finset.sum_filter]
  simp_rw [e1]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
  have e3 : ∏ r ∈ Finset.univ.erase r0, ∑ j, g r j = 1 :=
    Finset.prod_eq_one fun r hr => by
      simp only [hg, if_neg (Finset.ne_of_mem_erase hr), phi_sum_sq]
  rw [e3, mul_one]
  simp only [hg, if_true]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma l1_ge_coord (x y : St D ℓ) (r : Fin D) : Int.natAbs ((x r : ℤ) - (y r : ℤ)) ≤ l1dist x y :=
  Finset.single_le_sum (f := fun r => Int.natAbs ((x r : ℤ) - (y r : ℤ)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-! ### The two lower bounds -/

section Bounds

variable (D ℓ : ℕ) (Jh Δ T : ℝ) (A' : ℕ) (C : Circuit (Wire (fun _ : Fin D => ℓ) 1 A')) (ε : ℝ)

/-- The hypothesis of the theorem. -/
def Sim : Prop :=
  ‖(C.matrix * iota0 (L := fun _ : Fin D => ℓ) (q := 1) (K := A') -
      iota0 (L := fun _ : Fin D => ℓ) (q := 1) (K := A') *
        evol (hXXZ (fun _ : Fin D => ℓ) Jh Δ) T :
      Matrix (Wire (fun _ : Fin D => ℓ) 1 A' → Bool) (Dat (fun _ : Fin D => ℓ) 1 → Bool) ℂ)‖ ≤ ε

variable {D ℓ Jh Δ T A' C ε}

lemma ballistic (hD : 1 ≤ D) (hℓ : 5000 * D ≤ ℓ) (hJ : 0 < Jh) (hC : IsNN C)
    (happ : Sim D ℓ Jh Δ T A' C ε) (hε : ε ≤ 1/100)
    (hθ1 : 1 ≤ Jh * |T|) (hθ2 : 2048 * (Jh * |T|) ≤ ℓ) : Jh * |T| ≤ C.depth := by
  by_contra hcon
  rw [not_le] at hcon
  set θ := Jh * |T| with hθ
  set b := (ℓ - 3) / 2 with hbdef
  have hb1 : 2 * b + 3 ≤ ℓ := by omega
  have hb2 : ℓ ≤ 2 * b + 4 := by omega
  have hbD : 10 * D + 200 ≤ b := by omega
  have hbθ : 200 * θ ≤ b := by
    have h1 : (ℓ:ℝ) ≤ 2 * b + 4 := by exact_mod_cast hb2
    have h2 : (200:ℝ) ≤ b := by exact_mod_cast (show 200 ≤ b by omega)
    linarith
  let P : Probes D ℓ 1 b :=
    { c := fun _ _ => b + 1
      lo := fun _ _ => le_rfl
      hi := fun _ _ => by omega
      sep := fun i j h => absurd (Subsingleton.elim i j) h }
  set r0 : Fin D := ⟨0, hD⟩ with hr0
  set S : Finset (Fin (2*b+1)) := Finset.univ.filter (fun j => θ ≤ ((((j.val:ℤ) - b).natAbs : ℕ):ℝ))
    with hS
  set R : Finset (Off D b) := Finset.univ.filter (fun o => o r0 ∈ S) with hR
  have hdist : ∀ i j : Fin 1, ∀ o ∈ R, C.depth < l1dist (P.pos j (fun _ => center b)) (P.pos i o) := by
    intro i j o ho
    have h1 := (Finset.mem_filter.mp ho).2
    have h2 := (Finset.mem_filter.mp h1).2
    have h3 : C.depth < (((o r0).val:ℤ) - b).natAbs := by
      have := lt_of_lt_of_le hcon h2
      exact_mod_cast this
    refine lt_of_lt_of_le h3 (le_trans (le_of_eq ?_) (l1_ge_coord _ _ r0))
    rw [P.pos_val, P.pos_val]
    show _ = Int.natAbs (((b + 1 - b + b : ℕ) : ℤ) - ((b + 1 - b + (o r0).val : ℕ) : ℤ))
    omega
  obtain ⟨t, ht, hineq⟩ := main_ineq P Jh Δ T hJ A' C hC ε happ R hdist
  rw [← hθ] at ht hineq
  have hp : 1/900 ≤ ∑ o ∈ R, ‖amp b t o‖^2 := by
    rw [hR, amp_marginal]
    have h := spread (b := b) t (by rw [ht]; exact hθ1) (by rw [ht]; exact hbθ)
    rw [ht, Finset.sum_filter, sum_Icc_fin b
      (fun x => if θ ≤ (x.natAbs:ℝ) then ‖Fz b t x‖^2 else 0)] at h
    simp_rw [Fz_fin] at h
    rw [hS, Finset.sum_filter]
    exact h
  rw [pow_one, sub_sub_cancel] at hineq
  have h1 : (1:ℝ)/30 ≤ Real.sqrt (∑ o ∈ R, ‖amp b t o‖^2) := by
    rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith
  have h2 : Real.sqrt (2 * D) * tail b t * θ ≤ 1/100 := by
    have hs : Real.sqrt (2 * D) ≤ 2 * D := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1:ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    have htl := tail_small (b := b) t (by rw [ht]; exact hbθ) (by omega)
    have hDb : (D:ℝ) ≤ b := by exact_mod_cast (show D ≤ b by omega)
    have hθb : θ ≤ b := by linarith
    have hps := pow_small b (by omega)
    have hbb : (b:ℝ) * (b * (3/100)^b) ≤ 1/1000 := by
      have h4 : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self).le
      calc (b:ℝ) * (b * (3/100)^b) ≤ 2^b * (2^b * (3/100)^b) := by
            apply mul_le_mul h4 (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
              (by positivity)
        _ = (12/100)^b := by rw [← mul_pow, ← mul_pow]; norm_num
        _ ≤ (12/100)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ 1/1000 := by norm_num
    have h3 : Real.sqrt (2 * D) * tail b t * θ ≤ (2 * b) * (2 * (3/100)^b) * b := by
      apply mul_le_mul _ hθb (by linarith) (by positivity)
      exact mul_le_mul (le_trans hs (by linarith)) htl (tail_nonneg _ _) (by positivity)
    have e : (2 * (b:ℝ)) * (2 * (3/100)^b) * b = 4 * ((b:ℝ) * (b * (3/100)^b)) := by ring
    linarith
  have : ((1:ℕ):ℝ) * (Real.sqrt (2 * D) * tail b t) * θ = Real.sqrt (2 * D) * tail b t * θ := by
    rw [Nat.cast_one, one_mul]
  rw [this] at hineq
  linarith

set_option maxHeartbeats 1000000 in
lemma probes_bound (hD : 1 ≤ D) (hJ : 0 < Jh) (hC : IsNN C)
    (happ : Sim D ℓ Jh Δ T A' C ε) (hε0 : 0 < ε) (hε : ε ≤ 1/100)
    (hθ1 : 1 ≤ Jh * |T|) (lq : ℕ) (hlq : 2 * (Jh * |T|) ≤ lq) (hlqd : C.depth < lq)
    (hlqℓ : 512 * D * lq ≤ ℓ) :
    Real.log ((ℓ:ℝ)^D / ε) ≤ (38 + 1024 * (D:ℝ)^2) * lq * Real.log (8 * lq / (Jh * |T|)) := by
  set θ := Jh * |T| with hθ
  have hθ0 : 0 < θ := by linarith
  have hlq1 : 1 ≤ lq := by omega
  have hlqr : (1:ℝ) ≤ lq := by exact_mod_cast hlq1
  set b := 64 * D * lq with hbdef
  have h64 : 64 * lq ≤ b := by
    rw [hbdef]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 64 hD)
  have hb8 : 8 * b ≤ ℓ := by
    have : 8 * b = 512 * D * lq := by rw [hbdef]; ring
    omega
  have hb64 : 64 ≤ b := le_trans (Nat.le_mul_of_pos_right 64 hlq1) h64
  set N := (ℓ - 1) / (2*b+2) with hNdef
  have hN1 : N * (2*b+2) ≤ ℓ - 1 := Nat.div_mul_le_self _ _
  have hNpos : 1 ≤ N := by
    rw [hNdef, Nat.le_div_iff_mul_le (by omega)]; omega
  have hN16 : ℓ ≤ 16 * b * N := by
    have h1 : ℓ - 1 < (2*b+2) * (N+1) := Nat.lt_mul_div_succ _ (by omega)
    have h2 : (2*b+2) * (N+1) ≤ (4*b) * (2*N) := Nat.mul_le_mul (by omega) (by omega)
    have e : (4*b) * (2*N) = 8 * b * N := by ring
    have e2 : 16 * b * N = 2 * (8 * b * N) := by ring
    omega
  set u : ℝ := θ / (8 * lq) with hu
  have hu0 : 0 < u := by positivity
  have hu16 : u ≤ 1/16 := by
    rw [hu, div_le_iff₀ (by positivity)]; linarith
  set q : ℝ := u ^ lq with hq
  have hq0 : 0 < q := pow_pos hu0 _
  have hq1 : q ≤ 1/16 := by
    refine le_trans (pow_le_pow_of_le_one hu0.le (by linarith) hlq1) ?_
    rwa [pow_one]
  set p0 : ℝ := q^2 / 4 with hp0
  have hp00 : 0 < p0 := by positivity
  have hp01 : p0 ≤ 1/4 := by
    rw [hp0]
    have := pow_le_pow_left₀ hq0.le (show q ≤ 1 by linarith) 2
    rw [one_pow] at this; linarith
  set K := min (N^D) ⌊1/p0⌋₊ with hKdef
  have hcard : K ≤ Fintype.card (Fin D → Fin N) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact min_le_left _ _
  obtain ⟨e⟩ : Nonempty (Fin K ↪ (Fin D → Fin N)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hmul : ∀ (i : Fin K) (r : Fin D), ((e i r).val + 1) * (2*b+2) ≤ ℓ - 1 := fun i r =>
    le_trans (Nat.mul_le_mul_right _ (e i r).isLt) hN1
  let P : Probes D ℓ K b :=
    { c := fun i r => b + 1 + (e i r).val * (2*b+2)
      lo := fun _ _ => Nat.le_add_right _ _
      hi := fun i r => by
        have := hmul i r
        rw [Nat.succ_mul] at this
        omega
      sep := fun i j h => by
        have : e i ≠ e j := fun c => h (e.injective c)
        obtain ⟨r, hr⟩ := Function.ne_iff.mp this
        refine ⟨r, ?_⟩
        have hv : (e i r).val ≠ (e j r).val := fun c => hr (Fin.ext c)
        rcases Nat.lt_or_gt_of_ne hv with h' | h'
        · left
          have := Nat.mul_le_mul_right (2*b+2) (Nat.succ_le_of_lt h')
          rw [Nat.succ_mul] at this
          omega
        · right
          have := Nat.mul_le_mul_right (2*b+2) (Nat.succ_le_of_lt h')
          rw [Nat.succ_mul] at this
          omega }
  set r0 : Fin D := ⟨0, hD⟩ with hr0
  have hjlt : b + lq < 2*b+1 := by omega
  set j0 : Fin (2*b+1) := ⟨b + lq, hjlt⟩ with hj0
  set R : Finset (Off D b) := Finset.univ.filter (fun o => o r0 ∈ ({j0} : Finset _)) with hR
  have hdist : ∀ i j : Fin K, ∀ o ∈ R, C.depth < l1dist (P.pos j (fun _ => center b)) (P.pos i o) := by
    intro i j o ho
    have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp ho).2
    have hcen : ∀ r, (P.pos j (fun _ => center b) r).val = P.c j r := by
      intro r
      have := P.lo j r
      rw [P.pos_val]; show P.c j r - b + b = P.c j r; omega
    by_cases hij : i = j
    · subst hij
      refine lt_of_lt_of_le hlqd (le_trans ?_ (l1_ge_coord _ _ r0))
      have := P.lo i r0
      rw [hcen, P.pos_val, h1]
      show lq ≤ Int.natAbs ((P.c i r0 : ℤ) - ((P.c i r0 - b + (b + lq) : ℕ) : ℤ))
      omega
    · obtain ⟨r, hr⟩ := P.sep i j hij
      refine lt_of_lt_of_le hlqd (le_trans ?_ (l1_ge_coord _ _ r))
      have := P.lo i r
      have := (o r).isLt
      rw [hcen, P.pos_val]
      omega
  obtain ⟨t, ht, hineq⟩ := main_ineq P Jh Δ T hJ A' C hC ε happ R hdist
  rw [← hθ] at ht hineq
  have hpval : ∑ o ∈ R, ‖amp b t o‖^2 = ‖phi b t j0‖^2 := by
    rw [hR, amp_marginal, Finset.sum_singleton]
  set p := ∑ o ∈ R, ‖amp b t o‖^2 with hp
  have hp1 : p ≤ 1 := by
    rw [← amp_sum_sq (D := D) (b := b) t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  -- tail estimates
  have hbr : (64:ℝ) * lq ≤ b := by exact_mod_cast h64
  have htail : tail b t ≤ 2 * u^b := by
    have h1 : 12 * |t| ≤ b := by rw [ht]; linarith
    refine le_trans (tail_bound b t h1 (by omega)) ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    rw [ht, hu, div_le_div_iff₀ (by exact_mod_cast (show 0 < b by omega)) (by positivity)]
    have := mul_le_mul_of_nonneg_left hbr hθ0.le
    have := mul_nonneg hθ0.le (show (0:ℝ) ≤ lq by positivity)
    nlinarith
  have hpow : ∀ m n : ℕ, m + n ≤ b → u^b ≤ u^m * (1/16)^n := by
    intro m n h
    calc u^b ≤ u^(m+n) := pow_le_pow_of_le_one hu0.le (by linarith) h
      _ = u^m * u^n := pow_add _ _ _
      _ ≤ u^m * (1/16)^n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu16 n) (pow_nonneg hu0.le _)
  have hamp : q / 2 ≤ ‖phi b t j0‖ := by
    have hz := zg_lower t lq hlq1 (by rw [ht]; exact hθ0) (by rw [ht]; exact hlq)
    rw [ht, ← hu, ← hq] at hz
    have hd := phi_sub_zg b t j0
    have e : ((j0.val:ℤ) - b) = (lq:ℤ) := by rw [hj0]; push_cast; ring
    rw [e] at hd
    have h1 : u^b ≤ q * (1/16)^2 := hpow lq 2 (by omega)
    have h2 := norm_sub_norm_le (zg t (lq:ℤ)) (phi b t j0)
    rw [norm_sub_rev] at h2
    linarith
  have hpp0 : p0 ≤ p := by
    rw [hpval, hp0]
    have := pow_le_pow_left₀ (by positivity) hamp 2
    rw [div_pow] at this
    norm_num at this
    exact this
  set η : ℝ := Real.sqrt (2 * D) * tail b t * θ with hη
  have hη0 : 0 ≤ η := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (tail_nonneg _ _)) hθ0.le
  have hηp : η ≤ p0 / 100 := by
    have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
    have hs : Real.sqrt (2 * D) ≤ 2 * D := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h1 : u^b ≤ q^2 * (1/16)^(lq + 60 * D) := by
      have h2 : lq * 2 + (lq + 60 * D) ≤ b := by
        have h3 : 60 * D ≤ 60 * D * lq := Nat.le_mul_of_pos_right _ hlq1
        have h4 : lq ≤ D * lq := Nat.le_mul_of_pos_left _ hD
        have e : b = 60 * D * lq + 4 * (D * lq) := by rw [hbdef]; ring
        omega
      have := hpow (lq*2) (lq + 60*D) h2
      rwa [pow_mul u lq 2, ← hq] at this
    have hθlq : θ ≤ lq := by linarith
    have hA : (lq:ℝ) * (1/16)^lq ≤ 1 := by
      have h4 : (lq:ℝ) ≤ 16^lq := by
        exact_mod_cast (le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by norm_num) lq))
      calc (lq:ℝ) * (1/16)^lq ≤ 16^lq * (1/16)^lq := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have hB : (D:ℝ) * (1/16)^(60*D) ≤ 1/10000 := by
      have h4 : (D:ℝ) ≤ 16^D := by
        exact_mod_cast (le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by norm_num) D))
      calc (D:ℝ) * (1/16)^(60*D) ≤ 16^D * (1/16)^(60*D) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (16 * (1/16)^60)^D := by rw [pow_mul, ← mul_pow]
        _ ≤ (16 * (1/16)^60)^1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hD
        _ ≤ 1/10000 := by norm_num
    have h3 : η ≤ (2 * D) * (2 * (q^2 * (1/16)^(lq + 60 * D))) * lq := by
      rw [hη]
      apply mul_le_mul _ hθlq hθ0.le (by positivity)
      refine mul_le_mul hs (le_trans htail ?_) (tail_nonneg _ _) (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have e : (2 * (D:ℝ)) * (2 * (q^2 * (1/16)^(lq + 60 * D))) * lq
        = 4 * q^2 * (((lq:ℝ) * (1/16)^lq) * ((D:ℝ) * (1/16)^(60*D))) := by
      rw [pow_add]; ring
    rw [e] at h3
    have h5 : ((lq:ℝ) * (1/16)^lq) * ((D:ℝ) * (1/16)^(60*D)) ≤ 1 * (1/10000) :=
      mul_le_mul hA hB (by positivity) zero_le_one
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * q^2 by positivity)
    rw [hp0]
    have := sq_nonneg q
    linarith
  set w : ℝ := (K:ℝ) * p0 with hw
  have hw0 : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hp00.le
  have hKf : (K:ℝ) ≤ 1/p0 :=
    le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le (by positivity))
  have hw1 : w ≤ 1 := by
    rw [hw]
    have := mul_le_mul_of_nonneg_right hKf hp00.le
    rwa [one_div_mul_cancel hp00.ne'] at this
  have hw9 : w ≤ 9 * ε^2 := by
    have h1 : (1 - p)^K ≤ 1 / (1 + w) := by
      have h2 : (1-p)^K ≤ (1-p0)^K := pow_le_pow_left₀ (by linarith) (by linarith) _
      have h3 : (1-p0)^K * (1 + w) ≤ 1 := by
        have h4 : 1 + w ≤ (1 + p0)^K := by
          rw [hw]; exact one_add_mul_le_pow (by linarith) K
        have h5 : (1-p0)^K * (1+p0)^K ≤ 1 := by
          rw [← mul_pow]
          exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
        exact le_trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg (by linarith) _)) h5
      rw [le_div_iff₀ (by linarith)]
      exact le_trans (mul_le_mul_of_nonneg_right h2 (by linarith)) h3
    have h2 : w / 2 ≤ 1 - (1-p)^K := by
      have : 1 / (1 + w) ≤ 1 - w/2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h3 : Real.sqrt (w/2) ≤ 2 * ε + (K:ℝ) * η := by
      refine le_trans (Real.sqrt_le_sqrt h2) (le_trans hineq (le_of_eq ?_))
      rw [hη]; ring
    set s := Real.sqrt w with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s^2 = w := Real.sq_sqrt hw0
    have hs1 : s ≤ 1 := by
      rw [hs, Real.sqrt_le_left zero_le_one, one_pow]; exact hw1
    have h4 : (7/10) * s ≤ Real.sqrt (w/2) := by
      rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, hs2]
      linarith
    have h5 : (K:ℝ) * η ≤ s / 100 := by
      have h6 : (K:ℝ) * η ≤ w / 100 := by
        have := mul_le_mul_of_nonneg_left hηp (Nat.cast_nonneg (α := ℝ) K)
        rw [hw]; linarith
      have h7 : w ≤ s := by
        rw [← hs2, sq]
        exact mul_le_of_le_one_right hs0 hs1
      linarith
    have h8 : s ≤ 3 * ε := by linarith
    have := pow_le_pow_left₀ hs0 h8 2
    rw [hs2] at this
    linarith
  have hKN : K = N^D := by
    by_contra hne
    have hK : K = ⌊1/p0⌋₊ := by
      have h1 : ⌊1/p0⌋₊ ≤ N^D := by
        by_contra c
        exact hne (min_eq_left (not_le.mp c).le)
      rw [hKdef, min_eq_right h1]
    have h1 : 1/p0 < (K:ℝ) + 1 := by rw [hK]; exact Nat.lt_floor_add_one _
    have h2 : 1 < w + p0 := by
      rw [div_lt_iff₀ hp00] at h1
      rw [hw]; linarith
    have h3 : ε^2 ≤ (1/100)^2 := pow_le_pow_left₀ hε0.le hε 2
    have h4 : (1/100 : ℝ)^2 = 1/10000 := by norm_num
    linarith
  -- take logarithms
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  set X : ℝ := 1024 * D * lq with hX
  have hX0 : 0 < X := by positivity
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓN : (ℓ:ℝ) ≤ X * N := by
    have : (ℓ:ℝ) ≤ 16 * b * N := by exact_mod_cast hN16
    refine le_trans this (le_of_eq ?_)
    rw [hX, hbdef]; push_cast; ring
  have hmain : (ℓ:ℝ)^D * q^2 ≤ 36 * ε^2 * X^D := by
    have h1 : (ℓ:ℝ)^D ≤ X^D * (N:ℝ)^D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hℓpos.le hℓN D
    have h2 : (N:ℝ)^D * q^2 ≤ 36 * ε^2 := by
      have : w = (N:ℝ)^D * q^2 / 4 := by
        rw [hw, hp0, hKN]; push_cast; ring
      linarith
    calc (ℓ:ℝ)^D * q^2 ≤ X^D * (N:ℝ)^D * q^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = X^D * ((N:ℝ)^D * q^2) := by ring
      _ ≤ X^D * (36 * ε^2) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hX0.le _)
      _ = 36 * ε^2 * X^D := by ring
  have hlog := Real.log_le_log (mul_pos (pow_pos hℓpos _) (pow_pos hq0 _)) hmain
  rw [Real.log_mul (pow_pos hℓpos _).ne' (pow_pos hq0 _).ne',
    Real.log_mul (mul_pos (by norm_num) (pow_pos hε0 _)).ne' (pow_pos hX0 _).ne',
    Real.log_mul (by norm_num) (pow_pos hε0 _).ne', Real.log_pow, hq, ← pow_mul, Real.log_pow,
    Real.log_pow, Real.log_pow] at hlog
  set L := Real.log (8 * lq / θ) with hL
  have hlogu : Real.log u = -L := by
    rw [hL, hu, ← Real.log_inv, inv_div]
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hθ0]
    have := Real.exp_one_lt_three
    have := mul_le_mul_of_nonneg_right this.le hθ0.le
    linarith
  rw [hlogu] at hlog
  push_cast at hlog
  have hlogX : Real.log X ≤ X := Real.log_le_self hX0.le
  have hlog36 : Real.log 36 ≤ 36 := Real.log_le_self (by norm_num)
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le (by linarith)
  rw [Real.log_div (pow_pos hℓpos _).ne' hε0.ne', Real.log_pow]
  have h1 : (D:ℝ) * Real.log X ≤ D * X := mul_le_mul_of_nonneg_left hlogX (by positivity)
  have hlqL : (1:ℝ) ≤ lq * L := one_le_mul_of_one_le_of_one_le hlqr hL1
  have h2 : (36:ℝ) ≤ 36 * (lq * L) := by linarith
  have h3 : (D:ℝ) * X ≤ 1024 * (D:ℝ)^2 * (lq * L) := by
    have e : (D:ℝ) * X = 1024 * (D:ℝ)^2 * lq := by rw [hX]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_mul_of_one_le_right (by positivity) hL1
  have e : (38 + 1024 * (D:ℝ)^2) * lq * L
      = 36 * (lq * L) + 1024 * (D:ℝ)^2 * (lq * L) + 2 * (lq * L) := by ring
  rw [e]
  linarith

end Bounds

end OptLocalHamSim.Dev.T17

open scoped Matrix.Norms.L2Operator

namespace OptLocalHamSim

open Supplement Dev.T17

theorem chk_theorem_17 (D : ℕ) (hD : 1 ≤ D) (Δ₀ : ℝ) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ c_time c_lb ε_lb : ℝ, 0 < c_time ∧ 0 < c_lb ∧ 0 < ε_lb ∧ ∃ ℓ₀ : ℕ,
      ∀ (Δ : ℝ), |Δ| ≤ Δ₀ → ∀ (J : ℝ) (ℓ : ℕ), ℓ₀ ≤ ℓ → ∀ T : ℝ,
        2 * (D : ℝ) * (1 + Δ₀) ≤ J * |T| → J * |T| ≤ c_time * (ℓ : ℝ) →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε_lb →
        ∀ (K : ℕ) (U : ConstDepthUnitary.Circuit (Wire (fun _ : Fin D => ℓ) 1 K)), IsNN U →
          ‖(U.matrix * iota0 (L := fun _ : Fin D => ℓ) (q := 1) (K := K) -
              iota0 (L := fun _ : Fin D => ℓ) (q := 1) (K := K) *
                evol (hXXZ (fun _ : Fin D => ℓ) (J / (2 * (D : ℝ) * (1 + Δ₀))) Δ) T :
              Matrix (Wire (fun _ : Fin D => ℓ) 1 K → Bool) (Dat (fun _ : Fin D => ℓ) 1 → Bool) ℂ)‖
            ≤ ε →
          c_lb * min (ℓ : ℝ)
              ((timeCount J T : ℝ) +
                Real.log ((numQubits (fun _ : Fin D => ℓ) 1 : ℝ) / ε) /
                  Real.log (Real.exp 1 +
                    Real.log ((numQubits (fun _ : Fin D => ℓ) 1 : ℝ) / ε) / (timeCount J T : ℝ)))
            ≤ (U.depth : ℝ) := by
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  set κ : ℝ := 2 * (D : ℝ) * (1 + Δ₀) with hκ
  have hκ2 : 2 ≤ κ := by
    have h1 : (2:ℝ) * 1 ≤ 2 * D := by linarith
    have h2 := mul_le_mul h1 (show (1:ℝ) ≤ 1 + Δ₀ by linarith) zero_le_one (by positivity)
    rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  set C1 : ℝ := 38 + 1024 * (D:ℝ)^2 with hC1
  have hC11 : 1 ≤ C1 := by rw [hC1]; nlinarith
  set C3 : ℝ := κ + 1 + 4 * (C1 * (8 + κ)) with hC3
  have hC30 : 0 < C3 := by
    have : 0 ≤ C1 * (8 + κ) := mul_nonneg (by linarith) (by linarith)
    rw [hC3]; linarith
  set α : ℝ := 1 / (512 * D) with hα
  have hα0 : 0 < α := by positivity
  refine ⟨1 / (2048 * D), min (α / 8) (1 / C3), 1/100, by positivity,
    lt_min (by positivity) (by positivity), by norm_num, 5000 * D, ?_⟩
  intro Δ _ J ℓ hℓ T hlow hup ε hε0 hε K U hU happ
  set d : ℕ := U.depth with hd
  have hJT : 0 < J * |T| := lt_of_lt_of_le hκ0 hlow
  have hJ : 0 < J := pos_of_mul_pos_left hJT (abs_nonneg _)
  set Jh : ℝ := J / κ with hJh
  have hJh0 : 0 < Jh := div_pos hJ hκ0
  set θ : ℝ := Jh * |T| with hθ
  have hθκ : κ * θ = J * |T| := by rw [hθ, hJh]; field_simp
  have hθ1 : 1 ≤ θ := by
    have : κ * 1 ≤ κ * θ := by rw [hθκ, mul_one]; exact hlow
    exact le_of_mul_le_mul_left this hκ0
  have hℓr : (5000:ℝ) * D ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hθℓ : 4096 * (D:ℝ) * θ ≤ ℓ := by
    have h1 : 2 * θ ≤ J * |T| := by
      rw [← hθκ]; exact mul_le_mul_of_nonneg_right hκ2 (by linarith)
    have h2 := le_trans h1 hup
    have h3 : 1 / (2048 * (D:ℝ)) * ℓ = ℓ / (2048 * D) := by ring
    rw [h3, le_div_iff₀ (by positivity)] at h2
    linarith
  have hθℓ' : 2048 * θ ≤ ℓ := by
    have h1 : 4096 * θ ≤ 4096 * (D:ℝ) * θ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    linarith
  have hsim : Sim D ℓ Jh Δ T K U ε := happ
  have hmin0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ min (ℓ:ℝ) x := fun x hx => le_min hℓ0 hx
  set m : ℝ := Real.log ((numQubits (fun _ : Fin D => ℓ) 1 : ℝ) / ε) with hm
  have hn : (numQubits (fun _ : Fin D => ℓ) 1 : ℝ) = (ℓ:ℝ)^D := by
    unfold numQubits
    rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hm0 : 0 ≤ m := by
    rw [hm, hn]
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0, one_mul]
    have h1 : (1:ℝ) ≤ ℓ := by linarith
    have h2 : (1:ℝ) ≤ (ℓ:ℝ)^D := one_le_pow₀ h1
    linarith
  set Tc : ℝ := (timeCount J T : ℝ) with hTc
  have hTc1 : 1 ≤ Tc := by
    rw [hTc]; unfold timeCount; exact_mod_cast le_max_left _ _
  have hTcup : Tc ≤ (κ + 1) * θ := by
    have h1 : (1:ℝ) ≤ J * |T| := by linarith
    have h2 : 1 ≤ ⌈J * |T|⌉₊ := Nat.one_le_ceil_iff.mpr hJT
    have h3 : Tc = (⌈J * |T|⌉₊ : ℝ) := by
      rw [hTc]; unfold timeCount; rw [max_eq_right h2]
    have h4 := Nat.ceil_lt_add_one hJT.le
    rw [h3]
    have e : (κ+1) * θ = κ * θ + θ := by ring
    linarith
  set Lm : ℝ := Real.log (Real.exp 1 + m / Tc) with hLm
  have hTc0 : 0 < Tc := by linarith
  have hLm1 : 1 ≤ Lm := by
    rw [hLm]
    have : 0 ≤ m / Tc := div_nonneg hm0 hTc0.le
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hX0 : 0 ≤ m / Lm := div_nonneg hm0 (by linarith)
  have hsum0 : 0 ≤ Tc + m / Lm := by linarith
  by_cases hbig : α * ℓ / 8 ≤ d
  · refine le_trans (mul_le_mul (min_le_left _ _) (min_le_left _ _) (hmin0 _ hsum0)
      (by positivity)) ?_
    have e : α / 8 * (ℓ:ℝ) = α * ℓ / 8 := by ring
    rw [e]; exact hbig
  rw [not_le] at hbig
  have hbal : θ ≤ d := ballistic hD hℓ hJh0 hU hsim hε hθ1 hθℓ'
  have hd1 : (1:ℝ) ≤ d := le_trans hθ1 hbal
  set lq : ℕ := max ⌈2 * θ⌉₊ (d+1) with hlqdef
  have hlq2 : 2 * θ ≤ lq := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _)
  have hlqd : d < lq := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hceil : (⌈2*θ⌉₊ : ℝ) < 2*θ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hαℓ : 8 ≤ α * ℓ := by
    rw [hα, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hθα : 8 * θ ≤ α * ℓ := by
    rw [hα, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have e : 8 * θ * (512 * (D:ℝ)) = 4096 * D * θ := by ring
    rw [e]; exact hθℓ
  have hlqmax : (lq:ℝ) ≤ α * ℓ := by
    rw [hlqdef, Nat.cast_max]
    apply max_le
    · linarith
    · push_cast; linarith
  have hlqℓ : 512 * D * lq ≤ ℓ := by
    have h1 : (lq:ℝ) * (512 * D) ≤ ℓ := by
      rw [hα, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hlqmax
      exact hlqmax
    have h2 : (512:ℝ) * D * lq ≤ ℓ := by linarith
    exact_mod_cast h2
  have hlq4 : (lq:ℝ) ≤ 4 * d := by
    rw [hlqdef, Nat.cast_max]
    apply max_le
    · linarith
    · push_cast; linarith
  have hpb := probes_bound hD hJh0 hU hsim hε0 hε hθ1 lq hlq2 hlqd hlqℓ
  rw [← hθ, ← hn, ← hm, ← hC1] at hpb
  have hlq0 : (0:ℝ) < lq := by linarith
  have hθ0 : 0 < θ := by linarith
  have hX : m / Lm ≤ C1 * (8 + κ) * lq := by
    have h8κ : 1 ≤ C1 * (8 + κ) := one_le_mul_of_one_le_of_one_le hC11 (by linarith)
    rw [div_le_iff₀ (by linarith)]
    rcases le_or_gt m lq with h | h
    · refine le_trans h ?_
      have h1 : (lq:ℝ) ≤ C1 * (8 + κ) * lq := le_mul_of_one_le_left hlq0.le h8κ
      exact le_trans h1 (le_mul_of_one_le_right (le_trans hlq0.le h1) hLm1)
    · have hL : Real.log (8 * lq / θ) ≤ (8 + κ) * Lm := by
        have hy : (lq:ℝ) / ((κ+1) * θ) ≤ Real.exp 1 + m / Tc := by
          have h1 : (lq:ℝ) / ((κ+1) * θ) ≤ lq / Tc :=
            div_le_div_of_nonneg_left hlq0.le hTc0 hTcup
          have h2 : (lq:ℝ) / Tc ≤ m / Tc := div_le_div_of_nonneg_right h.le hTc0.le
          have := Real.exp_pos 1
          linarith
        have hy0 : 0 < (lq:ℝ) / ((κ+1) * θ) := div_pos hlq0 (mul_pos (by linarith) hθ0)
        have h1 : Real.log ((lq:ℝ) / ((κ+1) * θ)) ≤ Lm := Real.log_le_log hy0 hy
        have e : 8 * (lq:ℝ) / θ = 8 * (κ+1) * (lq / ((κ+1) * θ)) := by
          have : κ + 1 ≠ 0 := by linarith
          field_simp
        rw [e, Real.log_mul (by positivity) hy0.ne', Real.log_mul (by norm_num) (by linarith)]
        have h2 : Real.log 8 ≤ 7 := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num); linarith
        have h3 : Real.log (κ+1) ≤ κ := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < κ+1 by linarith); linarith
        have h4 : (7 + κ) * 1 ≤ (7 + κ) * Lm := mul_le_mul_of_nonneg_left hLm1 (by linarith)
        have e2 : (8 + κ) * Lm = (7+κ) * Lm + Lm := by ring
        linarith
      refine le_trans hpb (le_trans (mul_le_mul_of_nonneg_left hL
        (mul_nonneg (by linarith) hlq0.le)) (le_of_eq (by ring)))
  have htotal : Tc + m / Lm ≤ C3 * d := by
    have h1 : Tc ≤ (κ+1) * d := le_trans hTcup (mul_le_mul_of_nonneg_left hbal (by linarith))
    have h2 : m / Lm ≤ C1 * (8 + κ) * (4 * d) :=
      le_trans hX (mul_le_mul_of_nonneg_left hlq4 (mul_nonneg (by linarith) (by linarith)))
    have e : C3 * d = (κ+1) * d + C1 * (8 + κ) * (4 * d) := by rw [hC3]; ring
    linarith
  refine le_trans (mul_le_mul (min_le_right _ _) (min_le_right _ _) (hmin0 _ hsum0)
    (by positivity)) ?_
  rw [one_div, inv_mul_le_iff₀ hC30]
  exact htotal

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_theorem_17 := @OptLocalHamSim.chk_theorem_17
