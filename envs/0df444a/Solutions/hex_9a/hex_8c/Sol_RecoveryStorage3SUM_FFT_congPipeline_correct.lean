-- Prove2me | solution 1 for RecoveryStorage3SUM.FFT.congPipeline_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:01.752699+00:00
-- url     : https://prove2.me/submissions/53100281-841b-474c-b52a-c2bdc43c0408

import Mathlib
import Definitions.hex_4c.hex_c0.Def_RecoveryStorage3SUM_FFT

set_option autoImplicit false



namespace RS3_W1
open Complex RecoveryStorage3SUM.FFT

noncomputable def stageC (k : ℕ) (Ω : ℕ → ℂ) (s : ℕ) (X : ℕ → ℂ) (idx : ℕ) : ℂ :=
  let m := 2 ^ s
  let h := 2 ^ (k - s - 1)
  let r := idx / (2 * m)
  let j' := idx % (2 * m)
  let j := j' % m
  let t := Ω (j * h) * X ((r + h) * m + j)
  if j' < m then X (r * m + j) + t else X (r * m + j) - t

noncomputable def fftAuxC (k : ℕ) (Ω : ℕ → ℂ) (X : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => X
  | s + 1 => stageC k Ω s (fftAuxC k Ω X s)

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ t ∈ Finset.range (2 * m), f t =
      ∑ t ∈ Finset.range m, f (2 * t) + ∑ t ∈ Finset.range m, f (2 * t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

lemma div_mul_add {r m j : ℕ} (hj : j < m) : (r * m + j) / m = r := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hj
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]

lemma mod_mul_add {r m j : ℕ} (hj : j < m) : (r * m + j) % m = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Exact Stockham invariant. -/
theorem fftAuxC_eq (k : ℕ) (ζ : ℂ) (hζ : ζ ^ (2 ^ k) = 1) (hζ2 : 1 ≤ k → ζ ^ (2 ^ (k - 1)) = -1)
    (X : ℕ → ℂ) (s : ℕ) (hs : s ≤ k) (idx : ℕ) (hidx : idx < 2 ^ k) :
    fftAuxC k (fun m => ζ ^ m) X s idx =
      ∑ t ∈ Finset.range (2 ^ s), X (idx / 2 ^ s + 2 ^ (k - s) * t) *
        ζ ^ (2 ^ (k - s) * (idx % 2 ^ s) * t) := by
  induction s generalizing idx with
  | zero => simp [fftAuxC]
  | succ s ih =>
    obtain ⟨d, rfl⟩ : ∃ d, k = s + 1 + d := ⟨k - (s + 1), by omega⟩
    have e1 : s + 1 + d - s - 1 = d := by omega
    have e2 : s + 1 + d - s = d + 1 := by omega
    have e3 : s + 1 + d - (s + 1) = d := by omega
    have hk : (2 : ℕ) ^ (s + 1 + d) = 2 ^ d * (2 * 2 ^ s) := by
      rw [pow_add, pow_succ]; ring
    have hζL : ζ ^ (2 ^ d * (2 * 2 ^ s)) = 1 := by rw [← hk]; exact hζ
    have hζH : ζ ^ (2 ^ d * 2 ^ s) = -1 := by
      have := hζ2 (by omega)
      rwa [show s + 1 + d - 1 = d + s by omega, pow_add] at this
    set m := 2 ^ s with hm
    set h := 2 ^ d with hh
    have hm0 : 0 < m := by positivity
    have hh0 : 0 < h := by positivity
    set r := idx / (2 * m) with hr
    set j' := idx % (2 * m) with hj'
    set j := j' % m with hj
    have hj'lt : j' < 2 * m := Nat.mod_lt _ (by omega)
    have hjlt : j < m := Nat.mod_lt _ hm0
    have hidx' : idx = r * (2 * m) + j' := by rw [hr, hj']; exact (Nat.div_add_mod' idx (2 * m)).symm
    have hrh : r < h := by
      rw [hr, Nat.div_lt_iff_lt_mul (by omega)]; rw [hk] at hidx; linarith
    have hpow : (2 : ℕ) ^ (s + 1) = 2 * m := by rw [pow_succ, hm]; ring
    have hIH1 := ih (by omega) (r * m + j) (by
      rw [hk]; nlinarith)
    have hIH2 := ih (by omega) ((r + h) * m + j) (by
      rw [hk]; nlinarith)
    rw [e2, div_mul_add hjlt, mod_mul_add hjlt] at hIH1 hIH2
    rw [hpow, e3]
    rw [← hr, ← hj']
    show stageC (s + 1 + d) (fun m => ζ ^ m) s (fftAuxC (s + 1 + d) (fun m => ζ ^ m) X s) idx = _
    unfold stageC
    simp only [e1]
    rw [← hm, ← hh, ← hr, ← hj', ← hj, hIH1, hIH2, sum_range_two_mul]
    have hpar : ∀ t : ℕ, ζ ^ (h * j' * (2 * t)) = ζ ^ (2 ^ (d + 1) * j * t) := by
      intro t
      rcases Nat.lt_or_ge j' m with hlt | hge
      · rw [show j = j' from Nat.mod_eq_of_lt hlt, pow_succ, ← hh]; ring_nf
      · have hjj : j' = j + m := by
          rw [hj, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hjj, pow_succ, ← hh]
        rw [show h * (j + m) * (2 * t) = h * 2 * j * t + (h * (2 * m)) * t by ring, pow_add ζ,
          pow_mul ζ (h * (2 * m)) t, hζL, one_pow, mul_one]
    have hodd : ∀ t : ℕ, ζ ^ (h * j' * (2 * t + 1)) =
        (if j' < m then ζ ^ (j * h) else -ζ ^ (j * h)) * ζ ^ (2 ^ (d + 1) * j * t) := by
      intro t
      rw [show h * j' * (2 * t + 1) = h * j' * (2 * t) + h * j' by ring, pow_add ζ, hpar]
      rcases Nat.lt_or_ge j' m with hlt | hge
      · rw [if_pos hlt, show j = j' from Nat.mod_eq_of_lt hlt]; ring_nf
      · have hjj : j' = j + m := by
          rw [hj, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [if_neg (by omega), hjj, show h * (j + m) = j * h + h * m by ring, pow_add ζ (j * h), hζH]
        ring
    have hidx2 : ∀ t : ℕ, r + h * (2 * t) = r + 2 ^ (d + 1) * t := by
      intro t; rw [pow_succ, ← hh]; ring
    have hidx3 : ∀ t : ℕ, r + h * (2 * t + 1) = r + h + 2 ^ (d + 1) * t := by
      intro t; rw [pow_succ, ← hh]; ring
    simp only [hpar, hodd, hidx2, hidx3]
    split_ifs with hc
    · rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro t _; ring
    · rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro t _; ring

/-- After all `k` stages: the DFT. -/
theorem fftC_eq (k : ℕ) (ζ : ℂ) (hζ : ζ ^ (2 ^ k) = 1) (hζ2 : 1 ≤ k → ζ ^ (2 ^ (k - 1)) = -1)
    (X : ℕ → ℂ) (idx : ℕ) (hidx : idx < 2 ^ k) :
    fftAuxC k (fun m => ζ ^ m) X k idx =
      ∑ t ∈ Finset.range (2 ^ k), X t * ζ ^ (idx * t) := by
  rw [fftAuxC_eq k ζ hζ hζ2 X k le_rfl idx hidx]
  simp [Nat.div_eq_of_lt hidx, Nat.mod_eq_of_lt hidx]

end RS3_W1



namespace RS3_W1
open Complex RecoveryStorage3SUM.FFT

noncomputable def toC (x : Fx) : ℂ := ⟨(x.1 : ℝ), (x.2 : ℝ)⟩

lemma toC_add (x y : Fx) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

lemma toC_sub (x y : Fx) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

lemma toC_re (x : Fx) : (toC x).re = x.1 := rfl
lemma toC_im (x : Fx) : (toC x).im = x.2 := rfl

lemma ediv_err (a S : ℤ) (hS : 0 < S) : |((a / S : ℤ) : ℝ) - (a : ℝ) / S| ≤ 1 := by
  have h1 := Int.emod_nonneg a hS.ne'
  have h2 := Int.emod_lt_of_pos a hS
  have h3 := Int.mul_ediv_add_emod a S
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have h3r : (a : ℝ) = S * ((a / S : ℤ) : ℝ) + ((a % S : ℤ) : ℝ) := by exact_mod_cast h3.symm
  have h1r : (0 : ℝ) ≤ ((a % S : ℤ) : ℝ) := by exact_mod_cast h1
  have h2r : ((a % S : ℤ) : ℝ) < S := by exact_mod_cast h2
  have hq : (a : ℝ) / S = ((a / S : ℤ) : ℝ) + ((a % S : ℤ) : ℝ) / S := by
    rw [h3r]; field_simp
  have hr1 : ((a % S : ℤ) : ℝ) / S < 1 := by rw [div_lt_one hSr]; exact h2r
  have hr0 : 0 ≤ ((a % S : ℤ) : ℝ) / S := div_nonneg h1r hSr.le
  rw [hq, abs_le]
  constructor <;> linarith

lemma fmul_err (S : ℕ) (hS : 0 < S) (x y : Fx) :
    ‖toC (fmul S x y) - toC x * toC y / (S : ℂ)‖ ≤ 2 := by
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have e1 := ediv_err (x.1 * y.1 - x.2 * y.2) S hS'
  have e2 := ediv_err (x.1 * y.2 + x.2 * y.1) S hS'
  have hre : (toC (fmul S x y) - toC x * toC y / (S : ℂ)).re =
      (((x.1 * y.1 - x.2 * y.2) / (S : ℤ) : ℤ) : ℝ) - (((x.1 * y.1 - x.2 * y.2 : ℤ)) : ℝ) / ((S : ℤ) : ℝ) := by
    simp [toC, fmul]
  have him : (toC (fmul S x y) - toC x * toC y / (S : ℂ)).im =
      (((x.1 * y.2 + x.2 * y.1) / (S : ℤ) : ℤ) : ℝ) - (((x.1 * y.2 + x.2 * y.1 : ℤ)) : ℝ) / ((S : ℤ) : ℝ) := by
    simp [toC, fmul]
  rw [hre, him]; linarith

/-- Index facts for a stage. -/
lemma stage_idx (k s idx : ℕ) (hs : s < k) (hidx : idx < 2 ^ k) :
    (idx / (2 * 2 ^ s) + 2 ^ (k - s - 1)) * 2 ^ s + idx % (2 * 2 ^ s) % 2 ^ s < 2 ^ k ∧
    idx / (2 * 2 ^ s) * 2 ^ s + idx % (2 * 2 ^ s) % 2 ^ s < 2 ^ k ∧
    idx % (2 * 2 ^ s) % 2 ^ s * 2 ^ (k - s - 1) < 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = s + 1 + d := ⟨k - (s + 1), by omega⟩
  have e1 : s + 1 + d - s - 1 = d := by omega
  rw [e1]
  have hk : (2 : ℕ) ^ (s + 1 + d) = 2 ^ d * (2 * 2 ^ s) := by rw [pow_add, pow_succ]; ring
  rw [hk] at hidx ⊢
  set m := 2 ^ s
  set h := 2 ^ d
  have hm0 : 0 < m := by positivity
  have hh0 : 0 < h := by positivity
  have hjlt : idx % (2 * m) % m < m := Nat.mod_lt _ hm0
  have hrh : idx / (2 * m) < h := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- One stage: error and magnitude propagation. -/
lemma stage_err (S k s : ℕ) (hS : 0 < S) (hs : s < k) (W : ℕ → Fx) (Ω : ℕ → ℂ)
    (X : ℕ → Fx) (Y : ℕ → ℂ) (e M η : ℝ) (he : 0 ≤ e) (hη : η ≤ S) (hη0 : 0 ≤ η)
    (hΩ : ∀ m, ‖Ω m‖ = 1)
    (hW : ∀ m < 2 ^ k, ‖toC (W m) - S * Ω m‖ ≤ η)
    (hX : ∀ i < 2 ^ k, ‖toC (X i) - Y i‖ ≤ e) (hY : ∀ i < 2 ^ k, ‖Y i‖ ≤ M)
    (idx : ℕ) (hidx : idx < 2 ^ k) :
    ‖toC (stage S k W s X idx) - stageC k Ω s Y idx‖ ≤ 3 * e + η * M / S + 2 ∧
      ‖stageC k Ω s Y idx‖ ≤ 2 * M := by
  obtain ⟨i1, i2, i3⟩ := stage_idx k s idx hs hidx
  unfold stage stageC
  simp only
  set m := 2 ^ s
  set h := 2 ^ (k - s - 1)
  set r := idx / (2 * m)
  set j := idx % (2 * m) % m
  set v := X ((r + h) * m + j)
  set u := X (r * m + j)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hv := hX _ i1
  have hu := hX _ i2
  have hvY := hY _ i1
  have huY := hY _ i2
  have hw := hW _ i3
  have hΩj := hΩ (j * h)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hvY
  -- twiddle product error
  have ht : ‖toC (fmul S (W (j * h)) v) - Ω (j * h) * Y ((r + h) * m + j)‖ ≤
      2 * e + η * M / S + 2 := by
    have f1 := fmul_err S hS (W (j * h)) v
    have hvn : ‖toC v‖ ≤ M + e := by
      calc ‖toC v‖ = ‖(toC v - Y ((r + h) * m + j)) + Y ((r + h) * m + j)‖ := by ring_nf
        _ ≤ ‖toC v - Y ((r + h) * m + j)‖ + ‖Y ((r + h) * m + j)‖ := norm_add_le _ _
        _ ≤ M + e := by linarith
    have key : toC (fmul S (W (j * h)) v) - Ω (j * h) * Y ((r + h) * m + j) =
        (toC (fmul S (W (j * h)) v) - toC (W (j * h)) * toC v / (S : ℂ)) +
        (toC (W (j * h)) - S * Ω (j * h)) * toC v / (S : ℂ) +
        Ω (j * h) * (toC v - Y ((r + h) * m + j)) := by
      field_simp
      ring
    rw [key]
    have n2 : ‖(toC (W (j * h)) - S * Ω (j * h)) * toC v / (S : ℂ)‖ ≤ η * (M + e) / S := by
      rw [norm_div, norm_mul, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hSr.le
      exact mul_le_mul hw hvn (norm_nonneg _) hη0
    have n3 : ‖Ω (j * h) * (toC v - Y ((r + h) * m + j))‖ ≤ e := by
      rw [norm_mul, hΩj, one_mul]; exact hv
    have n2' : η * (M + e) / S ≤ η * M / S + e := by
      rw [mul_add, add_div]
      have : η * e / S ≤ e := by
        rw [div_le_iff₀ hSr]; nlinarith
      linarith
    calc _ ≤ ‖toC (fmul S (W (j * h)) v) - toC (W (j * h)) * toC v / (S : ℂ) +
          (toC (W (j * h)) - S * Ω (j * h)) * toC v / (S : ℂ)‖ +
          ‖Ω (j * h) * (toC v - Y ((r + h) * m + j))‖ := norm_add_le _ _
      _ ≤ (2 + η * (M + e) / S) + e := by
          gcongr
          exact le_trans (norm_add_le _ _) (by linarith)
      _ ≤ 2 * e + η * M / S + 2 := by linarith
  have hYt : ‖Ω (j * h) * Y ((r + h) * m + j)‖ ≤ M := by
    rw [norm_mul, hΩj, one_mul]; exact hvY
  split_ifs
  · constructor
    · rw [toC_add]
      calc _ = ‖(toC u - Y (r * m + j)) + (toC (fmul S (W (j * h)) v) -
              Ω (j * h) * Y ((r + h) * m + j))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
    · exact le_trans (norm_add_le _ _) (by linarith)
  · constructor
    · rw [toC_sub]
      calc _ = ‖(toC u - Y (r * m + j)) - (toC (fmul S (W (j * h)) v) -
              Ω (j * h) * Y ((r + h) * m + j))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    · exact le_trans (norm_sub_le _ _) (by linarith)

/-- The whole transform: error and magnitude. -/
lemma fft_err (S k : ℕ) (hS : 0 < S) (W : ℕ → Fx) (Ω : ℕ → ℂ)
    (X : ℕ → Fx) (Y : ℕ → ℂ) (e0 M0 η : ℝ) (he : 0 ≤ e0) (hη : η ≤ S) (hη0 : 0 ≤ η)
    (hM0 : 0 ≤ M0) (hΩ : ∀ m, ‖Ω m‖ = 1)
    (hW : ∀ m < 2 ^ k, ‖toC (W m) - S * Ω m‖ ≤ η)
    (hX : ∀ i < 2 ^ k, ‖toC (X i) - Y i‖ ≤ e0) (hY : ∀ i < 2 ^ k, ‖Y i‖ ≤ M0) :
    ∀ s ≤ k, ∀ i < 2 ^ k,
      ‖toC (fftAux S k W X s i) - fftAuxC k Ω Y s i‖ ≤ 4 ^ s * (e0 + η * M0 / S + 2) ∧
      ‖fftAuxC k Ω Y s i‖ ≤ 2 ^ s * M0 := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hc : 0 ≤ η * M0 / S := by positivity
  intro s
  induction s with
  | zero => intro _ i hi; simp only [fftAux, fftAuxC, pow_zero, one_mul]; exact ⟨by linarith [hX i hi], hY i hi⟩
  | succ s ih =>
    intro hs i hi
    have IH := ih (by omega)
    have h4 : (0 : ℝ) ≤ 4 ^ s * (e0 + η * M0 / S + 2) := by positivity
    have st := stage_err S k s hS (by omega) W Ω (fftAux S k W X s) (fftAuxC k Ω Y s)
      (4 ^ s * (e0 + η * M0 / S + 2)) (2 ^ s * M0) η h4 hη hη0 hΩ hW
      (fun i hi => (IH i hi).1) (fun i hi => (IH i hi).2) i hi
    simp only [fftAux, fftAuxC]
    refine ⟨le_trans st.1 ?_, by rw [pow_succ]; linarith [st.2]⟩
    have h24 : (2 : ℝ) ^ s ≤ 4 ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have h14 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
    have : η * (2 ^ s * M0) / S ≤ 4 ^ s * (η * M0 / S) := by
      rw [show η * (2 ^ s * M0) / S = 2 ^ s * (η * M0 / S) by ring]
      exact mul_le_mul_of_nonneg_right h24 hc
    rw [pow_succ]
    nlinarith

/-- Twiddle table error. -/
lemma tw_err (S : ℕ) (hS : 0 < S) (ω : Fx) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (eω : ℝ) (heω : 0 ≤ eω)
    (hω : ‖toC ω - S * ζ‖ ≤ eω) (Mx : ℕ) (hMx : 2 * (Mx : ℝ) * eω ≤ S) :
    ∀ m ≤ Mx, ‖toC (tw S ω m) - S * ζ ^ m‖ ≤ 2 * m * (eω + 2) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : toC (tw S ω 0) - S * ζ ^ 0 = 0 := by apply Complex.ext <;> simp [tw, toC]
    rw [h0]; simp
  | succ m ih =>
    intro hm
    have IH := ih (by omega)
    have f1 := fmul_err S hS (tw S ω m) ω
    have hωn : ‖toC ω‖ ≤ S + eω := by
      calc ‖toC ω‖ = ‖(toC ω - S * ζ) + S * ζ‖ := by ring_nf
        _ ≤ ‖toC ω - S * ζ‖ + ‖(S : ℂ) * ζ‖ := norm_add_le _ _
        _ ≤ S + eω := by rw [norm_mul, hζ, Complex.norm_natCast]; linarith
    have key : toC (tw S ω (m + 1)) - S * ζ ^ (m + 1) =
        (toC (fmul S (tw S ω m) ω) - toC (tw S ω m) * toC ω / (S : ℂ)) +
        (toC (tw S ω m) - S * ζ ^ m) * toC ω / (S : ℂ) +
        ζ ^ m * (toC ω - S * ζ) := by
      simp only [tw]; field_simp; ring
    rw [key]
    have n2 : ‖(toC (tw S ω m) - S * ζ ^ m) * toC ω / (S : ℂ)‖ ≤
        2 * m * (eω + 2) * (S + eω) / S := by
      rw [norm_div, norm_mul, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hSr.le
      exact mul_le_mul IH hωn (norm_nonneg _) (by positivity)
    have n3 : ‖ζ ^ m * (toC ω - S * ζ)‖ ≤ eω := by
      rw [norm_mul, norm_pow, hζ, one_pow, one_mul]; exact hω
    have hmx : 2 * (m : ℝ) * eω ≤ S := by
      have : (m : ℝ) ≤ Mx := by exact_mod_cast (show m ≤ Mx by omega)
      nlinarith
    have n2' : 2 * m * (eω + 2) * (S + eω) / S ≤ 2 * m * (eω + 2) + (eω + 2) := by
      rw [div_le_iff₀ hSr]
      have : 2 * (m : ℝ) * (eω + 2) * eω ≤ (eω + 2) * S := by nlinarith
      nlinarith
    calc _ ≤ ‖toC (fmul S (tw S ω m) ω) - toC (tw S ω m) * toC ω / (S : ℂ) +
          (toC (tw S ω m) - S * ζ ^ m) * toC ω / (S : ℂ)‖ + ‖ζ ^ m * (toC ω - S * ζ)‖ :=
          norm_add_le _ _
      _ ≤ (2 + 2 * m * (eω + 2) * (S + eω) / S) + eω := by
          gcongr
          exact le_trans (norm_add_le _ _) (by linarith)
      _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * (eω + 2) := by push_cast; linarith

end RS3_W1



namespace RS3_W1
open RecoveryStorage3SUM.FFT Real

lemma half_le (S : ℕ) : ∀ s, (halfAngle S s).1 ≤ S
  | 0 => by simp [halfAngle]
  | s + 1 => by
    have ih := half_le S s
    simp only [halfAngle]
    have h1 : ((S : ℤ) + (halfAngle S s).1).toNat ≤ 2 * S := by omega
    have h2 : S * ((S : ℤ) + (halfAngle S s).1).toNat / 2 ≤ S * S := by
      calc S * ((S : ℤ) + (halfAngle S s).1).toNat / 2 ≤ S * (2 * S) / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)
        _ = S * S := by rw [show S * (2 * S) = 2 * (S * S) by ring]; omega
    have h3 : Nat.sqrt (S * ((S : ℤ) + (halfAngle S s).1).toNat / 2) ≤ S := by
      calc _ ≤ Nat.sqrt (S * S) := Nat.sqrt_le_sqrt h2
        _ = S := Nat.sqrt_eq S
    exact_mod_cast h3

lemma half_nonneg (S s : ℕ) (hs : 1 ≤ s) : 0 ≤ (halfAngle S s).1 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [halfAngle]; positivity

/-- `|⌊√x⌋ - √y| ≤ |x - y| / √y + 1` for `y > 0`. -/
lemma nat_sqrt_err (x : ℕ) (y : ℝ) (hy : 0 < y) :
    |(Nat.sqrt x : ℝ) - √y| ≤ |(x : ℝ) - y| / √y + 1 := by
  have a1 := Real.nat_sqrt_le_real_sqrt (a := x)
  have a2 := Real.real_sqrt_lt_nat_sqrt_succ (a := x)
  have hsy : 0 < √y := Real.sqrt_pos.mpr hy
  have hsx : 0 ≤ √(x : ℝ) := Real.sqrt_nonneg _
  have key : |√(x : ℝ) - √y| ≤ |(x : ℝ) - y| / √y := by
    rw [le_div_iff₀ hsy]
    have hprod : (√(x : ℝ) - √y) * (√(x : ℝ) + √y) = (x : ℝ) - y := by
      have := Real.sq_sqrt (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
      have := Real.sq_sqrt hy.le
      nlinarith
    rw [← hprod, abs_mul, abs_of_pos (by positivity : 0 < √(x : ℝ) + √y)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have : |(Nat.sqrt x : ℝ) - √(x : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |(Nat.sqrt x : ℝ) - √y| = |((Nat.sqrt x : ℝ) - √(x : ℝ)) + (√(x : ℝ) - √y)| := by ring_nf
    _ ≤ |(Nat.sqrt x : ℝ) - √(x : ℝ)| + |√(x : ℝ) - √y| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Floor of half: `|⌊a/2⌋ - a/2| ≤ 1`. -/
lemma nat_half_err (a : ℕ) : |((a / 2 : ℕ) : ℝ) - (a : ℝ) / 2| ≤ 1 := by
  have h := Nat.div_add_mod a 2
  have hm : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hr : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + ((a % 2 : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hm' : ((a % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ ((a % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hr, abs_le]; constructor <;> linarith

lemma half_cos_err (S : ℕ) (hS : 4 ≤ S) :
    ∀ s, |((halfAngle S s).1 : ℝ) - S * cos (π / 2 ^ s)| ≤ 8
  | 0 => by simp [halfAngle]
  | 1 => by simp [halfAngle]
  | s + 2 => by
    have ih := half_cos_err S hS (s + 1)
    set c := (halfAngle S (s + 1)).1 with hc
    have hc0 : 0 ≤ c := half_nonneg S (s + 1) (by omega)
    have hcS : c ≤ S := half_le S (s + 1)
    have hSr : (4 : ℝ) ≤ S := by exact_mod_cast hS
    set θ := π / 2 ^ (s + 1) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ2 : θ ≤ π / 2 := by
      rw [hθ]; apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hθ' : π / 2 ^ (s + 2) = θ / 2 := by rw [hθ, pow_succ]; ring
    have hval : (halfAngle S (s + 2)).1 =
        (Nat.sqrt (S * ((S : ℤ) + c).toNat / 2) : ℤ) := rfl
    have htn : ((((S : ℤ) + c).toNat : ℕ) : ℝ) = S + c := by
      have : (((S : ℤ) + c).toNat : ℤ) = S + c := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    set x := S * ((S : ℤ) + c).toNat / 2 with hx
    set y := (S * cos (θ / 2)) ^ 2 with hy
    have hcos2 : 7 / 10 ≤ cos (θ / 2) := by
      have h1 : cos (π / 4) ≤ cos (θ / 2) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith)
      rw [cos_pi_div_four] at h1
      have : (7 / 5 : ℝ) ≤ √2 := by
        rw [show (7 / 5 : ℝ) = √((7 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hsy : √y = S * cos (θ / 2) := Real.sqrt_sq (by positivity)
    have hy0 : 0 < y := by positivity
    have hyform : y = S * (S + S * cos θ) / 2 := by
      rw [hy, mul_pow, cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]; ring
    have hxy : |(x : ℝ) - y| ≤ S * 8 / 2 + 1 := by
      have h1 := nat_half_err (S * ((S : ℤ) + c).toNat)
      rw [Nat.cast_mul, htn] at h1
      rw [hyform]
      have h2 : |(S : ℝ) * (S + c) / 2 - S * (S + S * cos θ) / 2| ≤ S * 8 / 2 := by
        rw [show (S : ℝ) * (S + c) / 2 - S * (S + S * cos θ) / 2 = S / 2 * (c - S * cos θ) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        have : |(c : ℝ) - S * cos θ| ≤ 8 := by rw [hc] at ih ⊢; simpa [hθ] using ih
        nlinarith
      calc |(x : ℝ) - S * (S + S * cos θ) / 2| =
          |((x : ℝ) - S * (S + c) / 2) + ((S : ℝ) * (S + c) / 2 - S * (S + S * cos θ) / 2)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by rw [hx]; push_cast at h1 ⊢; linarith
    have e := nat_sqrt_err x y hy0
    rw [hsy] at e
    rw [hval, hθ']
    push_cast
    have hden : 0 < (S : ℝ) * cos (θ / 2) := by positivity
    have : |(x : ℝ) - y| / (S * cos (θ / 2)) ≤ 7 := by
      rw [div_le_iff₀ hden]; nlinarith
    linarith

lemma half_sin_err (S : ℕ) (hS : 4 ≤ S) (s : ℕ) :
    |((halfAngle S (s + 1)).2 : ℝ) - S * sin (π / 2 ^ (s + 1))| ≤ 5 * 2 ^ s + 1 := by
  have ih := half_cos_err S hS s
  set c := (halfAngle S s).1 with hc
  have hcS : c ≤ S := half_le S s
  have hSr : (4 : ℝ) ≤ S := by exact_mod_cast hS
  set θ := π / 2 ^ s with hθ
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ ≤ π := by
    rw [hθ]; apply div_le_self pi_pos.le (one_le_pow₀ (by norm_num))
  have hθ' : π / 2 ^ (s + 1) = θ / 2 := by rw [hθ, pow_succ]; ring
  have hval : (halfAngle S (s + 1)).2 = (Nat.sqrt (S * ((S : ℤ) - c).toNat / 2) : ℤ) := rfl
  have htn : ((((S : ℤ) - c).toNat : ℕ) : ℝ) = S - c := by
    have : (((S : ℤ) - c).toNat : ℤ) = S - c := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  set x := S * ((S : ℤ) - c).toNat / 2 with hx
  set y := (S * sin (θ / 2)) ^ 2 with hy
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hsin : 1 / 2 ^ s ≤ sin (θ / 2) := by
    have := mul_le_sin (x := θ / 2) (by positivity) (by linarith)
    have e : 2 / π * (θ / 2) = 1 / 2 ^ s := by rw [hθ]; field_simp
    linarith
  have hsin0 : 0 < sin (θ / 2) := lt_of_lt_of_le (by positivity) hsin
  have hsy : √y = S * sin (θ / 2) := Real.sqrt_sq (by positivity)
  have hy0 : 0 < y := by positivity
  have hyform : y = S * (S - S * cos θ) / 2 := by
    rw [hy, mul_pow, sin_sq (θ / 2), cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]; ring
  have hxy : |(x : ℝ) - y| ≤ S * 8 / 2 + 1 := by
    have h1 := nat_half_err (S * ((S : ℤ) - c).toNat)
    rw [Nat.cast_mul, htn] at h1
    rw [hyform]
    have h2 : |(S : ℝ) * (S - c) / 2 - S * (S - S * cos θ) / 2| ≤ S * 8 / 2 := by
      rw [show (S : ℝ) * (S - c) / 2 - S * (S - S * cos θ) / 2 = S / 2 * (S * cos θ - c) by ring,
        abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      have : |(c : ℝ) - S * cos θ| ≤ 8 := by rw [hc] at ih ⊢; simpa [hθ] using ih
      nlinarith
    calc |(x : ℝ) - S * (S - S * cos θ) / 2| =
        |((x : ℝ) - S * (S - c) / 2) + ((S : ℝ) * (S - c) / 2 - S * (S - S * cos θ) / 2)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hx]; push_cast at h1 ⊢; linarith
  have e := nat_sqrt_err x y hy0
  rw [hsy] at e
  rw [hval, hθ']
  push_cast
  have hden : 0 < (S : ℝ) * sin (θ / 2) := by positivity
  have hden' : (S : ℝ) / 2 ^ s ≤ S * sin (θ / 2) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsin (by positivity)
  have : |(x : ℝ) - y| / (S * sin (θ / 2)) ≤ 5 * 2 ^ s := by
    rw [div_le_iff₀ hden]
    have h3 : (S : ℝ) * 8 / 2 + 1 ≤ 5 * 2 ^ s * (S / 2 ^ s) := by
      rw [show 5 * 2 ^ s * ((S : ℝ) / 2 ^ s) = 5 * S by field_simp]; linarith
    nlinarith
  linarith

end RS3_W1



namespace RS3_W1
open Complex RecoveryStorage3SUM.FFT Finset

theorem conv_identity (L p : ℕ) (hL : 0 < L) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) (hpL : 2 * p ≤ L)
    (α β : ℕ → ℝ) (hα : ∀ t, p ≤ t → α t = 0) (hβ : ∀ t, p ≤ t → β t = 0) (u : ℕ) (hu : u < L) :
    ∑ j ∈ range L, (starRingEnd ℂ) ((∑ t ∈ range L, (α t : ℂ) * ζ ^ (j * t)) *
        (∑ t ∈ range L, (β t : ℂ) * ζ ^ (j * t))) * ζ ^ (u * j) =
      L * ∑ t ∈ range L, ∑ t' ∈ range L, if t + t' = u then ((α t * β t' : ℝ) : ℂ) else 0 := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hL.ne'
  have hcz : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [Complex.conj_mul', hn]; simp
  have hcL : ((starRingEnd ℂ) ζ) ^ L = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  -- expand
  have expand : ∀ j : ℕ, (starRingEnd ℂ) ((∑ t ∈ range L, (α t : ℂ) * ζ ^ (j * t)) *
        (∑ t ∈ range L, (β t : ℂ) * ζ ^ (j * t))) * ζ ^ (u * j) =
      ∑ t ∈ range L, ∑ t' ∈ range L, ((α t * β t' : ℝ) : ℂ) *
        ((starRingEnd ℂ) ζ ^ (t + t') * ζ ^ u) ^ j := by
    intro j
    rw [map_mul, map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t' _
    simp only [map_mul, Complex.conj_ofReal, map_pow]
    push_cast
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t ht
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t' ht'
  rw [← Finset.mul_sum]
  by_cases hab : α t * β t' = 0
  · simp [hab]
  have htp : t < p := by
    by_contra h; exact hab (by rw [hα t (by omega), zero_mul])
  have htp' : t' < p := by
    by_contra h; exact hab (by rw [hβ t' (by omega), mul_zero])
  split_ifs with heq
  · have hx : (starRingEnd ℂ) ζ ^ (t + t') * ζ ^ u = 1 := by
      rw [heq, ← mul_pow, hcz, one_pow]
    simp only [hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  · set x := (starRingEnd ℂ) ζ ^ (t + t') * ζ ^ u with hxdef
    have hxL : x ^ L = 1 := by
      rw [hxdef, mul_pow, ← pow_mul, mul_comm (t + t') L, pow_mul, hcL, one_pow, one_mul,
        ← pow_mul, mul_comm u L, pow_mul, hζ.pow_eq_one, one_pow]
    have hx1 : x ≠ 1 := by
      intro hx
      have : ζ ^ u = ζ ^ (t + t') := by
        have h2 : ζ ^ (t + t') * x = ζ ^ u := by
          rw [hxdef, ← mul_assoc, ← mul_pow, mul_comm ζ, hcz, one_pow, one_mul]
        rw [← h2, hx, mul_one]
      exact heq (hζ.pow_inj hu (by omega) this).symm
    rw [geom_sum_eq hx1, hxL, sub_self, zero_div, mul_zero]; simp

lemma residue_add (p : ℕ) (hp : 0 < p) (a b : ℤ) :
    RecoveryStorage3SUM.Adaptive.residue p (a + b) =
      (RecoveryStorage3SUM.Adaptive.residue p a + RecoveryStorage3SUM.Adaptive.residue p b) % p := by
  unfold RecoveryStorage3SUM.Adaptive.residue
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 := Int.emod_nonneg a hp'
  have h2 := Int.emod_nonneg b hp'
  have h3 := Int.emod_nonneg (a + b) hp'
  have key : (a + b) % (p : ℤ) = ((((a % (p : ℤ)).toNat + (b % (p : ℤ)).toNat) % p : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.add_emod]
  rw [key, Int.toNat_natCast]

lemma residue_lt (p : ℕ) (hp : 0 < p) (a : ℤ) : RecoveryStorage3SUM.Adaptive.residue p a < p := by
  unfold RecoveryStorage3SUM.Adaptive.residue
  have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : a % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma hist_eq (p : ℕ) (as : List ℤ) (has : as.Nodup) (t : ℕ) :
    hist p as t = ((as.toFinset.filter fun a => RecoveryStorage3SUM.Adaptive.residue p a = t).card : ℤ) := by
  unfold hist
  rw [← List.toFinset_card_of_nodup (has.filter _)]
  congr 2; ext a; simp

open Classical in
lemma sum_by_residue (p : ℕ) (hp : 0 < p) (as : List ℤ) (has : as.Nodup) (g : ℕ → ℤ) :
    ∑ a ∈ as.toFinset, g (RecoveryStorage3SUM.Adaptive.residue p a) =
      ∑ t ∈ range p, hist p as t * g t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := as.toFinset) (t := range p)
    (g := fun a => RecoveryStorage3SUM.Adaptive.residue p a)
    (fun a _ => Finset.mem_range.mpr (residue_lt p hp a))]
  apply Finset.sum_congr rfl; intro t _
  rw [hist_eq p as has t]
  rw [Finset.sum_congr rfl (g := fun _ => g t) (fun a ha => by rw [(Finset.mem_filter.mp ha).2])]
  simp

theorem fold_count (p L : ℕ) (hp : 1 ≤ p) (hpL : 2 * p ≤ L) (as bs : List ℤ) (has : as.Nodup)
    (hbs : bs.Nodup) (r : ℕ) (hr : r < p) :
    (∑ t ∈ range L, ∑ t' ∈ range L, if t + t' = r then
        (if t < p then hist p as t else 0) * (if t' < p then hist p bs t' else 0) else 0) +
      (∑ t ∈ range L, ∑ t' ∈ range L, if t + t' = r + p then
        (if t < p then hist p as t else 0) * (if t' < p then hist p bs t' else 0) else 0) =
      (RecoveryStorage3SUM.Adaptive.congCount as.toFinset bs.toFinset p r : ℤ) := by
  classical
  have hp0 : 0 < p := hp
  have hsub : range p ⊆ range L := Finset.range_subset_range.mpr (by omega)
  -- restrict to range p
  have restrict : ∀ v : ℕ, (∑ t ∈ range L, ∑ t' ∈ range L, if t + t' = v then
        (if t < p then hist p as t else 0) * (if t' < p then hist p bs t' else 0) else 0) =
      ∑ t ∈ range p, ∑ t' ∈ range p, if t + t' = v then hist p as t * hist p bs t' else 0 := by
    intro v
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro t ht
      have ht' : t < p := Finset.mem_range.mp ht
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro t' ht2
        have ht2' : t' < p := Finset.mem_range.mp ht2
        simp [ht', ht2']
      · intro t' _ h; have : ¬ t' < p := fun h' => h (Finset.mem_range.mpr h'); simp [this]
    · intro t _ h
      have : ¬ t < p := fun h' => h (Finset.mem_range.mpr h')
      simp [this]
  rw [restrict, restrict, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have comb : ∀ t ∈ range p, ∀ t' ∈ range p,
      ((if t + t' = r then hist p as t * hist p bs t' else 0) +
        (if t + t' = r + p then hist p as t * hist p bs t' else 0)) =
      hist p as t * (if (t + t') % p = r then hist p bs t' else 0) := by
    intro t ht t' ht'
    have h1 := Finset.mem_range.mp ht
    have h2 := Finset.mem_range.mp ht'
    by_cases e1 : t + t' = r
    · have : (t + t') % p = r := by rw [e1, Nat.mod_eq_of_lt hr]
      rw [if_pos e1, if_neg (show t + t' ≠ r + p by omega), if_pos this, add_zero]
    · by_cases e2 : t + t' = r + p
      · have : (t + t') % p = r := by rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        rw [if_neg e1, if_pos e2, if_pos this, zero_add]
      · have : (t + t') % p ≠ r := by
          intro h
          rcases Nat.lt_or_ge (t + t') p with h3 | h3
          · rw [Nat.mod_eq_of_lt h3] at h; exact e1 h
          · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h; omega
        rw [if_neg e1, if_neg e2, if_neg this, add_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (comb t ht))]
  simp_rw [← Finset.mul_sum]
  -- the right side
  unfold RecoveryStorage3SUM.Adaptive.congCount
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  have inner : ∀ a : ℤ, (∑ b ∈ bs.toFinset,
      (if RecoveryStorage3SUM.Adaptive.residue p (a + b) = r then (1 : ℤ) else 0)) =
      ∑ t' ∈ range p, (if (RecoveryStorage3SUM.Adaptive.residue p a + t') % p = r then
        hist p bs t' else 0) := by
    intro a
    have := sum_by_residue p hp0 bs hbs
      (fun t' => if (RecoveryStorage3SUM.Adaptive.residue p a + t') % p = r then 1 else 0)
    simp only [residue_add p hp0]
    rw [this]
    apply Finset.sum_congr rfl; intro t' _
    split_ifs <;> simp
  simp_rw [inner]
  rw [sum_by_residue p hp0 as has
    (fun t => ∑ t' ∈ range p, if (t + t') % p = r then hist p bs t' else 0)]

end RS3_W1



namespace RS3_W1
open Complex RecoveryStorage3SUM.FFT Finset

lemma bnd_base (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) (a b : ℕ) (ha : a ≤ 8) (hb : b ≤ 8) :
    l ^ a * N ^ b ≤ l ^ 8 * N ^ 8 :=
  mul_le_mul (pow_le_pow_right₀ (by linarith) ha) (pow_le_pow_right₀ (by linarith) hb)
    (by positivity) (by positivity)
lemma bnd_eta (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) : 24 * l ^ 2 ≤ 2 ^ 20 * l ^ 8 * N ^ 8 := by
  have := bnd_base l N hl hN 2 0 (by norm_num) (by norm_num)
  simp only [pow_zero, mul_one] at this
  nlinarith
lemma bnd_mx (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) : 2 * l * (10 * l) ≤ 2 ^ 20 * l ^ 8 * N ^ 8 := by
  have := bnd_eta l N hl hN; nlinarith
lemma bnd_S4 (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) : 4 ≤ 2 ^ 20 * l ^ 8 * N ^ 8 := by
  have := bnd_eta l N hl hN; nlinarith
lemma bnd_tw (l m : ℝ) (hl : 2 ≤ l) (hm : m ≤ l) (_hm0 : 0 ≤ m) : 2 * m * (10 * l + 2) ≤ 24 * l ^ 2 := by
  nlinarith
lemma bnd_ef (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) : l ^ 2 * (0 + 24 * l ^ 2 * N + 2) ≤ 25 * l ^ 4 * N := by
  have h1 : 2 * l ^ 2 ≤ l ^ 4 * N := by
    have : 4 ≤ l ^ 2 := by nlinarith
    have : l ^ 4 = l ^ 2 * l ^ 2 := by ring
    nlinarith
  nlinarith
lemma bnd_efmf (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) : 25 * l ^ 4 * N ≤ l * N * (2 ^ 20 * l ^ 8 * N ^ 8) := by
  have h := bnd_base l N hl hN 3 0 (by norm_num) (by norm_num)
  simp only [pow_zero, mul_one] at h
  have hlN : 0 ≤ l * N := by positivity
  have h0 : 0 ≤ l ^ 8 * N ^ 8 := by positivity
  have : 25 * l ^ 3 ≤ 2 ^ 20 * l ^ 8 * N ^ 8 := by linarith
  calc 25 * l ^ 4 * N = (l * N) * (25 * l ^ 3) := by ring
    _ ≤ (l * N) * (2 ^ 20 * l ^ 8 * N ^ 8) := mul_le_mul_of_nonneg_left this hlN
lemma bnd_ep (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) : 2 + 75 * l ^ 5 * N ^ 2 ≤ 76 * l ^ 5 * N ^ 2 := by
  have h1 : (1 : ℝ) ≤ l ^ 5 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ (by linarith)
  nlinarith
lemma bnd_eD (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) :
    l ^ 2 * (76 * l ^ 5 * N ^ 2 + 24 * l ^ 4 * N ^ 2 + 2) ≤ 102 * l ^ 7 * N ^ 2 := by
  have h1 : (1 : ℝ) ≤ l ^ 5 * N ^ 2 := by
    have h1 : (1 : ℝ) ≤ l ^ 5 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have h2 : l ^ 4 * N ^ 2 ≤ l ^ 5 * N ^ 2 := by
    have : l ^ 4 ≤ l ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (0 : ℝ) ≤ N ^ 2 := by positivity
    nlinarith
  have h3 : 0 ≤ l ^ 2 := by positivity
  have : 76 * l ^ 5 * N ^ 2 + 24 * l ^ 4 * N ^ 2 + 2 ≤ 102 * (l ^ 5 * N ^ 2) := by nlinarith
  calc l ^ 2 * (76 * l ^ 5 * N ^ 2 + 24 * l ^ 4 * N ^ 2 + 2) ≤ l ^ 2 * (102 * (l ^ 5 * N ^ 2)) :=
        mul_le_mul_of_nonneg_left this h3
    _ = 102 * l ^ 7 * N ^ 2 := by ring
lemma bnd_final (l N : ℝ) (hl : 2 ≤ l) (hN : 2 ≤ N) :
    102 * l ^ 7 * N ^ 2 < l * (2 ^ 20 * l ^ 8 * N ^ 8) / 2 := by
  have hb1 : (1 : ℝ) ≤ l ^ 2 := one_le_pow₀ (by linarith)
  have hb2 : (1 : ℝ) ≤ N ^ 6 := one_le_pow₀ (by linarith)
  have hb3 : (1 : ℝ) ≤ l ^ 2 * N ^ 6 := by nlinarith
  have : 102 < 2 ^ 19 * (l ^ 2 * N ^ 6) := by nlinarith
  have h' : 102 * (l ^ 7 * N ^ 2) < 2 ^ 19 * (l ^ 2 * N ^ 6) * (l ^ 7 * N ^ 2) :=
    mul_lt_mul_of_pos_right this (by positivity)
  calc 102 * l ^ 7 * N ^ 2 = 102 * (l ^ 7 * N ^ 2) := by ring
    _ < _ := h'
    _ = l * (2 ^ 20 * l ^ 8 * N ^ 8) / 2 := by ring

lemma toC_conj (c : Fx) : toC (c.1, -c.2) = (starRingEnd ℂ) (toC c) := by
  apply Complex.ext <;> simp [toC]

/-- Accuracy of the computed primitive root. -/
lemma omega_err (S k : ℕ) (hS : 4 ≤ S) (hk : 1 ≤ k) :
    ‖toC (halfAngle S (k - 1)) - S * Complex.exp (2 * Real.pi * I / (2 ^ k : ℕ))‖ ≤ 9 + 5 * 2 ^ k := by
  have hθ : 2 * Real.pi * I / ((2 ^ k : ℕ) : ℂ) = ((Real.pi / 2 ^ (k - 1) : ℝ) : ℂ) * I := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : (toC (halfAngle S (k - 1)) - S * (↑(Real.cos (Real.pi / 2 ^ (k - 1))) +
      ↑(Real.sin (Real.pi / 2 ^ (k - 1))) * I)).re =
      ((halfAngle S (k - 1)).1 : ℝ) - S * Real.cos (Real.pi / 2 ^ (k - 1)) := by
    simp only [toC, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im]; ring
  have him : (toC (halfAngle S (k - 1)) - S * (↑(Real.cos (Real.pi / 2 ^ (k - 1))) +
      ↑(Real.sin (Real.pi / 2 ^ (k - 1))) * I)).im =
      ((halfAngle S (k - 1)).2 : ℝ) - S * Real.sin (Real.pi / 2 ^ (k - 1)) := by
    simp only [toC, Complex.sub_im, Complex.mul_re, Complex.add_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im]; ring
  rw [hre, him]
  have hc := half_cos_err S hS (k - 1)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
  · rw [h0]
    rw [h0] at hc
    simp only [halfAngle, pow_zero, div_one, Real.sin_pi, mul_zero, sub_zero, Int.cast_zero,
      abs_zero, add_zero] at hc ⊢
    linarith
  · obtain ⟨s, hs⟩ : ∃ s, k - 1 = s + 1 := ⟨k - 2, by omega⟩
    have hsn := half_sin_err S hS s
    rw [hs]; rw [hs] at hc
    have : (5 : ℝ) * 2 ^ s ≤ 5 * 2 ^ k := by
      have : (2 : ℝ) ^ s ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith

theorem congPipeline_correct (n p : ℕ) (as bs : List ℤ) (hp : 1 ≤ p) (has : as.Nodup)
    (hbs : bs.Nodup) (han : as.length ≤ n) (hbn : bs.length ≤ n) (r : ℕ) (hr : r < p) :
    congPipeline n p as bs r =
      (RecoveryStorage3SUM.Adaptive.congCount as.toFinset bs.toFinset p r : ℤ) := by
  set k := order p with hk
  set L := 2 ^ k with hL
  set S := scale L n with hSdef
  set W := tw S (halfAngle S (k - 1)) with hW
  set xa : ℕ → Fx := fun i => if i < p then (hist p as i * S, 0) else (0, 0) with hxa
  set xb : ℕ → Fx := fun i => if i < p then (hist p bs i * S, 0) else (0, 0) with hxb
  set fa := fft S k W xa with hfa
  set fb := fft S k W xb with hfb
  set fc : ℕ → Fx := fun i => let c := fmul S (fa i) (fb i); (c.1, -c.2) with hfc
  set D := fft S k W fc with hD
  set cc : ℕ → ℤ := fun u => ((D u).1 + (L * S / 2 : ℕ)) / ((L * S : ℕ) : ℤ) with hcc
  have hpipe : congPipeline n p as bs r = cc r + cc (r + p) := rfl
  clear_value cc D fc fb fa xb xa W S L k
  -- basic facts
  have h2pL : 2 * p ≤ L := by rw [hL, hk]; exact Nat.le_pow_clog (by norm_num) _
  have hL2 : 2 ≤ L := by omega
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [hL, this] at hL2; norm_num at hL2
  set N := n + 2 with hN
  have hlr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hnr : (2 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hSr : (S : ℝ) = 2 ^ 20 * (L : ℝ) ^ 8 * (N : ℝ) ^ 8 := by
    rw [hSdef, scale, hN]; push_cast; ring
  have hSpos : 0 < S := by rw [hSdef, scale]; positivity
  have hS4 : 4 ≤ S := by
    have : (4 : ℝ) ≤ S := by rw [hSr]; exact bnd_S4 _ _ hlr hnr
    exact_mod_cast this
  have hSrpos : (0 : ℝ) < S := by exact_mod_cast hSpos
  -- the root of unity
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / (L : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L (by omega)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hζL : ζ ^ (2 ^ k) = 1 := by rw [← hL]; exact hζ.pow_eq_one
  have hζH : 1 ≤ k → ζ ^ (2 ^ (k - 1)) = -1 := by
    intro _
    have hsq : ζ ^ (2 ^ (k - 1)) * ζ ^ (2 ^ (k - 1)) = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]; exact hζL
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exfalso
      have := (hζ.pow_eq_one_iff_dvd _).mp h
      have hpos : 0 < 2 ^ (k - 1) := by positivity
      have hlt : 2 ^ (k - 1) < L := by
        rw [hL]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact absurd (Nat.le_of_dvd hpos this) (by omega)
    · exact h
  have hΩ : ∀ m, ‖ζ ^ m‖ = 1 := fun m => by rw [norm_pow, hζn, one_pow]
  -- twiddle errors
  have heω := omega_err S k hS4 hk1
  rw [← hL] at heω
  have hLc : ((2 ^ k : ℕ) : ℝ) = (L : ℝ) := by rw [hL]
  have heω' : ‖toC (halfAngle S (k - 1)) - S * ζ‖ ≤ 10 * L := by
    have : (9 : ℝ) + 5 * 2 ^ k ≤ 10 * L := by
      rw [show ((2 : ℝ) ^ k) = (L : ℝ) by rw [hL]; push_cast; ring]; linarith
    exact le_trans heω this
  have hMx : 2 * (L : ℝ) * (10 * L) ≤ S := by rw [hSr]; exact bnd_mx _ _ hlr hnr
  have htw := tw_err S hSpos (halfAngle S (k - 1)) ζ hζn (10 * L) (by positivity) heω' L hMx
  set η : ℝ := 24 * (L : ℝ) ^ 2 with hη
  have hWη : ∀ m < 2 ^ k, ‖toC (W m) - S * ζ ^ m‖ ≤ η := by
    intro m hm
    rw [hW]
    have := htw m (by rw [hL]; omega)
    have hmL : (m : ℝ) ≤ L := by exact_mod_cast (show m ≤ L by rw [hL]; omega)
    refine le_trans this ?_
    rw [hη]; exact bnd_tw _ _ hlr hmL (by positivity)
  have hηS : η ≤ S := by rw [hη, hSr]; exact bnd_eta _ _ hlr hnr
  have hη0 : 0 ≤ η := by positivity
  have h4k : (4 : ℝ) ^ k = (L : ℝ) ^ 2 := by
    rw [hL]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2k : (2 : ℝ) ^ k = (L : ℝ) := by rw [hL]; push_cast; ring
  -- forward transforms
  have hhist : ∀ (xs : List ℤ), xs.length ≤ n → ∀ i, (hist p xs i : ℝ) ≤ N ∧ 0 ≤ (hist p xs i : ℝ) := by
    intro xs hxs i
    unfold hist
    push_cast
    refine ⟨?_, by positivity⟩
    have : (xs.filter fun a => RecoveryStorage3SUM.Adaptive.residue p a = i).length ≤ N := by
      have := List.length_filter_le (fun a => decide (RecoveryStorage3SUM.Adaptive.residue p a = i)) xs
      omega
    exact_mod_cast this
  have hxin : ∀ (xs : List ℤ), xs.length ≤ n → ∀ i,
      ‖toC (if i < p then (hist p xs i * S, 0) else (0, 0))‖ ≤ N * S := by
    intro xs hxs i
    split_ifs
    · have h := hhist xs hxs i
      have : toC (hist p xs i * (S : ℤ), 0) = (((hist p xs i : ℝ) * S : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [toC]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.2 hSrpos.le)]
      exact mul_le_mul_of_nonneg_right h.1 hSrpos.le
    · have : toC ((0 : ℤ), (0 : ℤ)) = 0 := by apply Complex.ext <;> simp [toC]
      rw [this, norm_zero]; positivity
  set Ef : ℝ := 25 * (L : ℝ) ^ 4 * N with hEf
  set Mf : ℝ := L * N * S with hMf
  have fwd : ∀ (xs : List ℤ), xs.length ≤ n → ∀ i < 2 ^ k,
      ‖toC (fft S k W (fun i => if i < p then (hist p xs i * S, 0) else (0, 0)) i) -
        fftAuxC k (fun m => ζ ^ m) (fun i => toC (if i < p then (hist p xs i * S, 0) else (0, 0))) k i‖
        ≤ Ef ∧
      ‖fftAuxC k (fun m => ζ ^ m) (fun i => toC (if i < p then (hist p xs i * S, 0) else (0, 0))) k i‖
        ≤ Mf := by
    intro xs hxs i hi
    have := fft_err S k hSpos W (fun m => ζ ^ m) (fun i => if i < p then (hist p xs i * S, 0) else (0, 0))
      (fun i => toC (if i < p then (hist p xs i * S, 0) else (0, 0))) 0 (N * S) η le_rfl hηS hη0
      (by positivity) hΩ hWη (fun i _ => by simp) (fun i _ => hxin xs hxs i) k le_rfl i hi
    refine ⟨le_trans this.1 ?_, le_trans this.2 ?_⟩
    · rw [h4k, show η * (N * S) / S = η * N by field_simp, hEf, hη]
      exact bnd_ef _ _ hlr hnr
    · rw [h2k, hMf]; ring_nf; exact le_refl _
  set Fa := fftAuxC k (fun m => ζ ^ m) (fun i => toC (xa i)) k with hFa
  set Fb := fftAuxC k (fun m => ζ ^ m) (fun i => toC (xb i)) k with hFb
  clear_value Fa Fb
  have fwa : ∀ i < 2 ^ k, ‖toC (fa i) - Fa i‖ ≤ Ef ∧ ‖Fa i‖ ≤ Mf := by
    intro i hi; rw [hfa, hFa, hxa]; exact fwd as han i hi
  have fwb : ∀ i < 2 ^ k, ‖toC (fb i) - Fb i‖ ≤ Ef ∧ ‖Fb i‖ ≤ Mf := by
    intro i hi; rw [hfb, hFb, hxb]; exact fwd bs hbn i hi
  -- product
  set P : ℕ → ℂ := fun i => (starRingEnd ℂ) (Fa i * Fb i / (S : ℂ)) with hP
  clear_value P
  have hEfMf : Ef ≤ Mf := by
    rw [hEf, hMf, hSr]; exact bnd_efmf _ _ hlr hnr
  set Ep : ℝ := 76 * (L : ℝ) ^ 5 * N ^ 2 with hEp
  set Mp : ℝ := (L : ℝ) ^ 2 * N ^ 2 * S with hMp
  have prod : ∀ i < 2 ^ k, ‖toC (fc i) - P i‖ ≤ Ep ∧ ‖P i‖ ≤ Mp := by
    intro i hi
    obtain ⟨ea, ma⟩ := fwa i hi
    obtain ⟨eb, mb⟩ := fwb i hi
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
    constructor
    · have h1 : toC (fc i) - P i = (starRingEnd ℂ) (toC (fmul S (fa i) (fb i)) - Fa i * Fb i / S) := by
        rw [hfc]; simp only; rw [toC_conj, hP]; simp only [map_sub]
      rw [h1, Complex.norm_conj]
      have f1 := fmul_err S hSpos (fa i) (fb i)
      have hb : ‖toC (fb i)‖ ≤ Mf + Ef := by
        calc ‖toC (fb i)‖ = ‖(toC (fb i) - Fb i) + Fb i‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ _ := by linarith
      have key : toC (fmul S (fa i) (fb i)) - Fa i * Fb i / S =
          (toC (fmul S (fa i) (fb i)) - toC (fa i) * toC (fb i) / S) +
          ((toC (fa i) - Fa i) * toC (fb i) + Fa i * (toC (fb i) - Fb i)) / S := by
        field_simp; ring
      rw [key]
      have n2 : ‖((toC (fa i) - Fa i) * toC (fb i) + Fa i * (toC (fb i) - Fb i)) / (S : ℂ)‖ ≤
          (Ef * (Mf + Ef) + Mf * Ef) / S := by
        rw [norm_div, Complex.norm_natCast]
        apply div_le_div_of_nonneg_right _ hSrpos.le
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul]
        have hE0 : 0 ≤ Ef := by positivity
        gcongr
      have n3 : (Ef * (Mf + Ef) + Mf * Ef) / S ≤ 75 * (L : ℝ) ^ 5 * N ^ 2 := by
        rw [div_le_iff₀ hSrpos]
        have hE0 : 0 ≤ Ef := by positivity
        have : Ef * (Mf + Ef) + Mf * Ef ≤ 3 * Ef * Mf := by nlinarith
        refine le_trans this (le_of_eq ?_)
        rw [hEf, hMf]; ring
      calc _ ≤ ‖toC (fmul S (fa i) (fb i)) - toC (fa i) * toC (fb i) / S‖ +
            ‖((toC (fa i) - Fa i) * toC (fb i) + Fa i * (toC (fb i) - Fb i)) / (S : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ 2 + 75 * (L : ℝ) ^ 5 * N ^ 2 := by linarith
        _ ≤ Ep := by rw [hEp]; exact bnd_ep _ _ hlr hnr
    · rw [hP]; simp only
      rw [Complex.norm_conj, norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ hSrpos]
      have : ‖Fa i‖ * ‖Fb i‖ ≤ Mf * Mf := mul_le_mul ma mb (norm_nonneg _) (by positivity)
      refine le_trans this (le_of_eq ?_)
      rw [hMf, hMp]; ring
  -- third transform
  set DC := fftAuxC k (fun m => ζ ^ m) P k with hDC
  clear_value DC
  set ED : ℝ := 102 * (L : ℝ) ^ 7 * N ^ 2 with hED
  have third : ∀ u < 2 ^ k, ‖toC (D u) - DC u‖ ≤ ED := by
    intro u hu
    rw [hD, hDC]
    have := fft_err S k hSpos W (fun m => ζ ^ m) fc P Ep Mp η (by positivity) hηS hη0
      (by positivity) hΩ hWη (fun i hi => (prod i hi).1) (fun i hi => (prod i hi).2) k le_rfl u hu
    refine le_trans this.1 ?_
    rw [h4k, show η * Mp / S = 24 * (L : ℝ) ^ 4 * N ^ 2 by rw [hη, hMp]; field_simp, hEp, hED]
    exact bnd_eD _ _ hlr hnr
  -- exact value of the third transform
  set ha : ℕ → ℤ := fun t => if t < p then hist p as t else 0 with hha
  set hb : ℕ → ℤ := fun t => if t < p then hist p bs t else 0 with hhb
  set cv : ℕ → ℤ := fun u => ∑ t ∈ range L, ∑ t' ∈ range L,
    if t + t' = u then ha t * hb t' else 0 with hcv
  clear_value cv
  have exact : ∀ u < L, DC u = ((L : ℂ) * S * (cv u : ℂ)) := by
    intro u hu
    rw [hDC, fftC_eq k ζ hζL hζH P u (by rw [← hL]; exact hu)]
    have hFa' : ∀ j < L, Fa j = ∑ t ∈ range L, (((if t < p then (hist p as t : ℝ) * S else 0) : ℝ) : ℂ) *
        ζ ^ (j * t) := by
      intro j hj
      rw [hFa, fftC_eq k ζ hζL hζH _ j (by rw [← hL]; exact hj), ← hL]
      apply Finset.sum_congr rfl; intro t _
      congr 1
      rw [hxa]; simp only
      split_ifs <;> apply Complex.ext <;> simp [toC]
    have hFb' : ∀ j < L, Fb j = ∑ t ∈ range L, (((if t < p then (hist p bs t : ℝ) * S else 0) : ℝ) : ℂ) *
        ζ ^ (j * t) := by
      intro j hj
      rw [hFb, fftC_eq k ζ hζL hζH _ j (by rw [← hL]; exact hj), ← hL]
      apply Finset.sum_congr rfl; intro t _
      congr 1
      rw [hxb]; simp only
      split_ifs <;> apply Complex.ext <;> simp [toC]
    have hci := conv_identity L p (by omega) ζ hζ h2pL
      (fun t => if t < p then (hist p as t : ℝ) * S else 0)
      (fun t => if t < p then (hist p bs t : ℝ) * S else 0)
      (fun t ht => by simp [show ¬ t < p by omega]) (fun t ht => by simp [show ¬ t < p by omega]) u hu
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
    rw [← hL]
    have step1 : ∑ x ∈ range L, P x * ζ ^ (u * x) =
        (∑ j ∈ range L, (starRingEnd ℂ) ((∑ t ∈ range L,
          (((if t < p then (hist p as t : ℝ) * S else 0) : ℝ) : ℂ) * ζ ^ (j * t)) *
          (∑ t ∈ range L, (((if t < p then (hist p bs t : ℝ) * S else 0) : ℝ) : ℂ) * ζ ^ (j * t))) *
          ζ ^ (u * j)) / S := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j hj
      have hjL := Finset.mem_range.mp hj
      rw [hP]; simp only
      rw [map_div₀, Complex.conj_natCast, hFa' j hjL, hFb' j hjL, div_mul_eq_mul_div]
    rw [step1, hci, hcv]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro t' _
    rw [hha, hhb]; simp only
    split_ifs <;> push_cast <;> field_simp <;> ring
  -- rounding
  have round : ∀ u < L, cc u = cv u := by
    intro u hu
    have h1 := third u (by rw [← hL]; exact hu)
    rw [exact u hu] at h1
    have h2 : |((D u).1 : ℝ) - L * S * cv u| ≤ ED := by
      refine le_trans (le_of_eq ?_) (le_trans (Complex.abs_re_le_norm _) h1)
      congr 1
      simp only [Complex.sub_re, toC_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_re, Complex.intCast_im]
      ring
    have hED : ED < L * S / 2 := by rw [hED, hSr]; exact bnd_final _ _ hlr hnr
    have hLS : (L * S / 2 : ℕ) * 2 = L * S := by
      have : 2 ∣ L * S := Dvd.dvd.mul_right (by rw [hL]; exact dvd_pow_self 2 (by omega)) _
      exact Nat.div_mul_cancel this
    have hLSr : (((L * S / 2 : ℕ) : ℤ) : ℝ) = (L : ℝ) * S / 2 := by
      have : (((L * S / 2 : ℕ) : ℝ)) * 2 = (L : ℝ) * S := by exact_mod_cast hLS
      rw [Int.cast_natCast]; linarith
    rw [abs_le] at h2
    have hpos : (0 : ℤ) < ((L * S : ℕ) : ℤ) := by positivity
    rw [hcc]; simp only
    rw [Int.ediv_eq_iff_of_pos hpos]
    constructor
    · have : (cv u : ℝ) * ((L * S : ℕ) : ℝ) ≤ ((D u).1 : ℝ) + (((L * S / 2 : ℕ) : ℤ) : ℝ) := by
        rw [hLSr]; push_cast; linarith
      exact_mod_cast this
    · have : ((D u).1 : ℝ) + (((L * S / 2 : ℕ) : ℤ) : ℝ) < (cv u : ℝ) * ((L * S : ℕ) : ℝ) + ((L * S : ℕ) : ℝ) := by
        rw [hLSr]; push_cast; linarith
      exact_mod_cast this
  rw [hpipe, round r (by omega), round (r + p) (by omega)]
  rw [hcv]; simp only; rw [hha, hhb]
  exact fold_count p L hp h2pL as bs has hbs r hr

end RS3_W1

theorem solution (n p : ℕ) (as bs : List ℤ) (hp : 1 ≤ p) (has : as.Nodup)
    (hbs : bs.Nodup) (han : as.length ≤ n) (hbn : bs.length ≤ n) (r : ℕ) (hr : r < p) :
    RecoveryStorage3SUM.FFT.congPipeline n p as bs r =
      (RecoveryStorage3SUM.Adaptive.congCount as.toFinset bs.toFinset p r : ℤ) :=
  RS3_W1.congPipeline_correct n p as bs hp has hbs han hbn r hr
