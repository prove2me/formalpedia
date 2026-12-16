-- Prove2me | solution 1 for Helfgott.numerics_book_asymp_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T08:26:16.357774+00:00
-- url     : https://prove2.me/submissions/68036260-d46b-406b-abd0-ddc15ef517ce

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Theorems.hex_1f.hex_e1.Thm_TaoFivePrimes_euler_mascheroni_exp_bound

open Real Set Finset
open scoped BigOperators
open Helfgott

namespace Helfgott

def NumericsGoal (x : ℝ) : Prop :=
  ∃ r₂ : ℕ, 150000 < r₂ ∧ (20000 * (r₂ : ℝ)) ^ 2 ≤ x / 784 ∧
    2 * (r₂ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ) ∧ (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6 ∧
    2.16e20 * r₂ ≤ 670 * (x / 49) ∧ cLbook (r₂ - 1) ≤ Dxbook x ∧ Mexprbook x r₂ ≤ 1.007

end Helfgott

open Real Set Finset
open scoped BigOperators
open Helfgott

-- SecondNumerics

theorem exp_six_tenths_le : rexp 0.6 ≤ 1.8223 := by
  have h := Real.exp_bound' (x := 0.6) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_fifteen_six_le : rexp 15.6 ≤ 6e6 := by
  have h1 : rexp 15.6 = rexp 1 ^ 15 * rexp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have h15 : rexp 1 ^ 15 ≤ 2.7182818286 ^ 15 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 15
  rw [h1]
  calc rexp 1 ^ 15 * rexp 0.6 ≤ 2.7182818286 ^ 15 * 1.8223 :=
        mul_le_mul h15 exp_six_tenths_le (Real.exp_pos _).le (by positivity)
    _ ≤ 6e6 := by norm_num

/-- `log T ≥ 15.6` for `T ≥ 6·10⁶`. -/
theorem fifteen_six_le_log {T : ℝ} (hT : 6e6 ≤ T) : 15.6 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_fifteen_six_le.trans hT

theorem log_fifteen_six_le : Real.log 15.6 ≤ 2.75 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : rexp 2.75 = rexp 1 ^ 2 * rexp 0.75 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have h2 : (2.7182818283 : ℝ) ^ 2 ≤ rexp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
  have h3 := Real.sum_le_exp_of_nonneg (x := 0.75) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  rw [h1]
  nlinarith [Real.exp_pos 0.75]

/-- `exp(s/2) ≥ exp(s₀/2)(1 + d/2 + d²/8)` for `d = s - s₀ ≥ 0`. -/
theorem exp_half_ge {s s₀ : ℝ} (h : s₀ ≤ s) :
    rexp (s₀ / 2) * (1 + (s - s₀) / 2 + (s - s₀) ^ 2 / 8) ≤ rexp (s / 2) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := (s - s₀) / 2) (by linarith)
  have e : rexp (s / 2) = rexp (s₀ / 2) * rexp ((s - s₀) / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) h1) (Real.exp_pos _).le

/-- `√L ≥ √15.6 (1 + d/2 + d²/8)` with `d = log L - log 15.6`, for `L ≥ 15.6`. -/
theorem sqrt_ge_of_log {L : ℝ} (hL : 15.6 ≤ L) :
    √15.6 * (1 + (Real.log L - Real.log 15.6) / 2 + (Real.log L - Real.log 15.6) ^ 2 / 8) ≤ √L := by
  have hL0 : 0 < L := by linarith
  have h := exp_half_ge (Real.log_le_log (by norm_num) hL)
  have e1 : ∀ z : ℝ, 0 < z → rexp (Real.log z / 2) = √z := fun z hz => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]; ring_nf
  rwa [e1 _ hL0, e1 _ (by norm_num)] at h

theorem sqrt_fifteen_six_ge : (3.9496 : ℝ) ≤ √15.6 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- `e^γ' ≤ 1.7882` for the literal `γ'` used by the book normalisation. -/
theorem exp_gamma_le_sharp : rexp Real.eulerMascheroniConstant ≤ 1.7882 := by
  have h := TaoFivePrimes.euler_mascheroni_exp_bound
  change Real.exp Real.eulerMascheroniConstant ≤ 1.7882
  linarith
/-- Taylor polynomial of degree 6. -/
noncomputable def taylor6 (f : ℝ) : ℝ := 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720

/-- `exp(n + f) ≤ e₊ⁿ (T₆(f) + f⁷/4410)` for `0 ≤ f ≤ 1`. -/
theorem exp_le_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    rexp (n + f) ≤ 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) := by
  have h := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  have e : rexp (n + f) = rexp 1 ^ n * rexp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have he := Real.exp_one_lt_d9
  have hn : rexp 1 ^ n ≤ 2.7182818286 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he.le n
  have hf : rexp f ≤ taylor6 f + f ^ 7 / 4410 := by
    refine h.trans (le_of_eq ?_)
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (Real.exp_pos _).le (by positivity)

/-- `e₋ⁿ T₆(f) ≤ exp(n + f)` for `0 ≤ f`. -/
theorem exp_ge_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) :
    2.7182818283 ^ n * taylor6 f ≤ rexp (n + f) := by
  have h := Real.sum_le_exp_of_nonneg h0 7
  have e : rexp (n + f) = rexp 1 ^ n * rexp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have he := Real.exp_one_gt_d9
  have hn : 2.7182818283 ^ n ≤ rexp 1 ^ n := pow_le_pow_left₀ (by norm_num) he.le n
  have hf : taylor6 f ≤ rexp f := by
    refine le_trans (le_of_eq ?_) h
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (by unfold taylor6; positivity) (pow_nonneg (Real.exp_pos 1).le n)

/-- Numerical upper bound for a logarithm: `log z ≤ n + f` if `z ≤ e₋ⁿ T₆(f)`. -/
theorem log_le_num {z : ℝ} (n : ℕ) (f : ℝ) (hz : 0 < z) (h0 : 0 ≤ f)
    (h : z ≤ 2.7182818283 ^ n * taylor6 f) : Real.log z ≤ n + f := by
  rw [Real.log_le_iff_le_exp hz]; exact h.trans (exp_ge_aux n h0)

/-- Numerical lower bound for a logarithm: `n + f ≤ log z` if `e₊ⁿ (T₆(f) + f⁷/4410) ≤ z`. -/
theorem le_log_num {z : ℝ} (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (h : 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) ≤ z) : (n : ℝ) + f ≤ Real.log z := by
  have hz : 0 < z := lt_of_lt_of_le (by unfold taylor6; positivity) h
  rw [Real.le_log_iff_exp_le hz]; exact (exp_le_aux n h0 h1).trans h

-- GBound: R_nonneg

theorem R_nonneg {x t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ x ^ (1 / 3 : ℝ) / 3) : 0 ≤ Rbook x t := by
  unfold Rbook
  have h4 : 0 < Real.log (4 * t) := Real.log_pos (by linarith)
  have hb : 1 < 9 * x ^ (1 / 3 : ℝ) / (2.004 * t) := by
    rw [one_lt_div (by positivity)]; linarith
  have hl : 0 < Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have : 0 ≤ Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) :=
    Real.log_nonneg (by
      have := div_pos h4 (by positivity : (0:ℝ) < 2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))
      linarith)
  linarith

-- GMono

/-- If `Q' ≤ p Q` on `[s₁, s₂]`, then `s ↦ Q(s) e^{-ps}` is antitone there. -/
theorem antitoneOn_mul_exp_neg {Q Q' : ℝ → ℝ} {s₁ s₂ p : ℝ}
    (hd : ∀ s ∈ Icc s₁ s₂, HasDerivAt Q (Q' s) s) (hle : ∀ s ∈ Icc s₁ s₂, Q' s ≤ p * Q s) :
    AntitoneOn (fun s => Q s * rexp (-p * s)) (Icc s₁ s₂) := by
  have hD : ∀ s ∈ Icc s₁ s₂, HasDerivAt (fun s => Q s * rexp (-p * s))
      (Q' s * rexp (-p * s) + Q s * (rexp (-p * s) * (-p))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => -p * s) (-p) s := by
      simpa using (hasDerivAt_id s).const_mul (-p)
    exact (hd s hs).mul h1.exp
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hD s (interior_subset hs)).deriv]
  have := hle s (interior_subset hs)
  have he := (Real.exp_pos (-p * s)).le
  nlinarith [mul_nonneg (sub_nonneg.2 this) he]

/-- Composition with `log`: antitone on `[s₁, s₂]` gives antitone on `[e^{s₁}, e^{s₂}]`. -/
theorem antitoneOn_comp_log {f : ℝ → ℝ} {s₁ s₂ : ℝ} (h : AntitoneOn f (Icc s₁ s₂)) :
    AntitoneOn (fun r => f (Real.log r)) (Icc (rexp s₁) (rexp s₂)) := by
  intro a ha b hb hab
  have mem : ∀ c ∈ Icc (rexp s₁) (rexp s₂), Real.log c ∈ Icc s₁ s₂ := fun c hc =>
    ⟨by rw [← Real.log_exp s₁]; exact Real.log_le_log (exp_pos _) hc.1,
     by rw [← Real.log_exp s₂]; exact Real.log_le_log (lt_of_lt_of_le (exp_pos _) hc.1) hc.2⟩
  exact h (mem a ha) (mem b hb) (Real.log_le_log (lt_of_lt_of_le (exp_pos _) ha.1) hab)

/-! ## `Ϝ` in the variable `s = log r` -/

/-- `Ϝ(e^s) = e^γ log s + 2.50637/log s`. -/
noncomputable def Fs (s : ℝ) : ℝ :=
  rexp Real.eulerMascheroniConstant * Real.log s + 2.50637 / Real.log s

theorem Fr_eq_Fs (r : ℝ) : FrbookGamma r = Fs (Real.log r) := rfl

theorem one_half_le_exp_gamma : 1.5 ≤ rexp Real.eulerMascheroniConstant := by
  have h := Real.add_one_le_exp Real.eulerMascheroniConstant
  have hg := Real.one_half_lt_eulerMascheroniConstant
  linarith
theorem Fs_ge {s : ℝ} (hs : 1 < s) : 3.8 ≤ Fs s := by
  unfold Fs
  set t := Real.log s
  have ht : 0 < t := Real.log_pos hs
  have hc := one_half_le_exp_gamma
  have h1 : 3.8 * t ≤ 1.5 * t ^ 2 + 2.50637 := by nlinarith [sq_nonneg (t - 1.2667)]
  have h2 : (rexp Real.eulerMascheroniConstant * t + 2.50637 / t) * t =
      rexp Real.eulerMascheroniConstant * t ^ 2 + 2.50637 := by field_simp
  refine le_of_mul_le_mul_right ?_ ht
  rw [h2]; nlinarith

theorem Fs_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt Fs (rexp Real.eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2)) s := by
  have hs0 : s ≠ 0 := by linarith
  have hl : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  have h1 := Real.hasDerivAt_log hs0
  unfold Fs
  refine ((h1.const_mul (rexp Real.eulerMascheroniConstant)).add
    ((hasDerivAt_const s (2.50637 : ℝ)).div h1 hl)).congr_deriv ?_
  field_simp
  ring

theorem Fs_deriv_le {s : ℝ} (hs : 1 < s) :
    rexp Real.eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2) ≤ 1.7882 / s := by
  have hs0 : 0 < s := by linarith
  have : 0 ≤ 2.50637 / (s * Real.log s ^ 2) := by positivity
  have h := exp_gamma_le_sharp
  have : rexp Real.eulerMascheroniConstant / s ≤ 1.7882 / s := div_le_div_of_nonneg_right h hs0.le
  linarith

/-! ## `R_{x,2r}` in the variable `s = log r` -/

/-- `R_{x,2e^s} = 0.27125 log(1 + (log 8 + s)/(2(B - s))) + 0.41415`, `B = log(9x^{1/3}/4.008)`. -/
noncomputable def Rs (B s : ℝ) : ℝ :=
  0.27125 * Real.log (1 + (Real.log 8 + s) / (2 * (B - s))) + 0.41415

theorem R_eq_Rs {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Rbook x (2 * r) = Rs (Real.log (9 * x ^ (1 / 3 : ℝ) / 4.008)) (Real.log r) := by
  unfold Rbook Rs
  have hT : 0 < x ^ (1 / 3 : ℝ) := by positivity
  rw [show 4 * (2 * r) = 8 * r by ring, Real.log_mul (by norm_num) hr.ne',
    show 9 * x ^ (1 / 3 : ℝ) / (2.004 * (2 * r)) = 9 * x ^ (1 / 3 : ℝ) / 4.008 / r by
      field_simp; ring,
    Real.log_div (by positivity) hr.ne']

theorem Rs_ge {B s : ℝ} (hs : 0 ≤ Real.log 8 + s) (hB : s < B) : 0.41415 ≤ Rs B s := by
  unfold Rs
  have : 0 ≤ (Real.log 8 + s) / (2 * (B - s)) := div_nonneg hs (by linarith)
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (Real.log 8 + s) / (2 * (B - s)) by linarith)
  linarith

theorem Rs_hasDerivAt {B s : ℝ} (hs : 0 ≤ Real.log 8 + s) (hB : s < B) :
    HasDerivAt (Rs B) (0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8)))) s := by
  have hBs : B - s ≠ 0 := by linarith
  have hu := ((hasDerivAt_id s).const_add (Real.log 8)).div
    (((hasDerivAt_id s).const_sub B).const_mul 2) (by simp; exact hBs)
  have hpos : 0 < 1 + (Real.log 8 + s) / (2 * (B - s)) := by
    have : 0 ≤ (Real.log 8 + s) / (2 * (B - s)) := div_nonneg hs (by linarith)
    linarith
  have h2 : 2 * B - s + Real.log 8 ≠ 0 := by linarith
  unfold Rs
  refine ((((hu.const_add 1).log hpos.ne').const_mul 0.27125).add_const 0.41415).congr_deriv ?_
  simp only [id, Pi.div_apply]
  have h2Bs : 2 * (B - s) ≠ 0 := by linarith
  have h1u : 1 + (Real.log 8 + s) / (2 * (B - s)) =
      (2 * B - s + Real.log 8) / (2 * (B - s)) := by
    field_simp [h2Bs]
    ring
  have hnum : 1 * (2 * (B - s)) - (Real.log 8 + s) * (2 * -1) = 2 * (B + Real.log 8) := by ring
  rw [h1u, hnum]
  field_simp [h2Bs, hBs, h2]

theorem Rs_deriv_le {B s : ℝ} (hs : 0 ≤ Real.log 8 + s) (hB : s < B) :
    0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) ≤ 0.27125 / (B - s) := by
  have hBs : 0 < B - s := by linarith
  have h2 : 0 < 2 * B - s + Real.log 8 := by linarith
  rw [mul_div_assoc']
  rw [div_le_div_iff₀ (by positivity) hBs]
  have : (B + Real.log 8) * (B - s) ≤ (B - s) * (2 * B - s + Real.log 8) := by nlinarith
  nlinarith

/-! ## Numerical facts -/

theorem exp_six_le : rexp 6 ≤ 670 := by
  have h := Real.exp_one_lt_d9
  have e : rexp 6 = rexp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc rexp 1 ^ 6 ≤ 2.7182818286 ^ 6 := by gcongr
    _ ≤ 670 := by norm_num

theorem exp_two_point_five_le : rexp 2.5 ≤ 13.4 := by
  have h := Real.exp_one_lt_d9
  have hh : rexp 0.5 ≤ 1.65 := by
    have e : rexp 0.5 ^ 2 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 0.5]
  have e : rexp 2.5 = rexp 1 ^ 2 * rexp 0.5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  calc rexp 1 ^ 2 * rexp 0.5 ≤ 2.7182818286 ^ 2 * 1.65 := by gcongr
    _ ≤ 13.4 := by norm_num

/-! ## The three pieces of `g_x(r)` -/

/-- The main term `(R_{x,2r} log 2r + 0.8764) √Ϝ(r)` as a function of `s = log r`. -/
noncomputable def QA (B s : ℝ) : ℝ := (Rs B s * (Real.log 2 + s) + 0.8764) * √(Fs s)

theorem QA_antitoneOn {B : ℝ} (hB : 8.5 ≤ B) :
    AntitoneOn (fun s => QA B s * rexp (-(1 / 2) * s)) (Icc 6 (B - 2.5)) := by
  have hl2 : 0.69 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine antitoneOn_mul_exp_neg (Q' := fun s =>
      (0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) * (Real.log 2 + s) +
        Rs B s) * √(Fs s) + (Rs B s * (Real.log 2 + s) + 0.8764) *
        ((rexp Real.eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2)) / (2 * √(Fs s))))
    (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨hs1, hs2⟩ := hs
    have hsB : s < B := by linarith
    have hF := Fs_ge (show (1:ℝ) < s by linarith)
    have hRd := Rs_hasDerivAt (B := B) (s := s) (by linarith) hsB
    have hFd := (Fs_hasDerivAt (show (1:ℝ) < s by linarith)).sqrt (by linarith)
    have hlin : HasDerivAt (fun s => Real.log 2 + s) 1 s := (hasDerivAt_id s).const_add _
    unfold QA
    exact (((hRd.mul hlin).add_const 0.8764).mul hFd).congr_deriv (by simp only [Pi.mul_apply]; ring)
  · obtain ⟨hs1, hs2⟩ := hs
    simp only [QA]
    have hsB : s < B := by linarith
    have hBs : 2.5 ≤ B - s := by linarith
    have hF := Fs_ge (show (1:ℝ) < s by linarith)
    have ha : 0 < √(Fs s) := Real.sqrt_pos.2 (by linarith)
    have ha2 : √(Fs s) ^ 2 = Fs s := Real.sq_sqrt (by linarith)
    have hR := Rs_ge (B := B) (s := s) (by linarith) hsB
    have hRd := Rs_deriv_le (B := B) (s := s) (by linarith) hsB
    have hRd' : 0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) ≤ 0.1085 := by
      refine hRd.trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hFd := Fs_deriv_le (show (1:ℝ) < s by linarith)
    set D := rexp Real.eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2) with hD
    have hD' : D ≤ 0.29804 := by
      refine hFd.trans ?_; rw [div_le_iff₀ (by linarith)]; nlinarith
    -- `D/(2√Ϝ) ≤ 0.0393 √Ϝ`
    have hq : D / (2 * √(Fs s)) ≤ 0.0393 * √(Fs s) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    set L := Real.log 2 + s
    have hL : 6.69 ≤ L := by simp only [L]; linarith
    set N := Rs B s * L + 0.8764
    have hN : 0 ≤ N := by positivity
    set a := √(Fs s)
    have hRL : 0 ≤ 0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) := by
      have : 0 < 2 * B - s + Real.log 8 := by linarith
      positivity
    have t1 : (0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) * L + Rs B s) * a
        ≤ (0.1085 * L + Rs B s) * a := by gcongr
    have t2 : N * (D / (2 * a)) ≤ N * (0.0393 * a) := mul_le_mul_of_nonneg_left hq hN
    -- `0.1085 L + Rbook + 0.0393 N ≤ N/2`
    have key : 0.1085 * L + Rs B s + 0.0393 * N ≤ 1 / 2 * N := by
      simp only [N]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right key ha.le]

/-- The `L_{2r}` term `Ϝ(r)(13/4 log 2r + 7.82) + 13.66 log 2r + 37.55` in `s = log r`. -/
noncomputable def QC (s : ℝ) : ℝ :=
  Fs s * (13 / 4 * (Real.log 2 + s) + 7.82) + 13.66 * (Real.log 2 + s) + 37.55

theorem QC_antitoneOn (S₂ : ℝ) : AntitoneOn (fun s => QC s * rexp (-1 * s)) (Icc 6 S₂) := by
  have hl2 : 0.69 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  refine antitoneOn_mul_exp_neg (Q' := fun s =>
      (rexp Real.eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2)) *
        (13 / 4 * (Real.log 2 + s) + 7.82) + Fs s * (13 / 4 * 1) + 13.66 * 1)
    (fun s hs => ?_) (fun s hs => ?_)
  · have hs1 : (1 : ℝ) < s := by linarith [hs.1]
    have hlin : HasDerivAt (fun s => Real.log 2 + s) 1 s := (hasDerivAt_id s).const_add _
    unfold QC
    exact ((((Fs_hasDerivAt hs1).mul ((hlin.const_mul (13 / 4)).add_const 7.82)).add
      (hlin.const_mul 13.66)).add_const 37.55).congr_deriv
      (by ring)
  · have hs1 : 6 ≤ s := hs.1
    simp only [QC]
    have hF := Fs_ge (show (1:ℝ) < s by linarith)
    have hD := Fs_deriv_le (show (1:ℝ) < s by linarith)
    set D := rexp Real.eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2)
    have hD' : D ≤ 0.29804 := by
      refine hD.trans ?_; rw [div_le_iff₀ (by linarith)]; nlinarith
    set M := 13 / 4 * (Real.log 2 + s) + 7.82
    have hM : 29 ≤ M := by simp only [M]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hD' (by linarith : (0:ℝ) ≤ M),
      mul_le_mul_of_nonneg_right hF (by linarith : (0:ℝ) ≤ M - 13 / 4)]

theorem exp_nine_le : rexp 9 ≤ 8200 := by
  have h := Real.exp_one_lt_d9
  have e : rexp 9 = rexp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc rexp 1 ^ 9 ≤ 2.7182818286 ^ 9 := by gcongr
    _ ≤ 8200 := by norm_num

/-- `g_x(r)` split into the three pieces, in the variable `s = log r`. -/
theorem gx_eq {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    gxbook x r = QA (Real.log (9 * x ^ (1 / 3 : ℝ) / 4.008)) (Real.log r) *
        rexp (-(1 / 2) * Real.log r) / √2 + 2.511 / √(2 * r) +
      QC (Real.log r) * rexp (-1 * Real.log r) + 3.8 * x ^ (-1 / 6 : ℝ) := by
  have e1 : rexp (-(1 / 2) * Real.log r) = (√r)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ← Real.exp_neg]; ring_nf
  have e2 : rexp (-1 * Real.log r) = r⁻¹ := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hr]
  unfold gxbook QA QC Lgbook
  rw [e1, e2, R_eq_Rs hx hr, Fr_eq_Fs, show 2 * r / 2 = r by ring, Fr_eq_Fs,
    Real.log_mul (by norm_num) hr.ne', Real.sqrt_mul (by norm_num)]
  field_simp

/-- `T = x^{1/3}`: `T³ = x`, `x^{2/3} = T²`, `x^{5/6} = T²√T`, and `T ≥ 6·10⁶` for `x ≥ 2.16·10²⁰`. -/
theorem cube_root_facts {x : ℝ} (hx : 2.16e20 ≤ x) :
    6e6 ≤ x ^ (1 / 3 : ℝ) ∧ (x ^ (1 / 3 : ℝ)) ^ 3 = x ∧ x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 ∧
      x ^ (5 / 6 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 * √(x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have h3 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  refine ⟨?_, h3, ?_, ?_⟩
  · have : (6e6 : ℝ) = ((6e6 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0,
      ← Real.rpow_add' hx0 (by norm_num)]
    norm_num

/-- **[H, Lemma 11.2.4] for a single scale** (our `g_x`): `r ↦ g_x(r)` is non-increasing on
`[670, x^{1/3}/6]`. -/
theorem gx_antitoneOn {x : ℝ} (hx : 2.16e20 ≤ x) : AntitoneOn (gxbook x) (Icc 670 (x ^ (1 / 3 : ℝ) / 6)) := by
  obtain ⟨hT, -, -, -⟩ := cube_root_facts hx
  have hx0 : 0 < x := by linarith
  obtain ⟨T, hTdef⟩ : ∃ T, T = x ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hTdef] at hT ⊢
  obtain ⟨B, hBdef⟩ : ∃ B, B = Real.log (9 * T / 4.008) := ⟨_, rfl⟩
  have hB : 8.5 ≤ B := by
    rw [hBdef, Real.le_log_iff_exp_le (by positivity)]
    have : rexp 8.5 ≤ rexp 9 := Real.exp_le_exp.2 (by norm_num)
    have h9 : (8200 : ℝ) ≤ 9 * T / 4.008 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [exp_nine_le]
  have hsub : Icc 670 (T / 6) ⊆ Icc (rexp 6) (rexp (B - 2.5)) := by
    intro r hr
    refine ⟨exp_six_le.trans hr.1, hr.2.trans ?_⟩
    rw [Real.exp_sub, hBdef, Real.exp_log (by positivity), le_div_iff₀ (Real.exp_pos _)]
    have h1 : T / 6 * rexp 2.5 ≤ T / 6 * 13.4 := by gcongr; exact exp_two_point_five_le
    have h2 : T / 6 * 13.4 ≤ 9 * T / 4.008 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith
  have hA := (antitoneOn_comp_log (QA_antitoneOn hB)).mono hsub
  have hC := (antitoneOn_comp_log (QC_antitoneOn (B - 2.5))).mono hsub
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  rw [gx_eq hx0 ha0, gx_eq hx0 hb0, ← hTdef, ← hBdef]
  have h1 := hA ha hb hab
  have h2 := hC ha hb hab
  simp only at h1 h2
  have h3 : 2.511 / √(2 * b) ≤ 2.511 / √(2 * a) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.sqrt_le_sqrt (by linarith))
  have h4 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg 2)
  linarith

-- LinftyLevels part 1

theorem Fs_monotoneOn : MonotoneOn Fs (Ici 6) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 6) ?_ ?_ ?_
  · intro s hs
    exact (Fs_hasDerivAt (by linarith [hs.out])).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact (Fs_hasDerivAt (by linarith [hs.out])).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs6 : 6 < s := hs
    rw [(Fs_hasDerivAt (by linarith)).deriv]
    have hl : 1.79 ≤ Real.log s := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : rexp 1.79 ≤ 6 := by
        have h := Real.exp_bound' (x := 0.79) (by norm_num) (by norm_num) (n := 6) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        have e : rexp 1.79 = rexp 1 * rexp 0.79 := by rw [← Real.exp_add]; norm_num
        rw [e]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 0.79]
      linarith
    have hs0 : 0 < s := by linarith
    have hg := one_half_le_exp_gamma
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hs0]
    have : 2.50637 ≤ rexp Real.eulerMascheroniConstant * Real.log s ^ 2 := by nlinarith
    nlinarith

theorem Fr_monotoneOn : MonotoneOn FrbookGamma (Ici 670) := by
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [ha.out]
  have h6 : ∀ r ∈ Ici (670 : ℝ), (6 : ℝ) ≤ Real.log r := fun r hr => by
    rw [Real.le_log_iff_exp_le (by linarith [hr.out])]; exact exp_six_le.trans hr
  rw [Fr_eq_Fs, Fr_eq_Fs]
  exact Fs_monotoneOn (h6 a ha) (h6 b hb) (Real.log_le_log ha0 hab)

theorem Fr_pos {r : ℝ} (hr : 670 ≤ r) : 0 < FrbookGamma r := by
  have h6 : (6 : ℝ) ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_six_le.trans hr
  rw [Fr_eq_Fs]; linarith [Fs_ge (s := Real.log r) (by linarith)]

theorem Lg_monotoneOn : MonotoneOn Lgbook (Ici 1340) := by
  intro a ha b hb hab
  have ha' : (670 : ℝ) ≤ a / 2 := by linarith [ha.out]
  have hb' : (670 : ℝ) ≤ b / 2 := by linarith [hb.out]
  have hF := Fr_monotoneOn (show a / 2 ∈ Ici (670 : ℝ) from ha')
    (show b / 2 ∈ Ici (670 : ℝ) from hb') (by linarith)
  have hFa := Fr_pos ha'
  have hl := Real.log_le_log (by linarith [ha.out]) hab
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith [ha.out])
  unfold Lgbook
  have : FrbookGamma (a / 2) * (13 / 4 * Real.log a + 7.82) ≤ FrbookGamma (b / 2) * (13 / 4 * Real.log b + 7.82) :=
    mul_le_mul hF (by linarith) (by positivity) (by linarith)
  linarith

/-- `R_{z,t}` decreases in `z` and increases in `t` (in the range where both logarithms are
positive): `Rbook z' t' ≤ Rbook z t` if `t' ≤ t` and `9z^{1/3}/(2.004 t) ≤ 9z'^{1/3}/(2.004 t')`. -/
theorem R_le_R {z z' t t' : ℝ} (ht' : 1 ≤ 4 * t') (htt : t' ≤ t)
    (hb : 1 < 9 * z ^ (1 / 3 : ℝ) / (2.004 * t))
    (hbb : 9 * z ^ (1 / 3 : ℝ) / (2.004 * t) ≤ 9 * z' ^ (1 / 3 : ℝ) / (2.004 * t')) :
    Rbook z' t' ≤ Rbook z t := by
  unfold Rbook
  have ht0 : 0 < t' := by linarith
  have hu := Real.log_le_log (by linarith) (show 4 * t' ≤ 4 * t by linarith)
  have hu0 : 0 ≤ Real.log (4 * t') := Real.log_nonneg ht'
  have hv0 : 0 < Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have hv := Real.log_le_log (by linarith) hbb
  have hq : Real.log (4 * t') / (2 * Real.log (9 * z' ^ (1 / 3 : ℝ) / (2.004 * t'))) ≤
      Real.log (4 * t) / (2 * Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * t))) := by
    apply div_le_div₀ (hu0.trans hu) hu (by positivity) (by linarith)
  have hq0 : 0 ≤ Real.log (4 * t') / (2 * Real.log (9 * z' ^ (1 / 3 : ℝ) / (2.004 * t'))) :=
    div_nonneg hu0 (by linarith)
  have := Real.log_le_log (by linarith) (add_le_add_right hq 1)
  linarith

/-- **Scaling of `g`**: for `w ≤ 1`, `g_{wy}(wn) ≤ g_y(n)/w`. -/
theorem gx_scale_le_of_le_one {y n w : ℝ} (hy : 0 < y) (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : 670 ≤ w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (w * n) ≤ gxbook y n / w := by
  have hn0 : 0 < n := by nlinarith
  have hn670 : 670 ≤ n := by nlinarith
  have hw13 : w ≤ w ^ (1 / 3 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hw hw1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hY : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have hwy : (w * y) ^ (1 / 3 : ℝ) = w ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) :=
    Real.mul_rpow hw.le hy.le
  -- `Rbook`
  have hR : Rbook (w * y) (2 * (w * n)) ≤ Rbook y (2 * n) := by
    refine R_le_R (by nlinarith) (by nlinarith) ?_ ?_
    · rw [one_lt_div (by positivity)]; nlinarith
    · rw [hwy, div_le_div_iff₀ (by positivity) (by positivity)]
      have : y ^ (1 / 3 : ℝ) * (2.004 * (2 * (w * n))) ≤
          w ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * (2.004 * (2 * n)) := by
        have := mul_le_mul_of_nonneg_left hw13 (by positivity : (0:ℝ) ≤ y ^ (1 / 3 : ℝ) * 4.008 * n)
        nlinarith
      nlinarith
  have hR0 : 0 ≤ Rbook (w * y) (2 * (w * n)) := R_nonneg (by nlinarith) (by
    rw [hwy]
    have := mul_le_mul_of_nonneg_left hw13 (by positivity : (0:ℝ) ≤ y ^ (1 / 3 : ℝ))
    nlinarith)
  have hl : Real.log (2 * (w * n)) ≤ Real.log (2 * n) := Real.log_le_log (by nlinarith) (by nlinarith)
  have hl0 : 0 ≤ Real.log (2 * (w * n)) := Real.log_nonneg (by nlinarith)
  have hF : FrbookGamma (w * n) ≤ FrbookGamma n :=
    Fr_monotoneOn (show w * n ∈ Ici (670 : ℝ) from hn) (show n ∈ Ici (670 : ℝ) from hn670) (by nlinarith)
  have hF0 := Fr_pos hn
  have hnum : (Rbook (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) + 0.8764) * √(FrbookGamma (w * n)) + 2.511 ≤
      (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511 := by
    have h1 : Rbook (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) ≤ Rbook y (2 * n) * Real.log (2 * n) :=
      mul_le_mul hR hl hl0 (hR0.trans hR)
    have h2 := Real.sqrt_le_sqrt hF
    have := mul_le_mul (add_le_add_right h1 0.8764) h2 (Real.sqrt_nonneg _) (by
      have := mul_nonneg (hR0.trans hR) (hl0.trans hl); linarith)
    linarith
  have hnum0 : 0 ≤ (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511 := by
    have := mul_nonneg (hR0.trans hR) (hl0.trans hl); positivity
  have hsq : √(2 * (w * n)) = √w * √(2 * n) := by
    rw [show 2 * (w * n) = w * (2 * n) by ring, Real.sqrt_mul hw.le]
  have hsw : w ≤ √w := by
    rw [Real.le_sqrt hw.le hw.le]; nlinarith
  have hA : ((Rbook (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) + 0.8764) * √(FrbookGamma (w * n)) + 2.511) /
      √(2 * (w * n)) ≤ ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511) / √(2 * n) / w := by
    rw [div_div, hsq]
    calc _ ≤ ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511) / (√w * √(2 * n)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left hnum0 (by positivity)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsw (Real.sqrt_nonneg _)
  have hL : Lgbook (2 * (w * n)) / (w * n) ≤ Lgbook (2 * n) / n / w := by
    rw [div_div, mul_comm n w]
    exact div_le_div_of_nonneg_right (Lg_monotoneOn (show 2 * (w * n) ∈ Ici (1340 : ℝ) by
      simp only [Set.mem_Ici]; linarith) (show 2 * n ∈ Ici (1340 : ℝ) by simp only [Set.mem_Ici]; linarith)
      (by nlinarith)) (by positivity)
  have hC : 3.8 * (w * y) ^ (-1 / 6 : ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ) / w := by
    have h1 : w ^ (-1 / 6 : ℝ) ≤ w⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ))
    calc 3.8 * (w * y) ^ (-1 / 6 : ℝ) = 3.8 * y ^ (-1 / 6 : ℝ) * w ^ (-1 / 6 : ℝ) := by
          rw [Real.mul_rpow hw.le hy.le]; ring
      _ ≤ 3.8 * y ^ (-1 / 6 : ℝ) * w⁻¹ := this
      _ = 3.8 * y ^ (-1 / 6 : ℝ) / w := by ring
  have e : gxbook y n / w = ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511) / √(2 * n) / w +
      Lgbook (2 * n) / n / w + 3.8 * y ^ (-1 / 6 : ℝ) / w := by unfold gxbook; ring
  rw [e]
  unfold gxbook
  linarith

/-- **Scaling of `g`**: for `w ≥ 1`, `g_{wy}(n) ≤ g_y(n)`. -/
theorem gx_scale_le_of_one_le {y n w : ℝ} (hy : 0 < y) (hw : 1 ≤ w)
    (hn : 670 ≤ n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) n ≤ gxbook y n := by
  have hw0 : 0 < w := by linarith
  have hY : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have hYw : y ^ (1 / 3 : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hy.le (by nlinarith) (by norm_num)
  have hR : Rbook (w * y) (2 * n) ≤ Rbook y (2 * n) := by
    refine R_le_R (by linarith) le_rfl ?_ ?_
    · rw [one_lt_div (by positivity)]; nlinarith
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hR0 : 0 ≤ Rbook (w * y) (2 * n) := R_nonneg (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hF0 := Fr_pos hn
  have hA : (Rbook (w * y) (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) ≤
      (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  have hC : (w * y) ^ (-1 / 6 : ℝ) ≤ y ^ (-1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hy (by nlinarith) (by norm_num)
  unfold gxbook
  have := div_le_div_of_nonneg_right (show (Rbook (w * y) (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511 ≤
    (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511 by linarith) (Real.sqrt_nonneg (2 * n))
  have := mul_le_mul_of_nonneg_left hC (show (0:ℝ) ≤ 3.8 by norm_num)
  linarith

/-- Both cases: `g_{wy}(min(1, w) n) ≤ g_y(n) · max(1, 1/w)`. -/
theorem gx_scale_le {y n w : ℝ} (hy : 0 < y) (hw : 0 < w) (hn : 670 ≤ min 1 w * n)
    (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (min 1 w * n) ≤ gxbook y n * max 1 (1 / w) := by
  rcases le_total w 1 with h | h
  · rw [min_eq_right h] at hn ⊢
    rw [max_eq_right (by rw [le_div_iff₀ hw]; linarith), ← div_eq_mul_one_div]
    exact gx_scale_le_of_le_one hy hw h hn hny
  · rw [min_eq_left h, one_mul] at hn ⊢
    rw [max_eq_left (by rw [div_le_iff₀ hw]; linarith), mul_one]
    exact gx_scale_le_of_one_le hy h hn hny

-- LinftyLevels part 2

theorem hfun_antitone {z₁ z₂ : ℝ} (h9 : rexp 9 ≤ z₁) (h12 : z₁ ≤ z₂) : hfunbook z₂ ≤ hfunbook z₁ := by
  have hz₁ : 0 < z₁ := lt_of_lt_of_le (Real.exp_pos 9) h9
  have hz₂ : 0 < z₂ := by linarith
  have hs₁ : 9 ≤ Real.log z₁ := by rw [Real.le_log_iff_exp_le hz₁]; exact h9
  have hs12 := Real.log_le_log hz₁ h12
  have hrp : ∀ z : ℝ, 0 < z → ∀ p : ℝ, z ^ p = rexp (p * Real.log z) := fun z hz p => by
    rw [Real.rpow_def_of_pos hz, mul_comm]
  -- first term
  have hA := antitoneOn_mul_exp_neg (Q := fun s => s ^ (3 / 2 : ℝ))
    (Q' := fun s => 3 / 2 * s ^ (1 / 2 : ℝ)) (s₁ := 9) (s₂ := Real.log z₂) (p := 1 / 6)
    (fun s hs => by
      have := Real.hasDerivAt_rpow_const (x := s) (p := 3 / 2) (Or.inl (by linarith [hs.1]))
      convert this using 2; norm_num)
    (fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      have e : s ^ (3 / 2 : ℝ) = s * s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hs0.le (by norm_num)]; norm_num
      rw [e]
      have : 0 ≤ s ^ (1 / 2 : ℝ) := by positivity
      nlinarith [hs.1])
  have hB := antitoneOn_mul_exp_neg (Q := fun s => s) (Q' := fun _ => 1) (s₁ := 9)
    (s₂ := Real.log z₂) (p := 1 / 3) (fun s _ => hasDerivAt_id s) (fun s hs => by
      linarith [hs.1])
  have m1 : Real.log z₁ ∈ Icc 9 (Real.log z₂) := ⟨hs₁, hs12⟩
  have m2 : Real.log z₂ ∈ Icc 9 (Real.log z₂) := ⟨hs₁.trans hs12, le_rfl⟩
  have h1 := hA m1 m2 hs12
  have h2 := hB m1 m2 hs12
  simp only at h1 h2
  unfold hfunbook
  rw [hrp z₁ hz₁, hrp z₂ hz₂, hrp z₁ hz₁ (-1 / 3), hrp z₂ hz₂ (-1 / 3)]
  have e1 : ∀ s : ℝ, rexp (-1 / 6 * s) = rexp (-(1 / 6) * s) := fun s => by ring_nf
  have e2 : ∀ s : ℝ, rexp (-1 / 3 * s) = rexp (-(1 / 3) * s) := fun s => by ring_nf
  rw [e1, e1, e2, e2]
  nlinarith

theorem hfun_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ hfunbook z := by
  unfold hfunbook
  have := Real.log_nonneg hz
  positivity

/-- `h(wy) ≤ h(y) max(1, 1/w)` for `wy ≥ e⁹`, `y ≥ e⁹`. -/
theorem hfun_scale_le {y w : ℝ} (hy : rexp 9 ≤ y) (hw : 0 < w) (hwy : rexp 9 ≤ w * y) :
    hfunbook (w * y) ≤ hfunbook y * max 1 (1 / w) := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 9) hy
  rcases le_total 1 w with h | h
  · rw [max_eq_left (by rw [div_le_iff₀ hw]; linarith), mul_one]
    exact hfun_antitone hy (by nlinarith)
  · rw [max_eq_right (by rw [le_div_iff₀ hw]; linarith)]
    have hwy0 : 0 < w * y := by positivity
    have hl : Real.log (w * y) ≤ Real.log y := Real.log_le_log hwy0 (by nlinarith)
    have hl0 : 0 ≤ Real.log (w * y) := Real.log_nonneg (by
      have := Real.add_one_le_exp 9; linarith)
    have h6 : (w * y) ^ (-1 / 6 : ℝ) ≤ y ^ (-1 / 6 : ℝ) * (1 / w) := by
      rw [Real.mul_rpow hw.le hy0.le, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hw h (by norm_num)
    have h3 : (w * y) ^ (-1 / 3 : ℝ) ≤ y ^ (-1 / 3 : ℝ) * (1 / w) := by
      rw [Real.mul_rpow hw.le hy0.le, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hw h (by norm_num)
    have hp : Real.log (w * y) ^ (3 / 2 : ℝ) ≤ Real.log y ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hl0 hl (by norm_num)
    have hp0 : 0 ≤ Real.log (w * y) ^ (3 / 2 : ℝ) := by positivity
    unfold hfunbook
    have t1 : 0.276 * (w * y) ^ (-1 / 6 : ℝ) * Real.log (w * y) ^ (3 / 2 : ℝ) ≤
        0.276 * (y ^ (-1 / 6 : ℝ) * (1 / w)) * Real.log y ^ (3 / 2 : ℝ) := by
      gcongr
    have t2 : 1234 * (w * y) ^ (-1 / 3 : ℝ) * Real.log (w * y) ≤
        1234 * (y ^ (-1 / 3 : ℝ) * (1 / w)) * Real.log y := by
      gcongr
    nlinarith

-- LinftyLevels: exp_nine_le_y

theorem exp_nine_le_y {y : ℝ} (hy : 1e25 ≤ y) : rexp 9 ≤ y := exp_nine_le.trans (by linarith)

-- MinorTotal: ghatYbook lemmas

theorem ghatY_nonneg {y n : ℝ} (hy : 1 ≤ y) (hn : 0 < n) : 0 ≤ ghatYbook y n := by
  unfold ghatYbook
  have := hfun_nonneg hy
  have : 0 ≤ max (gxbook y n) (hfunbook y) := this.trans (le_max_right _ _)
  positivity

theorem ghatY_antitone {y n m : ℝ} (hy : 2.16e20 ≤ y) (hn : 670 ≤ n) (hnm : n ≤ m)
    (hm : m ≤ y ^ (1 / 3 : ℝ) / 6) : ghatYbook y m ≤ ghatYbook y n := by
  unfold ghatYbook
  have h1 := gx_antitoneOn hy ⟨hn, hnm.trans hm⟩ ⟨hn.trans hnm, hm⟩ hnm
  have hn0 : 0 < n := by linarith
  have h2 : 17 * (670 / m) ^ 3 / 3 ≤ 17 * (670 / n) ^ 3 / 3 := by
    have : 670 / m ≤ 670 / n := div_le_div_of_nonneg_left (by norm_num) hn0 hnm
    have := pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith)) this 3
    linarith
  have h3 : max (gxbook y m) (hfunbook y) ≤ max (gxbook y n) (hfunbook y) := max_le_max h1 le_rfl
  linarith

-- NumericsCore

theorem rpow_neg_sixth_le {Y t : ℝ} (ht : 0 < t) (h : (1 / t) ^ 6 ≤ Y) :
    Y ^ (-1 / 6 : ℝ) ≤ t := by
  have h1 : ((1 / t) ^ 6) ^ (-1 / 6 : ℝ) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.rpow_neg_one, inv_inv]
  calc Y ^ (-1 / 6 : ℝ) ≤ ((1 / t) ^ 6) ^ (-1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
    _ = t := h1

theorem le_rpow_third {Y u : ℝ} (hu : 0 ≤ u) (h : u ^ 3 ≤ Y) : u ≤ Y ^ (1 / 3 : ℝ) := by
  have h1 : (u ^ 3) ^ (1 / 3 : ℝ) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  calc u = (u ^ 3) ^ (1 / 3 : ℝ) := h1.symm
    _ ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem hfun_le_num {Y ℓ sq t : ℝ} (hY : 1 ≤ Y) (hl : Real.log Y ≤ ℓ) (hsq : ℓ ≤ sq ^ 2)
    (hsq0 : 0 ≤ sq) (ht : Y ^ (-1 / 6 : ℝ) ≤ t) :
    hfunbook Y ≤ 0.276 * t * (ℓ * sq) + 1234 * t ^ 2 * ℓ := by
  have hY0 : 0 < Y := by linarith
  have hl0 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h6 : 0 ≤ Y ^ (-1 / 6 : ℝ) := by positivity
  have h32 : Real.log Y ^ (3 / 2 : ℝ) ≤ ℓ * sq := by
    have e : Real.log Y ^ (3 / 2 : ℝ) = Real.log Y * √(Real.log Y) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hl0 (by norm_num)]; norm_num
    rw [e]
    have : √(Real.log Y) ≤ sq := by
      rw [Real.sqrt_le_left hsq0]; linarith
    exact mul_le_mul hl this (Real.sqrt_nonneg _) (hl0.trans hl)
  have h3 : Y ^ (-1 / 3 : ℝ) ≤ t ^ 2 := by
    have : Y ^ (-1 / 3 : ℝ) = (Y ^ (-1 / 6 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    rw [this]; exact pow_le_pow_left₀ h6 ht 2
  unfold hfunbook
  have := mul_le_mul ht h32 (by positivity) (h6.trans ht)
  have := mul_le_mul h3 hl hl0 (by positivity)
  nlinarith

/-- **Certified evaluation of `ĝ(Y, M)`.** -/
theorem ghatY_le_num {Y M u a₁ b₁ b₂ ρ c₁ c₂ s₁ s₂ t₁ h₁ G : ℝ}
    (hY : 1e25 ≤ Y) (hM : 670 ≤ M) (hu : 0 ≤ u) (hu3 : u ^ 3 ≤ Y) (hMu : M ≤ u / 6)
    (h1 : Real.log (2 * M) ≤ a₁) (h2 : Real.log (8 * M) ≤ b₁)
    (h3 : b₂ ≤ Real.log (9 * u / (4.008 * M))) (hb₂ : 0 < b₂)
    (h4 : Real.log (1 + b₁ / (2 * b₂)) ≤ ρ) (h5 : Real.log (Real.log M) ≤ c₁)
    (h6 : c₂ ≤ Real.log (Real.log M)) (hc₂ : 0 < c₂)
    (h7 : 1.7882 * c₁ + 2.50637 / c₂ ≤ s₁ ^ 2) (hs₁ : 0 ≤ s₁) (h8 : s₂ ^ 2 ≤ 2 * M) (hs₂ : 0 < s₂)
    (h9 : Y ^ (-1 / 6 : ℝ) ≤ t₁) (h10 : hfunbook Y ≤ h₁)
    (hGa : 1.398 * ((((0.27125 * ρ + 0.41415) * a₁ + 0.8764) * s₁ + 2.511) / s₂ +
        ((1.7882 * c₁ + 2.50637 / c₂) * (13 / 4 * a₁ + 7.82) + 13.66 * a₁ + 37.55) / M + 3.8 * t₁) +
        17 * (670 / M) ^ 3 / 3 ≤ G)
    (hGb : 1.398 * h₁ + 17 * (670 / M) ^ 3 / 3 ≤ G) :
    ghatYbook Y M ≤ G := by
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hYu : u ≤ Y ^ (1 / 3 : ℝ) := le_rpow_third hu hu3
  -- `Rbook`
  have hl8 : 0 ≤ Real.log (8 * M) := Real.log_nonneg (by linarith)
  have hR : Rbook Y (2 * M) ≤ 0.27125 * ρ + 0.41415 := by
    unfold Rbook
    have e : 9 * Y ^ (1 / 3 : ℝ) / (2.004 * (2 * M)) = 9 * Y ^ (1 / 3 : ℝ) / (4.008 * M) := by ring
    rw [show 4 * (2 * M) = 8 * M by ring, e]
    have hu0 : 0 < u := by linarith
    have hv : b₂ ≤ Real.log (9 * Y ^ (1 / 3 : ℝ) / (4.008 * M)) :=
      h3.trans (Real.log_le_log (by positivity) (by gcongr))
    have hq : Real.log (8 * M) / (2 * Real.log (9 * Y ^ (1 / 3 : ℝ) / (4.008 * M))) ≤ b₁ / (2 * b₂) :=
      div_le_div₀ (hl8.trans h2) h2 (by positivity) (by linarith)
    have hq0 : 0 ≤ Real.log (8 * M) / (2 * Real.log (9 * Y ^ (1 / 3 : ℝ) / (4.008 * M))) :=
      div_nonneg hl8 (by linarith)
    have := Real.log_le_log (by linarith)
      (show 1 + Real.log (8 * M) / (2 * Real.log (9 * Y ^ (1 / 3 : ℝ) / (4.008 * M))) ≤
        1 + b₁ / (2 * b₂) by linarith)
    linarith
  have hR0 : 0 ≤ Rbook Y (2 * M) := R_nonneg (by linarith) (by linarith)
  have hl2 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hFpos := Fr_pos hM
  have hF : FrbookGamma M ≤ 1.7882 * c₁ + 2.50637 / c₂ := by
    unfold FrbookGamma
    have hg := exp_gamma_le_sharp
    have hll : 0 < Real.log (Real.log M) := lt_of_lt_of_le hc₂ h6
    have t1 : rexp Real.eulerMascheroniConstant * Real.log (Real.log M) ≤ 1.7882 * c₁ :=
      mul_le_mul hg h5 hll.le (by norm_num)
    have t2 : 2.50637 / Real.log (Real.log M) ≤ 2.50637 / c₂ :=
      div_le_div_of_nonneg_left (by norm_num) hc₂ h6
    linarith
  have hsF : √(FrbookGamma M) ≤ s₁ := by
    rw [Real.sqrt_le_left hs₁]; linarith
  have hs2M : s₂ ≤ √(2 * M) := Real.le_sqrt_of_sq_le h8
  have hA : ((Rbook Y (2 * M) * Real.log (2 * M) + 0.8764) * √(FrbookGamma M) + 2.511) / √(2 * M) ≤
      (((0.27125 * ρ + 0.41415) * a₁ + 0.8764) * s₁ + 2.511) / s₂ := by
    have hnum : (Rbook Y (2 * M) * Real.log (2 * M) + 0.8764) * √(FrbookGamma M) + 2.511 ≤
        ((0.27125 * ρ + 0.41415) * a₁ + 0.8764) * s₁ + 2.511 := by
      have : Rbook Y (2 * M) * Real.log (2 * M) ≤ (0.27125 * ρ + 0.41415) * a₁ :=
        mul_le_mul hR h1 hl2 (hR0.trans hR)
      have := mul_le_mul (add_le_add_right this 0.8764) hsF (Real.sqrt_nonneg _)
        (by have := mul_nonneg (hR0.trans hR) (hl2.trans h1); linarith)
      linarith
    exact div_le_div₀ (by
      have := mul_nonneg (hR0.trans hR) (hl2.trans h1)
      have : 0 ≤ s₁ := hs₁
      positivity) hnum hs₂ hs2M
  have hL : Lgbook (2 * M) / M ≤ ((1.7882 * c₁ + 2.50637 / c₂) * (13 / 4 * a₁ + 7.82) + 13.66 * a₁ + 37.55) / M := by
    apply div_le_div_of_nonneg_right _ hM0.le
    unfold Lgbook
    rw [show 2 * M / 2 = M by ring]
    have := mul_le_mul hF (show 13 / 4 * Real.log (2 * M) + 7.82 ≤ 13 / 4 * a₁ + 7.82 by linarith)
      (by linarith) (by linarith [hFpos.le.trans hF])
    linarith
  have hgx : gxbook Y M ≤ (((0.27125 * ρ + 0.41415) * a₁ + 0.8764) * s₁ + 2.511) / s₂ +
      ((1.7882 * c₁ + 2.50637 / c₂) * (13 / 4 * a₁ + 7.82) + 13.66 * a₁ + 37.55) / M + 3.8 * t₁ := by
    unfold gxbook; linarith
  unfold ghatYbook
  rcases le_total (gxbook Y M) (hfunbook Y) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem ghatY_mono_y {Y y M : ℝ} (hY : 1e25 ≤ Y) (hYy : Y ≤ y) (hM : 670 ≤ M)
    (hMY : M ≤ Y ^ (1 / 3 : ℝ) / 6) : ghatYbook y M ≤ ghatYbook Y M := by
  have hY0 : 0 < Y := by linarith
  have hw : 1 ≤ y / Y := by rw [le_div_iff₀ hY0]; linarith
  have h1 := gx_scale_le_of_one_le hY0 hw hM hMY
  rw [div_mul_cancel₀ _ hY0.ne'] at h1
  have h2 := hfun_antitone (exp_nine_le_y hY) hYy
  unfold ghatYbook
  have := max_le_max h1 h2
  linarith

theorem sum_Ico_log_eq {M M' : ℕ} (hM : 1 ≤ M) (hMM : M ≤ M') :
    ∑ n ∈ Finset.Ico M M', Real.log (((n : ℝ) + 1) / n) = Real.log ((M' : ℝ) / M) := by
  induction M', hMM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hM.trans hk
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; push_cast; field_simp

/-- Block bound: `Σ_{M ≤ n < M'} f(n) log((n+1)/n) ≤ f(M) log(M'/M)` for `f` antitone and `≥ 0`. -/
theorem sum_Ico_log_le {f : ℕ → ℝ} {M M' : ℕ} (hM : 1 ≤ M) (hMM : M ≤ M')
    (hf : ∀ n, M ≤ n → n < M' → f n ≤ f M) :
    ∑ n ∈ Finset.Ico M M', f n * Real.log (((n : ℝ) + 1) / n) ≤ f M * Real.log ((M' : ℝ) / M) := by
  have hlog : ∀ n ∈ Finset.Ico M M', 0 ≤ Real.log (((n : ℝ) + 1) / n) := fun n hn => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hM.trans (Finset.mem_Ico.1 hn).1
    exact Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  calc ∑ n ∈ Finset.Ico M M', f n * Real.log (((n : ℝ) + 1) / n)
      ≤ ∑ n ∈ Finset.Ico M M', f M * Real.log (((n : ℝ) + 1) / n) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (hlog n hn)
        exact hf n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2
    _ = f M * Real.log ((M' : ℝ) / M) := by rw [← Finset.mul_sum, sum_Ico_log_eq hM hMM]

/-- Chains of blocks. -/
theorem sum_Ico_chain_le {f : ℕ → ℝ} (p : ℕ → ℕ) (k : ℕ) (hp1 : 1 ≤ p 0)
    (hpm : ∀ i < k, p i ≤ p (i + 1))
    (hf : ∀ i < k, ∀ n, p i ≤ n → n < p (i + 1) → f n ≤ f (p i)) :
    ∑ n ∈ Finset.Ico (p 0) (p k), f n * Real.log (((n : ℝ) + 1) / n) ≤
      ∑ i ∈ range k, f (p i) * Real.log ((p (i + 1) : ℝ) / p i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : ∀ i ≤ k, p 0 ≤ p i := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ j ihj => exact (ihj (by omega)).trans (hpm j (by omega))
    rw [← Finset.sum_Ico_consecutive _ (hmono k le_rfl) (hpm k (by omega)), Finset.sum_range_succ]
    refine add_le_add (ih (fun i hi => hpm i (by omega)) (fun i hi => hf i (by omega))) ?_
    exact sum_Ico_log_le (hp1.trans (hmono k le_rfl)) (hpm k (by omega)) (hf k (by omega))

/-! ## `σ` and `D` as functions of `L = log x` -/

/-- `D(x) = L/2 - (log 14 - c_E)`. -/
theorem Dx_eq {x : ℝ} (hx : 0 < x) : Dxbook x = Real.log x / 2 - (Real.log 14 - cEbook) := by
  unfold Dxbook
  have h784 : Real.log 784 = 2 * Real.log 28 := by
    rw [show (784:ℝ) = 28 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h28 : Real.log 28 = Real.log 2 + Real.log 14 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div hx.ne' (by norm_num), h784, h28]
  ring

theorem log14_bounds : 2.6390 ≤ Real.log 14 ∧ Real.log 14 ≤ 2.6391 := by
  constructor
  · have := le_log_num (z := 14) 2 0.6390 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num at this ⊢; linarith
  · have := log_le_num (z := 14) 2 0.6391 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num at this ⊢; linarith

/-- `σ(x) ≤ a L - 0.021095` with `a = 0.640208000017`, for `x ≥ 4.9·10²⁶`. -/
theorem sig_le_lin {x : ℝ} (hx : 4.9e26 ≤ x) :
    sigbook x ≤ 0.640208000017 * Real.log x - 0.021095 := by
  unfold sigbook
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs : (2.2e13 : ℝ) ≤ √x := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have : 366.91 / √x ≤ 0.000000000017 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith

/-- `σ/D ≤ (a L₀ - 0.021095)/(L₀/2 - d)` for `L = log x ≥ L₀ ≥ 60`. -/
theorem sig_div_Dx_le {x L₀ : ℝ} (hx : 4.9e26 ≤ x) (hL₀ : 60 ≤ L₀) (hL : L₀ ≤ Real.log x) :
    sigbook x / Dxbook x ≤ (0.640208000017 * L₀ - 0.021095) / (L₀ / 2 - (Real.log 14 - cEbook)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨h14a, h14b⟩ := log14_bounds
  have hcE : cEbook = 1.33258 := rfl
  set d := Real.log 14 - cEbook
  have hd1 : 1.3064 ≤ d := by simp only [d, hcE]; linarith
  have hd2 : d ≤ 1.3066 := by simp only [d, hcE]; linarith
  rw [Dx_eq hx0]
  set L := Real.log x
  have hD : 0 < L / 2 - d := by linarith
  have hD₀ : 0 < L₀ / 2 - d := by linarith
  have hs := sig_le_lin hx
  have hs0 : 0 ≤ 0.640208000017 * L - 0.021095 := by linarith
  calc sigbook x / (L / 2 - d) ≤ (0.640208000017 * L - 0.021095) / (L / 2 - d) :=
        div_le_div_of_nonneg_right hs hD.le
    _ ≤ (0.640208000017 * L₀ - 0.021095) / (L₀ / 2 - d) := by
        rw [div_le_div_iff₀ hD hD₀]
        nlinarith

/-- `σ(x)(1 - c/D(x)) ≤ (a L₁ - 0.021095)(1 - c/(L₁/2 - d))` for `log x ≤ L₁`. -/
theorem tail_le {x L₁ c : ℝ} (hx : 4.9e26 ≤ x) (hL : Real.log x ≤ L₁) (hc0 : 0 ≤ c)
    (hcD : c ≤ Dxbook x) :
    sigbook x - c * sigbook x / Dxbook x ≤
      (0.640208000017 * L₁ - 0.021095) * (1 - c / (L₁ / 2 - (Real.log 14 - cEbook))) := by
  have hx0 : 0 < x := by linarith
  have hl60 : 60 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    calc rexp 60 = rexp 1 ^ 60 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 60 := by gcongr
      _ ≤ 4.9e26 := by norm_num
      _ ≤ x := hx
  have hDpos : 0 < Dxbook x := by
    rw [Dx_eq hx0]; obtain ⟨h1, h2⟩ := log14_bounds; unfold cEbook; linarith
  have hDeq := Dx_eq hx0
  set d := Real.log 14 - cEbook
  have hs := sig_le_lin hx
  have hsig0 : 0 ≤ sigbook x := by
    unfold sigbook
    have : 0 ≤ 366.91 / √x * Real.log x := by positivity
    nlinarith
  have e : sigbook x - c * sigbook x / Dxbook x = sigbook x * (1 - c / Dxbook x) := by field_simp
  rw [e]
  have h1 : 0 ≤ 1 - c / Dxbook x := by rw [sub_nonneg, div_le_one hDpos]; exact hcD
  have h2 : 1 - c / Dxbook x ≤ 1 - c / (L₁ / 2 - d) := by
    have hD1 : Dxbook x ≤ L₁ / 2 - d := by rw [hDeq]; linarith
    have := div_le_div_of_nonneg_left hc0 hDpos hD1
    linarith
  have h3 : sigbook x ≤ 0.640208000017 * L₁ - 0.021095 := by linarith
  exact mul_le_mul h3 h2 h1 (by linarith)

/-! ## One cell -/


/-- **A cell of the numerics.** For `x ∈ [X, X']` (`y = x/49 ≥ Y`), with block points
`150001 = p 0 < … < p k = r₂` and certified bounds `G i ≥ ĝ(Y, p i)`, `ℓ i ≥ log(p(i+1)/p i)`,
`G0 ≥ ĝ(Y, 150000)`, `Gt ≥ ĝ(Y, r₂)`, the final rational inequality gives `Mexprbook x r₂ ≤ 1.007`. -/
theorem cell_bound {x Y L₀ L₁ cl0 clt G0 Gt : ℝ} {r₂ k : ℕ} (p : ℕ → ℕ) (G ℓ : ℕ → ℝ)
    (hx : 4.9e26 ≤ x) (hY : 1e25 ≤ Y) (hYx : Y ≤ x / 49)
    (hL₀ : 60 ≤ L₀) (hL₀x : L₀ ≤ Real.log x) (hL₁x : Real.log x ≤ L₁)
    (hp0 : p 0 = 150001) (hpk : p k = r₂) (hpm : ∀ i < k, p i ≤ p (i + 1))
    (hr2Y : (r₂ : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 6)
    (hG : ∀ i < k, ghatYbook Y (p i) ≤ G i) (hℓ : ∀ i < k, Real.log ((p (i + 1) : ℝ) / p i) ≤ ℓ i)
    (hG0 : ghatYbook Y 150000 ≤ G0) (hGt : ghatYbook Y r₂ ≤ Gt)
    (hcl0 : cLbook 150000 ≤ cl0) (hclt : clt ≤ cLbook (r₂ - 1)) (hclt0 : 0 ≤ clt) (hcD : cLbook (r₂ - 1) ≤ Dxbook x)
    {sD' τ' : ℝ}
    (hsD' : (0.640208000017 * L₀ - 0.021095) / (L₀ / 2 - 1.3066) ≤ sD')
    (hτ' : (0.640208000017 * L₁ - 0.021095) * (1 - clt / (L₁ / 2 - 1.3064)) ≤ τ')
    (hb : 8.6294 ≤ cl0 * sD') (hτ0 : 0 ≤ τ')
    (hfin : G0 * (cl0 * sD' - 8.6294) + sD' * ∑ i ∈ Finset.range k, G i * ℓ i + Gt * τ' ≤ 1.007) :
    Mexprbook x r₂ ≤ 1.007 := by
  obtain ⟨h14a, h14b⟩ := log14_bounds
  have hcE : cEbook = 1.33258 := rfl
  have hL1 : 60 ≤ L₁ := (hL₀.trans hL₀x).trans hL₁x
  have hsD'' : (0.640208000017 * L₀ - 0.021095) / (L₀ / 2 - (Real.log 14 - cEbook)) ≤ sD' := by
    refine le_trans ?_ hsD'
    apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by rw [hcE]; linarith)
  have hτ'' : (0.640208000017 * L₁ - 0.021095) * (1 - clt / (L₁ / 2 - (Real.log 14 - cEbook))) ≤ τ' := by
    refine le_trans ?_ hτ'
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : clt / (L₁ / 2 - 1.3064) ≤ clt / (L₁ / 2 - (Real.log 14 - cEbook)) :=
      div_le_div_of_nonneg_left hclt0 (by rw [hcE]; linarith) (by rw [hcE]; linarith)
    linarith
  have hx0 : 0 < x := by linarith
  set y := x / 49 with hy_def
  have hy : 1e25 ≤ y := hY.trans hYx
  have hYr : (r₂ : ℝ) ≤ y ^ (1 / 3 : ℝ) / 6 :=
    hr2Y.trans (by gcongr)
  set sD := sD' with hsD_def
  have hsD := (sig_div_Dx_le hx hL₀ hL₀x).trans hsD''
  have hDpos : 0 < Dxbook x := by
    rw [Dx_eq hx0]; obtain ⟨h1, h2⟩ := log14_bounds; unfold cEbook
    have : 60 ≤ Real.log x := hL₀.trans hL₀x
    linarith
  have hsig0 : 0 ≤ sigbook x := by
    unfold sigbook
    have : 60 ≤ Real.log x := hL₀.trans hL₀x
    have : 0 ≤ 366.91 / √x * Real.log x := by positivity
    nlinarith
  have hsD0 : 0 ≤ sigbook x / Dxbook x := div_nonneg hsig0 hDpos.le
  have hpmono : ∀ i j, i ≤ j → j ≤ k → p i ≤ p j := by
    intro i j hij hjk
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (ih (by omega)).trans (hpm m (by omega))
  have hpk1 : ∀ i ≤ k, 150001 ≤ p i := fun i hi => hp0 ▸ hpmono 0 i (Nat.zero_le _) hi
  have hpr : ∀ i ≤ k, p i ≤ r₂ := fun i hi => hpk ▸ hpmono i k hi le_rfl
  have h150r : 150001 ≤ r₂ := hpk ▸ hpk1 k le_rfl
  -- the middle sum
  have hmid : ∑ n ∈ Finset.Ioo 150000 r₂, ghatYbook y n * (Real.log (((n : ℝ) + 1) / n) * sigbook x / Dxbook x) ≤
      sD * ∑ i ∈ Finset.range k, G i * ℓ i := by
    have e : ∑ n ∈ Finset.Ioo 150000 r₂, ghatYbook y n * (Real.log (((n : ℝ) + 1) / n) * sigbook x / Dxbook x) =
        sigbook x / Dxbook x * ∑ n ∈ Finset.Ico (p 0) (p k), ghatYbook y n * Real.log (((n : ℝ) + 1) / n) := by
      have hIoo : Finset.Ioo 150000 r₂ = Finset.Ico (p 0) (p k) := by
        rw [hp0, hpk, ← Finset.Ico_add_one_left_eq_Ioo]; rfl
      rw [hIoo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    have hch := sum_Ico_chain_le (f := fun n => ghatYbook y n) p k (by rw [hp0]; norm_num) hpm
      (fun i hi n hn1 hn2 => by
        have h1 : (670 : ℝ) ≤ p i := by
          have := hpk1 i hi.le
          have : (150001 : ℝ) ≤ p i := by exact_mod_cast this
          linarith
        have h2 : (p i : ℝ) ≤ n := by exact_mod_cast hn1
        have h3 : (n : ℝ) ≤ r₂ := by
          have := hpr (i + 1) (by omega); exact_mod_cast (le_of_lt hn2).trans this
        exact ghatY_antitone (by linarith) h1 h2 (h3.trans hYr))
    have hs2 : ∑ i ∈ Finset.range k, ghatYbook y (p i) * Real.log ((p (i + 1) : ℝ) / p i) ≤
        ∑ i ∈ Finset.range k, G i * ℓ i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hp670 : (670 : ℝ) ≤ p i := by
        have := hpk1 i hi'.le
        have : (150001 : ℝ) ≤ p i := by exact_mod_cast this
        linarith
      have hpY : (p i : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 6 := by
        have := hpr i hi'.le; exact (by exact_mod_cast this : (p i : ℝ) ≤ r₂).trans hr2Y
      have hg1 := (ghatY_mono_y hY hYx hp670 hpY).trans (hG i hi')
      have hg0 := ghatY_nonneg (y := y) (by linarith) (show (0:ℝ) < p i by linarith)
      have hl0 : 0 ≤ Real.log ((p (i + 1) : ℝ) / p i) := Real.log_nonneg (by
        rw [le_div_iff₀ (by linarith)]; simp only [one_mul]; exact_mod_cast hpm i hi')
      exact mul_le_mul hg1 (hℓ i hi') hl0 (hg0.trans hg1)
    have hS0 : 0 ≤ ∑ n ∈ Finset.Ico (p 0) (p k), ghatYbook y n * Real.log (((n : ℝ) + 1) / n) := by
      refine Finset.sum_nonneg fun n hn => ?_
      have hn1 : (1 : ℝ) ≤ n := by
        have := (Finset.mem_Ico.1 hn).1; rw [hp0] at this; exact_mod_cast (by omega : 1 ≤ n)
      exact mul_nonneg (ghatY_nonneg (by linarith) (by linarith))
        (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith))
    calc sigbook x / Dxbook x * ∑ n ∈ Finset.Ico (p 0) (p k), ghatYbook y n * Real.log (((n : ℝ) + 1) / n)
        ≤ sD * ∑ n ∈ Finset.Ico (p 0) (p k), ghatYbook y n * Real.log (((n : ℝ) + 1) / n) :=
          mul_le_mul_of_nonneg_right hsD hS0
      _ ≤ sD * ∑ i ∈ Finset.range k, G i * ℓ i := by
          refine mul_le_mul_of_nonneg_left (hch.trans hs2) ?_
          exact hsD0.trans hsD
  -- base and tail
  have hy670 : (670 : ℝ) ≤ 150000 := by norm_num
  have hr0Y : (150000 : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 6 := by
    have : (150000 : ℝ) ≤ r₂ := by exact_mod_cast (by omega : 150000 ≤ r₂)
    linarith
  have hgb := (ghatY_mono_y hY hYx hy670 hr0Y).trans hG0
  have hgb0 := ghatY_nonneg (y := y) (n := 150000) (by linarith) (by norm_num)
  have hbase : ghatYbook y 150000 * (cLbook 150000 * sigbook x / Dxbook x - 8.6294) ≤ G0 * (cl0 * sD - 8.6294) := by
    have h1 : cLbook 150000 * sigbook x / Dxbook x ≤ cl0 * sD := by
      have hc0 : 0 ≤ cLbook 150000 := by
        unfold cLbook
        exact add_nonneg (Real.log_nonneg (by push_cast; norm_num)) (by norm_num)
      rw [mul_div_assoc]
      exact mul_le_mul hcl0 hsD hsD0 (hc0.trans hcl0)
    have h2 : 0 ≤ cl0 * sD - 8.6294 := by linarith
    calc ghatYbook y 150000 * (cLbook 150000 * sigbook x / Dxbook x - 8.6294)
        ≤ ghatYbook y 150000 * (cl0 * sD - 8.6294) := mul_le_mul_of_nonneg_left (by linarith) hgb0
      _ ≤ G0 * (cl0 * sD - 8.6294) := mul_le_mul_of_nonneg_right hgb h2
  have hr2_670 : (670 : ℝ) ≤ r₂ := by exact_mod_cast (by omega : 670 ≤ r₂)
  have hgt := (ghatY_mono_y hY hYx hr2_670 hr2Y).trans hGt
  have hgt0 := ghatY_nonneg (y := y) (n := r₂) (by linarith) (by linarith)
  have htail : ghatYbook y r₂ * (sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x) ≤ Gt * τ' := by
    have h1 := tail_le hx hL₁x (hclt0.trans hclt) hcD
    have h2 : (0.640208000017 * L₁ - 0.021095) * (1 - cLbook (r₂ - 1) / (L₁ / 2 - (Real.log 14 - cEbook))) ≤
        (0.640208000017 * L₁ - 0.021095) * (1 - clt / (L₁ / 2 - (Real.log 14 - cEbook))) := by
      have hL1 : 60 ≤ L₁ := (hL₀.trans hL₀x).trans hL₁x
      obtain ⟨h14a, h14b⟩ := log14_bounds
      have hden : 0 < L₁ / 2 - (Real.log 14 - cEbook) := by unfold cEbook; linarith
      have : clt / (L₁ / 2 - (Real.log 14 - cEbook)) ≤ cLbook (r₂ - 1) / (L₁ / 2 - (Real.log 14 - cEbook)) :=
        div_le_div_of_nonneg_right hclt hden.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : 0 ≤ sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x := by
      have e : sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x = sigbook x * (1 - cLbook (r₂ - 1) / Dxbook x) := by field_simp
      rw [e]; exact mul_nonneg hsig0 (by rw [sub_nonneg, div_le_one hDpos]; exact hcD)
    calc ghatYbook y r₂ * (sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x)
        ≤ ghatYbook y r₂ * τ' := mul_le_mul_of_nonneg_left ((h1.trans h2).trans hτ'') hgt0
      _ ≤ _ := mul_le_mul_of_nonneg_right hgt hτ0
  unfold Mexprbook
  rw [← hy_def]
  linarith

/-- The size conditions on `r₂` in `numerics_M`, from numerical facts at the left end `X` of a
cell. -/
theorem cell_conditions {x X ℓr L₀ : ℝ} {r₂ : ℕ} (hXx : X ≤ x) (hX : 0 < X) (hr : 1 ≤ r₂)
    (c1 : (20000 * (r₂ : ℝ)) ^ 2 ≤ X / 784) (c2 : (2 * (r₂ : ℝ)) ^ 10 ≤ (4 * X / 784) ^ 3)
    (c3 : (6 * (r₂ : ℝ)) ^ 3 ≤ X / 49) (c4 : 2.16e20 * (r₂ : ℝ) ≤ 670 * (X / 49))
    (c5 : Real.log (2 * r₂) ≤ ℓr) (c6 : ℓr + 2 ≤ L₀ / 2 - 1.3066) (hL₀ : L₀ ≤ Real.log x) :
    (20000 * (r₂ : ℝ)) ^ 2 ≤ x / 784 ∧ 2 * (r₂ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ) ∧
      (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6 ∧ 2.16e20 * r₂ ≤ 670 * (x / 49) ∧ cLbook (r₂ - 1) ≤ Dxbook x := by
  have hκ : (49 : ℝ) = 49 := rfl
  have hx0 : 0 < x := by linarith
  refine ⟨c1.trans (by gcongr), ?_, ?_, ?_, ?_⟩
  · set a := 2 * √(x / 784)
    have ha0 : 0 ≤ a := by positivity
    have ha2 : a ^ 2 = 4 * x / 784 := by
      simp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hb : (2 * (r₂ : ℝ)) ^ 10 ≤ (a ^ 2) ^ 3 := by
      rw [ha2]; exact c2.trans (by gcongr)
    have e1 : ((2 * (r₂ : ℝ)) ^ 10) ^ (1 / 10 : ℝ) = 2 * r₂ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have e2 : ((a ^ 2) ^ 3) ^ (1 / 10 : ℝ) = a ^ (0.6 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
    rw [← e1, ← e2]
    exact Real.rpow_le_rpow (by positivity) hb (by norm_num)
  · rw [hκ]
    have := le_rpow_third (Y := x / 49) (u := 6 * r₂) (by positivity) (c3.trans (by gcongr))
    linarith
  · rw [hκ]; exact c4.trans (by gcongr)
  · have hr1 : ((r₂ - 1 : ℕ) : ℝ) + 1 = r₂ := by
      rw [Nat.cast_sub hr]; push_cast; ring
    unfold cLbook
    rw [hr1, Dx_eq hx0]
    obtain ⟨h1, h2⟩ := log14_bounds
    unfold cEbook
    linarith

theorem le_cL_pred {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (h : c ≤ Real.log (2 * (r : ℝ)) + 2) :
    c ≤ cLbook (r - 1) := by
  unfold cLbook
  rw [Nat.cast_sub hr]; push_cast
  simpa using h

theorem cL_le {n : ℕ} {c : ℝ} (h : Real.log (2 * ((n : ℝ) + 1)) + 2 ≤ c) : cLbook n ≤ c := h

/-- The block chain, for any `y ≥ Y`. -/
theorem chain_le {y Y : ℝ} {k : ℕ} (p : ℕ → ℕ) (G ℓ : ℕ → ℝ) (hY : 1e25 ≤ Y) (hYy : Y ≤ y)
    (hp0 : 670 ≤ p 0) (hpm : ∀ i < k, p i ≤ p (i + 1)) (hpkY : (p k : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 6)
    (hG : ∀ i < k, ghatYbook Y (p i) ≤ G i) (hℓ : ∀ i < k, Real.log ((p (i + 1) : ℝ) / p i) ≤ ℓ i) :
    ∑ n ∈ Finset.Ico (p 0) (p k), ghatYbook y n * Real.log (((n : ℝ) + 1) / n) ≤
      ∑ i ∈ Finset.range k, G i * ℓ i := by
  have hpmono : ∀ i j, i ≤ j → j ≤ k → p i ≤ p j := by
    intro i j hij hjk
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (ih (by omega)).trans (hpm m (by omega))
  have hYy' : Y ^ (1 / 3 : ℝ) ≤ y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by linarith) hYy (by norm_num)
  have hch := sum_Ico_chain_le (f := fun n => ghatYbook y n) p k (by omega) hpm
    (fun i hi n hn1 hn2 => by
      have h1 : (670 : ℝ) ≤ p i := by
        have := hpmono 0 i (Nat.zero_le _) hi.le
        exact_mod_cast hp0.trans this
      have h2 : (p i : ℝ) ≤ n := by exact_mod_cast hn1
      have h3 : (n : ℝ) ≤ p k := by
        have := hpmono (i + 1) k (by omega) le_rfl; exact_mod_cast (le_of_lt hn2).trans this
      exact ghatY_antitone (by linarith) h1 h2 (by linarith))
  refine hch.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hp670 : (670 : ℝ) ≤ p i := by
    have := hpmono 0 i (Nat.zero_le _) hi'.le; exact_mod_cast hp0.trans this
  have hpY : (p i : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 6 := by
    have := hpmono i k hi'.le le_rfl
    exact (by exact_mod_cast this : (p i : ℝ) ≤ p k).trans hpkY
  have hg1 := (ghatY_mono_y hY hYy hp670 hpY).trans (hG i hi')
  have hg0 := ghatY_nonneg (y := y) (by linarith) (show (0:ℝ) < p i by linarith)
  have hl0 : 0 ≤ Real.log ((p (i + 1) : ℝ) / p i) := Real.log_nonneg (by
    rw [le_div_iff₀ (by linarith)]; simp only [one_mul]; exact_mod_cast hpm i hi')
  exact mul_le_mul hg1 (hℓ i hi') hl0 (hg0.trans hg1)

-- cell0 certificate


-- cell8 block

theorem c8_g0 : ghatYbook (1e58 : ℝ) ((150000 : ℕ) : ℝ) ≤ 0.0510358 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 12.611542) (b₁ := 13.997915) (b₂ := 33.407184)
    (ρ := 0.190212) (c₁ := 2.478088) (c₂ := 2.478081) (s₁ := 2.332969) (s₂ := 547.722)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((150000 : ℕ) : ℝ)) 12 0.611542 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((150000 : ℕ) : ℝ)) 13 0.997915 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (33.407184 : ℝ) ≤ (33 : ℕ) + 0.407184).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((150000 : ℕ) : ℝ))) 33 0.407184 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 13.997915 / (2 * 33.407184)) 0 0.190212 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((150000 : ℕ) : ℝ)) 11 0.91844 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((11 : ℕ) : ℝ) + 0.91844 ≤ 11.91844))).trans ?_
    exact (log_le_num (z := 11.91844) 2 0.478088 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (2.478081 : ℝ) ≤ (2 : ℕ) + 0.478081).trans
      ((le_log_num (z := 11.918389) 2 0.478081 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (11.918389 : ℝ) ≤ (11 : ℕ) + 0.918389).trans (le_log_num (z := ((150000 : ℕ) : ℝ)) 11 0.918389 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p0 : ghatYbook (1e58 : ℝ) ((150001 : ℕ) : ℝ) ≤ 0.0510357 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 12.611549) (b₁ := 13.997921) (b₂ := 33.407177)
    (ρ := 0.190212) (c₁ := 2.478089) (c₂ := 2.478082) (s₁ := 2.33297) (s₂ := 547.7238)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((150001 : ℕ) : ℝ)) 12 0.611549 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((150001 : ℕ) : ℝ)) 13 0.997921 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (33.407177 : ℝ) ≤ (33 : ℕ) + 0.407177).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((150001 : ℕ) : ℝ))) 33 0.407177 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 13.997921 / (2 * 33.407177)) 0 0.190212 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((150001 : ℕ) : ℝ)) 11 0.918447 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((11 : ℕ) : ℝ) + 0.918447 ≤ 11.918447))).trans ?_
    exact (log_le_num (z := 11.918447) 2 0.478089 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (2.478082 : ℝ) ≤ (2 : ℕ) + 0.478082).trans
      ((le_log_num (z := 11.918396) 2 0.478082 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (11.918396 : ℝ) ≤ (11 : ℕ) + 0.918396).trans (le_log_num (z := ((150001 : ℕ) : ℝ)) 11 0.918396 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p1 : ghatYbook (1e58 : ℝ) ((900007 : ℕ) : ℝ) ≤ 0.0225428 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 14.403307) (b₁ := 15.789619) (b₂ := 31.615417)
    (ρ := 0.222916) (c₁ := 2.618142) (c₂ := 2.618135) (s₁ := 2.374676) (s₂ := 1341.644)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((900007 : ℕ) : ℝ)) 14 0.403307 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((900007 : ℕ) : ℝ)) 15 0.789619 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (31.615417 : ℝ) ≤ (31 : ℕ) + 0.615417).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((900007 : ℕ) : ℝ))) 31 0.615417 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 15.789619 / (2 * 31.615417)) 0 0.222916 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((900007 : ℕ) : ℝ)) 13 0.710168 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((13 : ℕ) : ℝ) + 0.710168 ≤ 13.710168))).trans ?_
    exact (log_le_num (z := 13.710168) 2 0.618142 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (2.618135 : ℝ) ≤ (2 : ℕ) + 0.618135).trans
      ((le_log_num (z := 13.710156) 2 0.618135 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (13.710156 : ℝ) ≤ (13 : ℕ) + 0.710156).trans (le_log_num (z := ((900007 : ℕ) : ℝ)) 13 0.710156 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p2 : ghatYbook (1e58 : ℝ) ((5400043 : ℕ) : ℝ) ≤ 0.0101703 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 16.195066) (b₁ := 17.581362) (b₂ := 29.823657)
    (ρ := 0.258323) (c₁ := 2.740977) (c₂ := 2.740962) (s₁ := 2.411606) (s₂ := 3286.345)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((5400043 : ℕ) : ℝ)) 16 0.195066 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((5400043 : ℕ) : ℝ)) 17 0.581362 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (29.823657 : ℝ) ≤ (29 : ℕ) + 0.823657).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((5400043 : ℕ) : ℝ))) 29 0.823657 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 17.581362 / (2 * 29.823657)) 0 0.258323 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((5400043 : ℕ) : ℝ)) 15 0.501919 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((15 : ℕ) : ℝ) + 0.501919 ≤ 15.501919))).trans ?_
    exact (log_le_num (z := 15.501919) 2 0.740977 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (2.740962 : ℝ) ≤ (2 : ℕ) + 0.740962).trans
      ((le_log_num (z := 15.501916) 2 0.740962 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (15.501916 : ℝ) ≤ (15 : ℕ) + 0.501916).trans (le_log_num (z := ((5400043 : ℕ) : ℝ)) 15 0.501916 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p3 : ghatYbook (1e58 : ℝ) ((32400259 : ℕ) : ℝ) ≤ 0.00461494 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 17.986901) (b₁ := 19.37312) (b₂ := 28.031898)
    (ρ := 0.296808) (c₁ := 2.850372) (c₂ := 2.850339) (s₁ := 2.444662) (s₂ := 8049.868)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((32400259 : ℕ) : ℝ)) 17 0.986901 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((32400259 : ℕ) : ℝ)) 19 0.37312 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (28.031898 : ℝ) ≤ (28 : ℕ) + 0.031898).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((32400259 : ℕ) : ℝ))) 28 0.031898 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 19.37312 / (2 * 28.031898)) 0 0.296808 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((32400259 : ℕ) : ℝ)) 17 0.293678 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((17 : ℕ) : ℝ) + 0.293678 ≤ 17.293678))).trans ?_
    exact (log_le_num (z := 17.293678) 2 0.850372 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (2.850339 : ℝ) ≤ (2 : ℕ) + 0.850339).trans
      ((le_log_num (z := 17.293675) 2 0.850339 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (17.293675 : ℝ) ≤ (17 : ℕ) + 0.293675).trans (le_log_num (z := ((32400259 : ℕ) : ℝ)) 17 0.293675 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p4 : ghatYbook (1e58 : ℝ) ((194401555 : ℕ) : ℝ) ≤ 0.0020932 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 19.778602) (b₁ := 21.164879) (b₂ := 26.240138)
    (ρ := 0.338822) (c₁ := 2.948986) (c₂ := 2.948924) (s₁ := 2.474534) (s₂ := 19718.07)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((194401555 : ℕ) : ℝ)) 19 0.778602 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((194401555 : ℕ) : ℝ)) 21 0.164879 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (26.240138 : ℝ) ≤ (26 : ℕ) + 0.240138).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((194401555 : ℕ) : ℝ))) 26 0.240138 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 21.164879 / (2 * 26.240138)) 0 0.338822 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((194401555 : ℕ) : ℝ)) 19 0.085438 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((19 : ℕ) : ℝ) + 0.085438 ≤ 19.085438))).trans ?_
    exact (log_le_num (z := 19.085438) 2 0.948986 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (2.948924 : ℝ) ≤ (2 : ℕ) + 0.948924).trans
      ((le_log_num (z := 19.085435) 2 0.948924 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (19.085435 : ℝ) ≤ (19 : ℕ) + 0.085435).trans (le_log_num (z := ((194401555 : ℕ) : ℝ)) 19 0.085435 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p5 : ghatYbook (1e58 : ℝ) ((1166409331 : ℕ) : ℝ) ≤ 0.000947079 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 21.570346) (b₁ := 22.956701) (b₂ := 24.448379)
    (ρ := 0.384919) (c₁ := 3.038661) (c₂ := 3.038656) (s₁ := 2.501715) (s₂ := 48299.21)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((1166409331 : ℕ) : ℝ)) 21 0.570346 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((1166409331 : ℕ) : ℝ)) 22 0.956701 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (24.448379 : ℝ) ≤ (24 : ℕ) + 0.448379).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((1166409331 : ℕ) : ℝ))) 24 0.448379 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 22.956701 / (2 * 24.448379)) 0 0.384919 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((1166409331 : ℕ) : ℝ)) 20 0.877233 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((20 : ℕ) : ℝ) + 0.877233 ≤ 20.877233))).trans ?_
    exact (log_le_num (z := 20.877233) 3 0.038661 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.038656 : ℝ) ≤ (3 : ℕ) + 0.038656).trans
      ((le_log_num (z := 20.877194) 3 0.038656 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (20.877194 : ℝ) ≤ (20 : ℕ) + 0.877194).trans (le_log_num (z := ((1166409331 : ℕ) : ℝ)) 20 0.877194 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p6 : ghatYbook (1e58 : ℝ) ((6998455987 : ℕ) : ℝ) ≤ 0.000427341 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 23.362104) (b₁ := 24.748411) (b₂ := 22.656619)
    (ρ := 0.435778) (c₁ := 3.120998) (c₂ := 3.120995) (s₁ := 2.526668) (s₂ := 118308.4)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((6998455987 : ℕ) : ℝ)) 23 0.362104 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((6998455987 : ℕ) : ℝ)) 24 0.748411 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (22.656619 : ℝ) ≤ (22 : ℕ) + 0.656619).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((6998455987 : ℕ) : ℝ))) 22 0.656619 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 24.748411 / (2 * 22.656619)) 0 0.435778 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((6998455987 : ℕ) : ℝ)) 22 0.668963 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((22 : ℕ) : ℝ) + 0.668963 ≤ 22.668963))).trans ?_
    exact (log_le_num (z := 22.668963) 3 0.120998 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.120995 : ℝ) ≤ (3 : ℕ) + 0.120995).trans
      ((le_log_num (z := 22.668954) 3 0.120995 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (22.668954 : ℝ) ≤ (22 : ℕ) + 0.668954).trans (le_log_num (z := ((6998455987 : ℕ) : ℝ)) 22 0.668954 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p7 : ghatYbook (1e58 : ℝ) ((41990735923 : ℕ) : ℝ) ≤ 0.000192373 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 25.153864) (b₁ := 26.540159) (b₂ := 20.86486)
    (ρ := 0.492257) (c₁ := 3.19707) (c₂ := 3.197067) (s₁ := 2.549701) (s₂ := 289795.2)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((41990735923 : ℕ) : ℝ)) 25 0.153864 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((41990735923 : ℕ) : ℝ)) 26 0.540159 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (20.86486 : ℝ) ≤ (20 : ℕ) + 0.86486).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((41990735923 : ℕ) : ℝ))) 20 0.86486 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 26.540159 / (2 * 20.86486)) 0 0.492257 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((41990735923 : ℕ) : ℝ)) 24 0.460716 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((24 : ℕ) : ℝ) + 0.460716 ≤ 24.460716))).trans ?_
    exact (log_le_num (z := 24.460716) 3 0.19707 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.197067 : ℝ) ≤ (3 : ℕ) + 0.197067).trans
      ((le_log_num (z := 24.460713) 3 0.197067 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (24.460713 : ℝ) ≤ (24 : ℕ) + 0.460713).trans (le_log_num (z := ((41990735923 : ℕ) : ℝ)) 24 0.460713 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p8 : ghatYbook (1e58 : ℝ) ((251944415539 : ℕ) : ℝ) ≤ 0.0000864537 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 26.945681) (b₁ := 28.331917) (b₂ := 19.0731)
    (ρ := 0.555449) (c₁ := 3.267762) (c₂ := 3.267759) (s₁ := 2.571075) (s₂ := 709850.5)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((251944415539 : ℕ) : ℝ)) 26 0.945681 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((251944415539 : ℕ) : ℝ)) 28 0.331917 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (19.0731 : ℝ) ≤ (19 : ℕ) + 0.0731).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((251944415539 : ℕ) : ℝ))) 19 0.0731 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 28.331917 / (2 * 19.0731)) 0 0.555449 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((251944415539 : ℕ) : ℝ)) 26 0.252476 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((26 : ℕ) : ℝ) + 0.252476 ≤ 26.252476))).trans ?_
    exact (log_le_num (z := 26.252476) 3 0.267762 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.267759 : ℝ) ≤ (3 : ℕ) + 0.267759).trans
      ((le_log_num (z := 26.252473) 3 0.267759 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (26.252473 : ℝ) ≤ (26 : ℕ) + 0.252473).trans (le_log_num (z := ((251944415539 : ℕ) : ℝ)) 26 0.252473 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p9 : ghatYbook (1e58 : ℝ) ((1511666493235 : ℕ) : ℝ) ≤ 0.0000388184 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 28.737394) (b₁ := 30.123677) (b₂ := 17.281341)
    (ρ := 0.626781) (c₁ := 3.333785) (c₂ := 3.333781) (s₁ := 2.591004) (s₂ := 1738771)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((1511666493235 : ℕ) : ℝ)) 28 0.737394 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((1511666493235 : ℕ) : ℝ)) 30 0.123677 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (17.281341 : ℝ) ≤ (17 : ℕ) + 0.281341).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((1511666493235 : ℕ) : ℝ))) 17 0.281341 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 30.123677 / (2 * 17.281341)) 0 0.626781 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((1511666493235 : ℕ) : ℝ)) 28 0.044235 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((28 : ℕ) : ℝ) + 0.044235 ≤ 28.044235))).trans ?_
    exact (log_le_num (z := 28.044235) 3 0.333785 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.333781 : ℝ) ≤ (3 : ℕ) + 0.333781).trans
      ((le_log_num (z := 28.044232) 3 0.333781 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (28.044232 : ℝ) ≤ (28 : ℕ) + 0.044232).trans (le_log_num (z := ((1511666493235 : ℕ) : ℝ)) 28 0.044232 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p10 : ghatYbook (1e58 : ℝ) ((9069998959411 : ℕ) : ℝ) ≤ 0.00001743 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 30.529142) (b₁ := 31.915484) (b₂ := 15.489581)
    (ρ := 0.708156) (c₁ := 3.395718) (c₂ := 3.395714) (s₁ := 2.609662) (s₂ := 4259103)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((9069998959411 : ℕ) : ℝ)) 30 0.529142 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((9069998959411 : ℕ) : ℝ)) 31 0.915484 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (15.489581 : ℝ) ≤ (15 : ℕ) + 0.489581).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((9069998959411 : ℕ) : ℝ))) 15 0.489581 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 31.915484 / (2 * 15.489581)) 0 0.708156 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((9069998959411 : ℕ) : ℝ)) 29 0.836021 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((29 : ℕ) : ℝ) + 0.836021 ≤ 29.836021))).trans ?_
    exact (log_le_num (z := 29.836021) 3 0.395718 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.395714 : ℝ) ≤ (3 : ℕ) + 0.395714).trans
      ((le_log_num (z := 29.835992) 3 0.395714 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (29.835992 : ℝ) ≤ (29 : ℕ) + 0.835992).trans (le_log_num (z := ((9069998959411 : ℕ) : ℝ)) 29 0.835992 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p11 : ghatYbook (1e58 : ℝ) ((54419993756467 : ℕ) : ℝ) ≤ 0.00000783459 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 32.320901) (b₁ := 33.707204) (b₂ := 13.697822)
    (ρ := 0.802196) (c₁ := 3.454037) (c₂ := 3.454033) (s₁ := 2.627196) (s₂ := 10432630)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((54419993756467 : ℕ) : ℝ)) 32 0.320901 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((54419993756467 : ℕ) : ℝ)) 33 0.707204 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (13.697822 : ℝ) ≤ (13 : ℕ) + 0.697822).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((54419993756467 : ℕ) : ℝ))) 13 0.697822 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 33.707204 / (2 * 13.697822)) 0 0.802196 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((54419993756467 : ℕ) : ℝ)) 31 0.627758 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((31 : ℕ) : ℝ) + 0.627758 ≤ 31.627758))).trans ?_
    exact (log_le_num (z := 31.627758) 3 0.454037 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.454033 : ℝ) ≤ (3 : ℕ) + 0.454033).trans
      ((le_log_num (z := 31.627751) 3 0.454033 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (31.627751 : ℝ) ≤ (31 : ℕ) + 0.627751).trans (le_log_num (z := ((54419993756467 : ℕ) : ℝ)) 31 0.627751 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p12 : ghatYbook (1e58 : ℝ) ((326519962538803 : ℕ) : ℝ) ≤ 0.00000352992 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 34.112661) (b₁ := 35.498955) (b₂ := 11.906062)
    (ρ := 0.912649) (c₁ := 3.509142) (c₂ := 3.509138) (s₁ := 2.643729) (s₂ := 25554620)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((326519962538803 : ℕ) : ℝ)) 34 0.112661 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((326519962538803 : ℕ) : ℝ)) 35 0.498955 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (11.906062 : ℝ) ≤ (11 : ℕ) + 0.906062).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((326519962538803 : ℕ) : ℝ))) 11 0.906062 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 35.498955 / (2 * 11.906062)) 0 0.912649 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((326519962538803 : ℕ) : ℝ)) 33 0.419514 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((33 : ℕ) : ℝ) + 0.419514 ≤ 33.419514))).trans ?_
    exact (log_le_num (z := 33.419514) 3 0.509142 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.509138 : ℝ) ≤ (3 : ℕ) + 0.509138).trans
      ((le_log_num (z := 33.419511) 3 0.509138 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (33.419511 : ℝ) ≤ (33 : ℕ) + 0.419511).trans (le_log_num (z := ((326519962538803 : ℕ) : ℝ)) 33 0.419511 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p13 : ghatYbook (1e58 : ℝ) ((1959119775232819 : ℕ) : ℝ) ≤ 0.00000159694 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 35.904464) (b₁ := 37.290715) (b₂ := 10.114303)
    (ρ := 1.045025) (c₁ := 3.561369) (c₂ := 3.561365) (s₁ := 2.659365) (s₂ := 62595780)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((1959119775232819 : ℕ) : ℝ)) 35 0.904464 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((1959119775232819 : ℕ) : ℝ)) 37 0.290715 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (10.114303 : ℝ) ≤ (10 : ℕ) + 0.114303).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((1959119775232819 : ℕ) : ℝ))) 10 0.114303 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 37.290715 / (2 * 10.114303)) 1 0.045025 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((1959119775232819 : ℕ) : ℝ)) 35 0.211273 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((35 : ℕ) : ℝ) + 0.211273 ≤ 35.211273))).trans ?_
    exact (log_le_num (z := 35.211273) 3 0.561369 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.561365 : ℝ) ≤ (3 : ℕ) + 0.561365).trans
      ((le_log_num (z := 35.21127) 3 0.561365 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (35.21127 : ℝ) ≤ (35 : ℕ) + 0.21127).trans (le_log_num (z := ((1959119775232819 : ℕ) : ℝ)) 35 0.21127 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p14 : ghatYbook (1e58 : ℝ) ((11754718651396915 : ℕ) : ℝ) ≤ 0.000000727327 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 37.696187) (b₁ := 39.082474) (b₂ := 8.322543)
    (ρ := 1.208361) (c₁ := 3.611004) (c₂ := 3.610998) (s₁ := 2.674193) (s₂ := 153327700)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((11754718651396915 : ℕ) : ℝ)) 37 0.696187 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((11754718651396915 : ℕ) : ℝ)) 39 0.082474 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (8.322543 : ℝ) ≤ (8 : ℕ) + 0.322543).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((11754718651396915 : ℕ) : ℝ))) 8 0.322543 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 39.082474 / (2 * 8.322543)) 1 0.208361 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((11754718651396915 : ℕ) : ℝ)) 37 0.003033 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((37 : ℕ) : ℝ) + 0.003033 ≤ 37.003033))).trans ?_
    exact (log_le_num (z := 37.003033) 3 0.611004 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.610998 : ℝ) ≤ (3 : ℕ) + 0.610998).trans
      ((le_log_num (z := 37.00303) 3 0.610998 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (37.00303 : ℝ) ≤ (37 : ℕ) + 0.00303).trans (le_log_num (z := ((11754718651396915 : ℕ) : ℝ)) 37 0.00303 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_p15 : ghatYbook (1e58 : ℝ) ((70528311908381491 : ℕ) : ℝ) ≤ 0.000000334906 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 39.487939) (b₁ := 40.874269) (b₂ := 6.530784)
    (ρ := 1.418122) (c₁ := 3.658293) (c₂ := 3.658284) (s₁ := 2.688289) (s₂ := 375574600)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((70528311908381491 : ℕ) : ℝ)) 39 0.487939 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((70528311908381491 : ℕ) : ℝ)) 40 0.874269 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (6.530784 : ℝ) ≤ (6 : ℕ) + 0.530784).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((70528311908381491 : ℕ) : ℝ))) 6 0.530784 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 40.874269 / (2 * 6.530784)) 1 0.418122 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((70528311908381491 : ℕ) : ℝ)) 38 0.794811 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((38 : ℕ) : ℝ) + 0.794811 ≤ 38.794811))).trans ?_
    exact (log_le_num (z := 38.794811) 3 0.658293 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.658284 : ℝ) ≤ (3 : ℕ) + 0.658284).trans
      ((le_log_num (z := 38.794789) 3 0.658284 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (38.794789 : ℝ) ≤ (38 : ℕ) + 0.794789).trans (le_log_num (z := ((70528311908381491 : ℕ) : ℝ)) 38 0.794789 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem c8_gt : ghatYbook (1e58 : ℝ) ((82861350433499550 : ℕ) : ℝ) ≤ 0.000000312578 := by
  refine ghatY_le_num (u := 21544320000000000000) (a₁ := 39.649098) (b₁ := 41.035388) (b₂ := 6.369629)
    (ρ := 1.440115) (c₁ := 3.66244) (c₂ := 3.66243) (s₁ := 2.689524) (s₂ := 407090100)
    (t₁ := 0.0000000002154437) (h₁ := 0.00000009177179) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · exact (log_le_num (z := 2 * ((82861350433499550 : ℕ) : ℝ)) 39 0.649098 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (log_le_num (z := 8 * ((82861350433499550 : ℕ) : ℝ)) 41 0.035388 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · exact (by norm_num : (6.369629 : ℝ) ≤ (6 : ℕ) + 0.369629).trans
      (le_log_num (z := 9 * 21544320000000000000 / (4.008 * ((82861350433499550 : ℕ) : ℝ))) 6 0.369629 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact (log_le_num (z := 1 + 41.035388 / (2 * 6.369629)) 1 0.440115 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (Real.log_le_log (Real.log_pos (by norm_num))
      ((log_le_num (z := ((82861350433499550 : ℕ) : ℝ)) 38 0.956009 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num : ((38 : ℕ) : ℝ) + 0.956009 ≤ 38.956009))).trans ?_
    exact (log_le_num (z := 38.956009) 3 0.66244 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
  · refine (by norm_num : (3.66243 : ℝ) ≤ (3 : ℕ) + 0.66243).trans
      ((le_log_num (z := 38.955944) 3 0.66243 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) ?_))
    exact (by norm_num : (38.955944 : ℝ) ≤ (38 : ℕ) + 0.955944).trans (le_log_num (z := ((82861350433499550 : ℕ) : ℝ)) 38 0.955944 (by norm_num) (by norm_num) (by unfold taylor6; norm_num))
  · exact rpow_neg_sixth_le (by norm_num) (by norm_num)
  · exact (hfun_le_num (sq := 11.5564) (by norm_num) ((log_le_num (z := 1e58) 133 0.549938 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans
      (by norm_num : ((133 : ℕ) : ℝ) + 0.549938 ≤ 133.549938)) (by norm_num) (by norm_num)
      (rpow_neg_sixth_le (t := 0.0000000002154437) (by norm_num) (by norm_num))).trans (by norm_num)

theorem cell8 {x : ℝ} (hx1 : (490000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ∃ r₂ : ℕ, 150000 < r₂ ∧ (20000 * (r₂ : ℝ)) ^ 2 ≤ x / 784 ∧
      2 * (r₂ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ) ∧ (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6 ∧
      2.16e20 * r₂ ≤ 670 * (x / 49) ∧ cLbook (r₂ - 1) ≤ Dxbook x ∧ Mexprbook x r₂ ≤ 1.007 := by
  have hx : 4.9e26 ≤ x := le_trans (by norm_num) hx1
  have hL₀x : (137.441754 : ℝ) ≤ Real.log x := (by norm_num : (137.441754 : ℝ) ≤ (137 : ℕ) + 0.441754).trans
    ((le_log_num (z := 490000000000000000000000000000000000000000000000000000000000) 137 0.441754 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (Real.log_le_log (by norm_num) hx1))
  have hL₁x : Real.log x ≤ (234.150331 : ℝ) := (Real.log_le_log (by linarith) hx2).trans
    ((log_le_num (z := 490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 234 0.150331 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num))
  obtain ⟨c1, c2, c3, c4, c5⟩ := cell_conditions (X := 490000000000000000000000000000000000000000000000000000000000) (ℓr := 39.649098) (L₀ := 137.441754)
    (r₂ := 82861350433499550) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((log_le_num (z := 2 * ((82861350433499550 : ℕ) : ℝ)) 39 0.649098 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)) (by norm_num) hL₀x
  refine ⟨82861350433499550, by norm_num, c1, c2, c3, c4, c5, ?_⟩
  refine cell_bound (Y := 1e58) (L₀ := 137.441754) (L₁ := 234.150331) (cl0 := 14.611549) (clt := 41.649091)
    (G0 := 0.0510358) (Gt := 0.000000312578) (sD' := 1.30492) (τ' := 95.96147) (k := 16)
    (fun i => [150001, 900007, 5400043, 32400259, 194401555, 1166409331, 6998455987, 41990735923, 251944415539, 1511666493235, 9069998959411, 54419993756467, 326519962538803, 1959119775232819, 11754718651396915, 70528311908381491, 82861350433499550].getD i 0) (fun i => ([0.0510357, 0.0225428, 0.0101703, 0.00461494, 0.0020932, 0.000947079, 0.000427341, 0.000192373, 0.0000864537, 0.0000388184, 0.00001743, 0.00000783459, 0.00000352992, 0.00000159694, 0.000000727327, 0.000000334906] : List ℝ).getD i 0)
    (fun i => ([1.791781, 1.79178, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 0.161156] : List ℝ).getD i 0) hx (by norm_num)
    (by rw [show (49 : ℝ) = 49 from rfl, le_div_iff₀ (by norm_num)]; linarith) (by norm_num) hL₀x hL₁x
    rfl rfl (by intro i hi; interval_cases i <;> decide)
    ((by norm_num : ((82861350433499550 : ℕ) : ℝ) ≤ 21544320000000000000 / 6).trans (by
      have := le_rpow_third (Y := (1e58 : ℝ)) (u := 21544320000000000000) (by norm_num) (by norm_num); linarith))
    (by intro i hi; interval_cases i
        · exact c8_p0
        · exact c8_p1
        · exact c8_p2
        · exact c8_p3
        · exact c8_p4
        · exact c8_p5
        · exact c8_p6
        · exact c8_p7
        · exact c8_p8
        · exact c8_p9
        · exact c8_p10
        · exact c8_p11
        · exact c8_p12
        · exact c8_p13
        · exact c8_p14
        · exact c8_p15
      )
    (by intro i hi; interval_cases i
        · show Real.log (((900007 : ℕ) : ℝ) / ((150001 : ℕ) : ℝ)) ≤ 1.791781
          exact (log_le_num (z := ((900007 : ℕ) : ℝ) / ((150001 : ℕ) : ℝ)) 1 0.791781 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((5400043 : ℕ) : ℝ) / ((900007 : ℕ) : ℝ)) ≤ 1.79178
          exact (log_le_num (z := ((5400043 : ℕ) : ℝ) / ((900007 : ℕ) : ℝ)) 1 0.79178 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((32400259 : ℕ) : ℝ) / ((5400043 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((32400259 : ℕ) : ℝ) / ((5400043 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((194401555 : ℕ) : ℝ) / ((32400259 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((194401555 : ℕ) : ℝ) / ((32400259 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((1166409331 : ℕ) : ℝ) / ((194401555 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((1166409331 : ℕ) : ℝ) / ((194401555 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((6998455987 : ℕ) : ℝ) / ((1166409331 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((6998455987 : ℕ) : ℝ) / ((1166409331 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((41990735923 : ℕ) : ℝ) / ((6998455987 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((41990735923 : ℕ) : ℝ) / ((6998455987 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((251944415539 : ℕ) : ℝ) / ((41990735923 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((251944415539 : ℕ) : ℝ) / ((41990735923 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((1511666493235 : ℕ) : ℝ) / ((251944415539 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((1511666493235 : ℕ) : ℝ) / ((251944415539 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((9069998959411 : ℕ) : ℝ) / ((1511666493235 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((9069998959411 : ℕ) : ℝ) / ((1511666493235 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((54419993756467 : ℕ) : ℝ) / ((9069998959411 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((54419993756467 : ℕ) : ℝ) / ((9069998959411 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((326519962538803 : ℕ) : ℝ) / ((54419993756467 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((326519962538803 : ℕ) : ℝ) / ((54419993756467 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((1959119775232819 : ℕ) : ℝ) / ((326519962538803 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((1959119775232819 : ℕ) : ℝ) / ((326519962538803 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((11754718651396915 : ℕ) : ℝ) / ((1959119775232819 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((11754718651396915 : ℕ) : ℝ) / ((1959119775232819 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((70528311908381491 : ℕ) : ℝ) / ((11754718651396915 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((70528311908381491 : ℕ) : ℝ) / ((11754718651396915 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((82861350433499550 : ℕ) : ℝ) / ((70528311908381491 : ℕ) : ℝ)) ≤ 0.161156
          exact (log_le_num (z := ((82861350433499550 : ℕ) : ℝ) / ((70528311908381491 : ℕ) : ℝ)) 0 0.161156 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
      )
    c8_g0 c8_gt
    (cL_le (by have h := (log_le_num (z := 2 * (((150000 : ℕ) : ℝ) + 1)) 12 0.611549 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)); norm_num at h ⊢; linarith))
    (le_cL_pred (by norm_num) (by have h := (le_log_num (z := 2 * ((82861350433499550 : ℕ) : ℝ)) 39 0.649091 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)); norm_num at h ⊢; linarith))
    (by norm_num) c5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ,
      List.getD_cons_zero]; norm_num)

/-- The block chain of cell 8, for every `y ≥ Y_8` (used for `y ≥ 10¹⁰⁰`). -/
theorem chain8 {y : ℝ} (hy : (1e58 : ℝ) ≤ y) :
    ∑ n ∈ Finset.Ico (150001 : ℕ) 82861350433499550, ghatYbook y n * Real.log (((n : ℝ) + 1) / n) ≤ 0.165166588766518519 := by
  have h := chain_le (Y := 1e58) (k := 16) (fun i => [150001, 900007, 5400043, 32400259, 194401555, 1166409331, 6998455987, 41990735923, 251944415539, 1511666493235, 9069998959411, 54419993756467, 326519962538803, 1959119775232819, 11754718651396915, 70528311908381491, 82861350433499550].getD i 0)
    (fun i => ([0.0510357, 0.0225428, 0.0101703, 0.00461494, 0.0020932, 0.000947079, 0.000427341, 0.000192373, 0.0000864537, 0.0000388184, 0.00001743, 0.00000783459, 0.00000352992, 0.00000159694, 0.000000727327, 0.000000334906] : List ℝ).getD i 0) (fun i => ([1.791781, 1.79178, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 1.791779, 0.161156] : List ℝ).getD i 0)
    (by norm_num) hy (by decide) (by intro i hi; interval_cases i <;> decide)
    ((by norm_num : ((82861350433499550 : ℕ) : ℝ) ≤ 21544320000000000000 / 6).trans (by
      have := le_rpow_third (Y := (1e58 : ℝ)) (u := 21544320000000000000) (by norm_num) (by norm_num); linarith))
    (by intro i hi; interval_cases i
        · exact c8_p0
        · exact c8_p1
        · exact c8_p2
        · exact c8_p3
        · exact c8_p4
        · exact c8_p5
        · exact c8_p6
        · exact c8_p7
        · exact c8_p8
        · exact c8_p9
        · exact c8_p10
        · exact c8_p11
        · exact c8_p12
        · exact c8_p13
        · exact c8_p14
        · exact c8_p15
      )
    (by intro i hi; interval_cases i
        · show Real.log (((900007 : ℕ) : ℝ) / ((150001 : ℕ) : ℝ)) ≤ 1.791781
          exact (log_le_num (z := ((900007 : ℕ) : ℝ) / ((150001 : ℕ) : ℝ)) 1 0.791781 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((5400043 : ℕ) : ℝ) / ((900007 : ℕ) : ℝ)) ≤ 1.79178
          exact (log_le_num (z := ((5400043 : ℕ) : ℝ) / ((900007 : ℕ) : ℝ)) 1 0.79178 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((32400259 : ℕ) : ℝ) / ((5400043 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((32400259 : ℕ) : ℝ) / ((5400043 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((194401555 : ℕ) : ℝ) / ((32400259 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((194401555 : ℕ) : ℝ) / ((32400259 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((1166409331 : ℕ) : ℝ) / ((194401555 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((1166409331 : ℕ) : ℝ) / ((194401555 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((6998455987 : ℕ) : ℝ) / ((1166409331 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((6998455987 : ℕ) : ℝ) / ((1166409331 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((41990735923 : ℕ) : ℝ) / ((6998455987 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((41990735923 : ℕ) : ℝ) / ((6998455987 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((251944415539 : ℕ) : ℝ) / ((41990735923 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((251944415539 : ℕ) : ℝ) / ((41990735923 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((1511666493235 : ℕ) : ℝ) / ((251944415539 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((1511666493235 : ℕ) : ℝ) / ((251944415539 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((9069998959411 : ℕ) : ℝ) / ((1511666493235 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((9069998959411 : ℕ) : ℝ) / ((1511666493235 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((54419993756467 : ℕ) : ℝ) / ((9069998959411 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((54419993756467 : ℕ) : ℝ) / ((9069998959411 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((326519962538803 : ℕ) : ℝ) / ((54419993756467 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((326519962538803 : ℕ) : ℝ) / ((54419993756467 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((1959119775232819 : ℕ) : ℝ) / ((326519962538803 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((1959119775232819 : ℕ) : ℝ) / ((326519962538803 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((11754718651396915 : ℕ) : ℝ) / ((1959119775232819 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((11754718651396915 : ℕ) : ℝ) / ((1959119775232819 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((70528311908381491 : ℕ) : ℝ) / ((11754718651396915 : ℕ) : ℝ)) ≤ 1.791779
          exact (log_le_num (z := ((70528311908381491 : ℕ) : ℝ) / ((11754718651396915 : ℕ) : ℝ)) 1 0.791779 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
        · show Real.log (((82861350433499550 : ℕ) : ℝ) / ((70528311908381491 : ℕ) : ℝ)) ≤ 0.161156
          exact (log_le_num (z := ((82861350433499550 : ℕ) : ℝ) / ((70528311908381491 : ℕ) : ℝ)) 0 0.161156 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)).trans (by norm_num)
      )
  refine le_trans h (le_of_eq ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
  norm_num

-- NumericsAsymp body

/-- `R_{y,2n} ≤ 0.6628` when `n⁴ ≤ y`. -/
theorem R_le_of_pow_four {y n : ℝ} (hy : 0 < y) (hn : 1 ≤ n) (hny : n ^ 4 ≤ y) :
    Rbook y (2 * n) ≤ 0.6628 := by
  have hn0 : 0 < n := by linarith
  have hY : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have hY3 : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  set B := 9 * y ^ (1 / 3 : ℝ) / (4.008 * n) with hB
  have hB0 : 0 < B := by positivity
  -- `8n ≤ B³`
  have hB3 : 8 * n ≤ B ^ 3 := by
    have e : B ^ 3 = 729 * y / (4.008 ^ 3 * n ^ 3) := by
      simp only [hB]; rw [div_pow, mul_pow, mul_pow, hY3]; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hn0 4]
  have hB1 : 1 < B := by
    by_contra h; push Not at h
    have : B ^ 3 ≤ 1 := pow_le_one₀ hB0.le h
    linarith
  have hlB : 0 < Real.log B := Real.log_pos hB1
  have h8 : Real.log (8 * n) ≤ 3 * Real.log B := by
    have := Real.log_le_log (by positivity) hB3
    rw [Real.log_pow] at this; push_cast at this; linarith
  unfold Rbook
  rw [show 4 * (2 * n) = 8 * n by ring,
    show 9 * y ^ (1 / 3 : ℝ) / (2.004 * (2 * n)) = B by rw [hB]; ring]
  have hq : Real.log (8 * n) / (2 * Real.log B) ≤ 1.5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hq0 : 0 ≤ Real.log (8 * n) / (2 * Real.log B) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hl : Real.log (1 + Real.log (8 * n) / (2 * Real.log B)) ≤ Real.log 2.5 :=
    Real.log_le_log (by linarith) (by linarith)
  have h25 : Real.log 2.5 ≤ 0.9164 := by
    have := log_le_num (z := 2.5) 0 0.9164 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num at this ⊢; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Crude bound for large levels: `ĝ(y, n) ≤ 2 n^{-1/4} + 1.398 (3.8 y^{-1/6} + h(y))` for
`8·10¹⁶ ≤ n`, `n⁴ ≤ y`, `y ≥ 10¹⁰⁰`. -/
theorem ghatY_le_asym {y n : ℝ} (hy : 1e100 ≤ y) (hn : 8e16 ≤ n) (hny : n ^ 4 ≤ y) :
    ghatYbook y n ≤ 2 * n ^ (-1 / 4 : ℝ) + 1.398 * (3.8 * y ^ (-1 / 6 : ℝ) + hfunbook y) := by
  have hy0 : 0 < y := by linarith
  have hn0 : 0 < n := by linarith
  set t := n ^ (1 / 16 : ℝ) with ht_def
  have ht0 : 0 < t := by positivity
  have ht16 : t ^ 16 = n := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have ht11 : 11 ≤ t := by
    by_contra h; push Not at h
    have : t ^ 16 < 11 ^ 16 := by gcongr
    rw [ht16] at this; norm_num at this; linarith
  have hn8 : n ^ (1 / 8 : ℝ) = t ^ 2 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hn4 : n ^ (-1 / 4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]; norm_num
  -- logarithms
  have hlog2n : Real.log (2 * n) ≤ 8.73 * t ^ 2 := by
    have h := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 * n by positivity) (show (0:ℝ) < 1 / 8 by norm_num)
    rw [Real.mul_rpow (by norm_num) hn0.le, hn8] at h
    have h2 : (2:ℝ) ^ (1 / 8 : ℝ) ≤ 1.0906 := by
      rw [show (1.0906 : ℝ) = ((1.0906 : ℝ) ^ (8:ℕ)) ^ (1 / 8 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have : (2:ℝ) ^ (1 / 8 : ℝ) * t ^ 2 / (1 / 8) ≤ 8.73 * t ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg t]
    linarith
  have hlogn : Real.log n ≤ 8 * t ^ 2 := by
    have h := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 1 / 8 by norm_num)
    rw [hn8] at h; linarith
  have hlogn39 : 38.9 ≤ Real.log n := by
    have := le_log_num (z := 8e16) 38 0.9 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    have := Real.log_le_log (by norm_num) hn
    norm_num at *; linarith
  have hll : 3.6 ≤ Real.log (Real.log n) := by
    have := le_log_num (z := 38.9) 3 0.6 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    have := Real.log_le_log (by norm_num) hlogn39
    norm_num at *; linarith
  have hll2 : Real.log (Real.log n) ≤ 8 * t ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith); linarith
  have hF : FrbookGamma n ≤ 14.4 * t ^ 2 := by
    unfold FrbookGamma
    have hg := exp_gamma_le_sharp
    have h1 : rexp Real.eulerMascheroniConstant * Real.log (Real.log n) ≤ 1.7882 * (8 * t ^ 2) :=
      mul_le_mul hg hll2 (by linarith) (by norm_num)
    have h2 : 2.50637 / Real.log (Real.log n) ≤ 0.7 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have hFpos : 0 < FrbookGamma n := Fr_pos (by linarith)
  have hsF : √(FrbookGamma n) ≤ 3.795 * t := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs2n : 1.414 * t ^ 8 ≤ √(2 * n) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← ht16]; nlinarith [pow_pos ht0 16]
  have hR := R_le_of_pow_four hy0 (by linarith) hny
  have hR0 : 0 ≤ Rbook y (2 * n) := by
    have h6 : 6 * n ≤ y ^ (1 / 3 : ℝ) := le_rpow_third (by positivity) (by
      have : 216 * n ^ 3 ≤ n ^ 4 := by
        have : (216:ℝ) ≤ n := by linarith
        nlinarith [pow_pos hn0 3]
      nlinarith)
    exact R_nonneg (by linarith) (by linarith)
  have hl2n0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hA : (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511 ≤ 22 * t ^ 3 := by
    have h1 : Rbook y (2 * n) * Real.log (2 * n) ≤ 0.6628 * (8.73 * t ^ 2) :=
      mul_le_mul hR hlog2n hl2n0 (by norm_num)
    have h2 := mul_le_mul (add_le_add_right h1 0.8764) hsF (Real.sqrt_nonneg _) (by positivity)
    nlinarith [pow_pos ht0 3]
  have hA' : ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511) / √(2 * n) ≤
      1.415 * (t ^ 4)⁻¹ := by
    have hpos : 0 < 1.414 * t ^ 8 := by positivity
    have hnum0 : 0 ≤ (Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511 := by
      have := mul_nonneg hR0 hl2n0; positivity
    calc ((Rbook y (2 * n) * Real.log (2 * n) + 0.8764) * √(FrbookGamma n) + 2.511) / √(2 * n)
        ≤ 22 * t ^ 3 / (1.414 * t ^ 8) := div_le_div₀ (by positivity) hA hpos hs2n
      _ ≤ 1.415 * (t ^ 4)⁻¹ := by
          rw [div_le_iff₀ hpos]
          have : 22 * t ^ 3 ≤ 1.415 * 1.414 * t ^ 4 := by nlinarith [pow_pos ht0 3]
          have e : 1.415 * (t ^ 4)⁻¹ * (1.414 * t ^ 8) = 1.415 * 1.414 * t ^ 4 := by
            field_simp
          rw [e]; exact this
  have hL : Lgbook (2 * n) / n ≤ 0.005 * (t ^ 4)⁻¹ := by
    unfold Lgbook
    rw [show 2 * n / 2 = n by ring]
    have h1 : FrbookGamma n * (13 / 4 * Real.log (2 * n) + 7.82) ≤ 14.4 * t ^ 2 * (13 / 4 * (8.73 * t ^ 2) + 7.82) :=
      mul_le_mul hF (by linarith) (by positivity) (by positivity)
    have ht2 : (121:ℝ) ≤ t ^ 2 := by nlinarith
    have hpoly : 14.4 * t ^ 2 * (13 / 4 * (8.73 * t ^ 2) + 7.82) + 13.66 * (8.73 * t ^ 2) + 37.55 ≤
        412 * t ^ 4 := by
      have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [e]; nlinarith [ht2]
    have hnum : FrbookGamma n * (13 / 4 * Real.log (2 * n) + 7.82) + 13.66 * Real.log (2 * n) + 37.55 ≤
        412 * t ^ 4 := by linarith
    rw [div_le_iff₀ hn0]
    have e : 0.005 * (t ^ 4)⁻¹ * n = 0.005 * t ^ 12 := by rw [← ht16]; field_simp
    rw [e]
    have : 412 * t ^ 4 ≤ 0.005 * t ^ 12 := by
      have h8 : (82400 : ℝ) ≤ t ^ 8 := by
        have : (11:ℝ) ^ 8 ≤ t ^ 8 := by gcongr
        norm_num at this; linarith
      have h412 : 412 ≤ 0.005 * t ^ 8 := by linarith
      calc 412 * t ^ 4 ≤ 0.005 * t ^ 8 * t ^ 4 := mul_le_mul_of_nonneg_right h412 (pow_pos ht0 4).le
        _ = 0.005 * t ^ 12 := by ring
    linarith
  have hgx : gxbook y n ≤ 1.42 * (t ^ 4)⁻¹ + 3.8 * y ^ (-1 / 6 : ℝ) := by
    unfold gxbook; linarith
  have hε : 17 * (670 / n) ^ 3 / 3 ≤ 0.01 * (t ^ 4)⁻¹ := by
    rw [← ht16]
    have e : 17 * (670 / t ^ 16) ^ 3 / 3 = 17 * 670 ^ 3 / 3 * ((t ^ 4)⁻¹ * (t ^ 44)⁻¹) := by
      field_simp
    rw [e]
    have h44 : (17 * 670 ^ 3 / 3 : ℝ) * (t ^ 44)⁻¹ ≤ 0.01 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : (11:ℝ) ^ 44 ≤ t ^ 44 := by gcongr
      norm_num at this ⊢; nlinarith
    have : 0 ≤ (t ^ 4)⁻¹ := by positivity
    nlinarith
  have hh0 : 0 ≤ hfunbook y := hfun_nonneg (by linarith)
  have hmax : max (gxbook y n) (hfunbook y) ≤ gxbook y n + hfunbook y := by
    have : 0 ≤ gxbook y n := by
      unfold gxbook
      have := mul_nonneg hR0 hl2n0
      have : 0 ≤ Lgbook (2 * n) / n := by
        unfold Lgbook; rw [show 2 * n / 2 = n by ring]
        have : 0 ≤ FrbookGamma n * (13 / 4 * Real.log (2 * n) + 7.82) := mul_nonneg hFpos.le (by positivity)
        positivity
      positivity
    exact max_le (by linarith) (by linarith)
  unfold ghatYbook
  rw [hn4]
  have h1 := mul_le_mul_of_nonneg_left hmax (show (0:ℝ) ≤ 1.398 by norm_num)
  have hinv : 0 ≤ (t ^ 4)⁻¹ := by positivity
  linarith [hgx, hε]

/-- `n^{-1/4} log((n+1)/n) ≤ 7 ((n-1)^{-1/4} - n^{-1/4})` for `n ≥ 2`. -/
theorem quarter_term_le {n : ℝ} (hn : 2 ≤ n) :
    n ^ (-1 / 4 : ℝ) * Real.log ((n + 1) / n) ≤ 7 * ((n - 1) ^ (-1 / 4 : ℝ) - n ^ (-1 / 4 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  set a := n ^ (-1 / 4 : ℝ) with ha
  set b := (n - 1) ^ (-1 / 4 : ℝ) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha4 : a ^ 4 = n⁻¹ := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num; rw [Real.rpow_neg_one]
  have hb4 : b ^ 4 = (n - 1)⁻¹ := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; norm_num; rw [Real.rpow_neg_one]
  have hlog : Real.log ((n + 1) / n) ≤ a ^ 4 := by
    rw [ha4]
    have := Real.log_le_sub_one_of_pos (show 0 < (n + 1) / n by positivity)
    have e : (n + 1) / n - 1 = n⁻¹ := by field_simp; ring
    linarith
  -- `b⁴ - a⁴ ≥ a⁸` and `b⁴ ≤ 2 a⁴`
  have h1 : a ^ 8 ≤ b ^ 4 - a ^ 4 := by
    rw [hb4, ha4, show a ^ 8 = (a ^ 4) ^ 2 by ring, ha4]
    rw [inv_pow, ← sub_nonneg]
    have : (n - 1)⁻¹ - n⁻¹ - (n ^ 2)⁻¹ = 1 / (n ^ 2 * (n - 1)) := by field_simp; ring
    rw [this]; positivity
  have h2 : b ^ 4 ≤ 2 * a ^ 4 := by
    rw [hb4, ha4, inv_le_iff_one_le_mul₀ hn1]
    field_simp; nlinarith
  have hab : a ≤ b := by
    by_contra h; push Not at h
    have : b ^ 4 < a ^ 4 := by gcongr
    nlinarith [pow_pos ha0 8]
  -- `b ≤ 1.19 a`, so `b³ ≤ 1.69 a³`
  have h3 : b ≤ 1.19 * a := by
    by_contra h; push Not at h
    have : (1.19 * a) ^ 4 < b ^ 4 := by gcongr
    nlinarith [pow_pos ha0 4]
  have h4 : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 6.73 * a ^ 3 := by
    have hb1 : b ^ 2 ≤ (1.19 * a) ^ 2 := pow_le_pow_left₀ hb0.le h3 2
    have hb3 : b ^ 3 ≤ (1.19 * a) ^ 3 := pow_le_pow_left₀ hb0.le h3 3
    nlinarith [pow_pos ha0 2, pow_pos ha0 3]
  have h5 : a ^ 8 ≤ (b - a) * (6.73 * a ^ 3) := by
    have e : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
    have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hab)
    linarith
  have h6 : a ^ 5 ≤ 6.73 * (b - a) := by
    have ha3 : 0 < a ^ 3 := by positivity
    have : a ^ 5 * a ^ 3 ≤ 6.73 * (b - a) * a ^ 3 := by nlinarith
    exact le_of_mul_le_mul_right this ha3
  calc a * Real.log ((n + 1) / n) ≤ a * a ^ 4 := mul_le_mul_of_nonneg_left hlog ha0.le
    _ = a ^ 5 := by ring
    _ ≤ 7 * (b - a) := by nlinarith [sub_nonneg.2 hab]

theorem sum_quarter_le {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ico N M, (n : ℝ) ^ (-1 / 4 : ℝ) * Real.log (((n : ℝ) + 1) / n) ≤
      7 * (((N : ℝ) - 1) ^ (-1 / 4 : ℝ) - ((M : ℝ) - 1) ^ (-1 / 4 : ℝ)) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hN.trans hk
    have := quarter_term_le hk2
    push_cast
    rw [show (k : ℝ) + 1 - 1 = k by ring]
    linarith

/-- `(s + c)^k e^{-ps} ≤ (s₁ + c)^k e^{-p s₁}` for `s ≥ s₁`, if `k ≤ p (s₁ + c)`. -/
theorem pow_mul_exp_le {c k p s₁ s : ℝ} (hp : 0 < p) (hc : 0 < s₁ + c)
    (hks : k ≤ p * (s₁ + c)) (hs : s₁ ≤ s) :
    (s + c) ^ k * rexp (-p * s) ≤ (s₁ + c) ^ k * rexp (-p * s₁) := by
  have hA := antitoneOn_mul_exp_neg (Q := fun s => (s + c) ^ k)
    (Q' := fun s => k * (s + c) ^ (k - 1)) (s₁ := s₁) (s₂ := s) (p := p)
    (fun u hu => by
      have h := ((hasDerivAt_id u).add_const c).rpow_const (p := k) (Or.inl (by
        have := hu.1; simp only [id]; linarith))
      convert h using 1
      · ext y; simp
      · simp)
    (fun u hu => by
      have hu0 : 0 < u + c := by linarith [hu.1]
      have e : (u + c) ^ k = (u + c) * (u + c) ^ (k - 1) := by
        have := Real.rpow_add hu0 1 (k - 1)
        rw [Real.rpow_one, show 1 + (k - 1) = k by ring] at this
        exact this
      rw [e]
      have : 0 ≤ (u + c) ^ (k - 1) := by positivity
      have : k ≤ p * (u + c) := by nlinarith [hu.1]
      nlinarith)
  exact hA ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs

theorem exp_neg_le_num {u : ℝ} (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (hu : (n : ℝ) + f ≤ u) :
    rexp (-u) ≤ 1 / (2.7182818283 ^ n * taylor6 f) := by
  have h := exp_ge_aux n h0
  have hpos : 0 < 2.7182818283 ^ n * taylor6 f := by unfold taylor6; positivity
  rw [Real.exp_neg, le_div_iff₀ hpos, ← div_eq_inv_mul, div_le_one (Real.exp_pos _)]
  exact h.trans (Real.exp_le_exp.2 hu)

/-! ## `y ≥ 10¹⁰⁰` -/

/-- `Ξ(y) = 3.8 y^{-1/6} + h(y)` is negligible: `(L + 3.9) Ξ(y) ≤ 10⁻¹⁰`, `L = log y ≥ 230.25`. -/
theorem Xi_le {y : ℝ} (hy : 1e100 ≤ y) :
    (Real.log y + 3.9) * (3.8 * y ^ (-1 / 6 : ℝ) + hfunbook y) ≤ 1e-10 := by
  have hy0 : 0 < y := by linarith
  set L := Real.log y with hL
  have hL230 : 230.25 ≤ L := by
    have := le_log_num (z := 1e100) 230 0.25 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    have := Real.log_le_log (by norm_num) hy
    norm_num at *; linarith
  set E := rexp (-(1 / 6) * L) with hE_def
  have hE0 : 0 < E := Real.exp_pos _
  have e6 : y ^ (-1 / 6 : ℝ) = E := by
    rw [Real.rpow_def_of_pos hy0, ← hL, hE_def]; congr 1; ring
  have e3 : y ^ (-1 / 3 : ℝ) = E * E := by
    rw [Real.rpow_def_of_pos hy0, ← hL, hE_def, ← Real.exp_add]; congr 1; ring
  set W := L + 3.9 with hW
  have hW0 : 100 ≤ W := by linarith
  have hEv : rexp (-(1 / 6) * 230.25) ≤ 2.2e-17 := by
    have := exp_neg_le_num (u := 1 / 6 * 230.25) 38 0.375 (by norm_num) (by norm_num)
    rw [show -(1 / 6 : ℝ) * 230.25 = -(1 / 6 * 230.25) by ring]
    refine this.trans ?_
    rw [div_le_iff₀ (by unfold taylor6; positivity)]; unfold taylor6; norm_num
  have hm52 := pow_mul_exp_le (c := 3.9) (k := 5 / 2) (p := 1 / 6) (s₁ := 230.25) (s := L)
    (by norm_num) (by norm_num) (by norm_num) hL230
  have hm1 := pow_mul_exp_le (c := 3.9) (k := 1) (p := 1 / 6) (s₁ := 230.25) (s := L)
    (by norm_num) (by norm_num) (by norm_num) hL230
  rw [Real.rpow_one, Real.rpow_one] at hm1
  rw [← hW, ← hE_def] at hm52 hm1
  have h52 : (230.25 + 3.9 : ℝ) ^ (5 / 2 : ℝ) ≤ 840000 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    have : √(230.25 + 3.9 : ℝ) ≤ 15.31 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hW52 : W ^ (5 / 2 : ℝ) * E ≤ 840000 * 2.2e-17 := by
    have := mul_le_mul h52 hEv (Real.exp_pos _).le (by norm_num)
    linarith
  have hW1 : W * E ≤ 234.15 * 2.2e-17 := by
    have := mul_le_mul_of_nonneg_left hEv (show (0:ℝ) ≤ 230.25 + 3.9 by norm_num)
    norm_num at hm1 this ⊢; linarith
  -- `W^{3/2}` and the pieces
  have hW32 : (1000 : ℝ) ≤ W ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have : (10 : ℝ) ≤ √W := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    nlinarith
  have hW52e : W ^ (5 / 2 : ℝ) = W * W ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have hLs : L ^ (3 / 2 : ℝ) ≤ W ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  unfold hfunbook
  rw [e6, e3, ← hL]
  -- `(W)(3.8E + 0.276 E L^{3/2} + 1234 E² L) ≤ 0.29 W^{5/2} E`
  have hL0 : 0 ≤ L := by linarith
  have hLs0 : 0 ≤ L ^ (3 / 2 : ℝ) := by positivity
  have t1 : 3.8 ≤ 0.004 * W ^ (3 / 2 : ℝ) := by linarith
  have t2 : 1234 * E * L ≤ 1e-11 * W ^ (3 / 2 : ℝ) := by
    have : E * L ≤ W * E := by nlinarith
    nlinarith
  have key : W * (3.8 * E + (0.276 * E * L ^ (3 / 2 : ℝ) + 1234 * (E * E) * L)) ≤
      0.29 * (W ^ (5 / 2 : ℝ) * E) := by
    rw [hW52e]
    have : 3.8 * E + (0.276 * E * L ^ (3 / 2 : ℝ) + 1234 * (E * E) * L) ≤
        0.29 * (W ^ (3 / 2 : ℝ) * E) := by
      have a1 : 3.8 * E ≤ 0.004 * W ^ (3 / 2 : ℝ) * E := mul_le_mul_of_nonneg_right t1 hE0.le
      have a2 : 0.276 * E * L ^ (3 / 2 : ℝ) ≤ 0.276 * E * W ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hLs (by positivity)
      have a3 : 1234 * (E * E) * L = (1234 * E * L) * E := by ring
      have a4 : (1234 * E * L) * E ≤ 1e-11 * W ^ (3 / 2 : ℝ) * E := mul_le_mul_of_nonneg_right t2 hE0.le
      nlinarith
    have hW0' : 0 ≤ W := by linarith
    calc W * (3.8 * E + (0.276 * E * L ^ (3 / 2 : ℝ) + 1234 * (E * E) * L))
        ≤ W * (0.29 * (W ^ (3 / 2 : ℝ) * E)) := mul_le_mul_of_nonneg_left this hW0'
      _ = 0.29 * (W * W ^ (3 / 2 : ℝ) * E) := by ring
  have : 0.29 * (W ^ (5 / 2 : ℝ) * E) ≤ 1e-10 := by nlinarith
  linarith

theorem Phi1_le {y : ℝ} (hy : 1e100 ≤ y) : (Real.log y + 3.9) * y ^ (-1 / 16 : ℝ) ≤ 1.4e-4 := by
  have hy0 : 0 < y := by linarith
  have hL230 : 230.25 ≤ Real.log y := by
    have := le_log_num (z := 1e100) 230 0.25 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    have := Real.log_le_log (by norm_num) hy
    norm_num at *; linarith
  have e : y ^ (-1 / 16 : ℝ) = rexp (-(1 / 16) * Real.log y) := by
    rw [Real.rpow_def_of_pos hy0]; congr 1; ring
  rw [e]
  have hm := pow_mul_exp_le (c := 3.9) (k := 1) (p := 1 / 16) (s₁ := 230.25) (s := Real.log y)
    (by norm_num) (by norm_num) (by norm_num) hL230
  rw [Real.rpow_one, Real.rpow_one] at hm
  have hEv : rexp (-(1 / 16) * 230.25) ≤ 5.7e-7 := by
    have := exp_neg_le_num (u := 1 / 16 * 230.25) 14 0.39 (by norm_num) (by norm_num)
    rw [show -(1 / 16 : ℝ) * 230.25 = -(1 / 16 * 230.25) by ring]
    refine this.trans ?_
    rw [div_le_iff₀ (by unfold taylor6; positivity)]; unfold taylor6; norm_num
  have := mul_le_mul_of_nonneg_left hEv (show (0:ℝ) ≤ 230.25 + 3.9 by norm_num)
  linarith

set_option maxHeartbeats 4000000 in
/-- **The numerics for `x ≥ 4.9·10¹⁰¹`** (`y ≥ 10¹⁰⁰`), with `r₂ = ⌊y^{1/4}⌋`. -/
theorem asymp_goal {x : ℝ} (hx : 4.9e101 ≤ x) : NumericsGoal x := by
  have hκ : (49 : ℝ) = 49 := rfl
  have hx0 : 0 < x := by linarith
  set y := x / 49 with hy_def
  have hy : 1e100 ≤ y := by rw [hy_def, hκ, le_div_iff₀ (by norm_num)]; linarith
  have hy0 : 0 < y := by linarith
  set q := y ^ (1 / 4 : ℝ) with hq_def
  have hq0 : 0 < q := by positivity
  have hq4 : q ^ 4 = y := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hq25 : 1e25 ≤ q := by
    by_contra h; push Not at h
    have : q ^ 4 < (1e25 : ℝ) ^ 4 := by gcongr
    rw [hq4] at this; norm_num at this; linarith
  set r₂ := ⌊q⌋₊ with hr₂_def
  have hr₂q : (r₂ : ℝ) ≤ q := Nat.floor_le hq0.le
  have hr₂q' : q / 2 ≤ r₂ := by
    have := Nat.lt_floor_add_one q; rw [← hr₂_def] at this; linarith
  have hr₂N : (82861350433499550 : ℝ) ≤ r₂ := by linarith
  have hr₂Nn : 82861350433499550 ≤ r₂ := by exact_mod_cast hr₂N
  have hr₂1 : 1 ≤ r₂ := by omega
  -- logs
  have hL230 : 230.25 ≤ Real.log y := by
    have := le_log_num (z := 1e100) 230 0.25 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    have := Real.log_le_log (by norm_num) hy
    norm_num at *; linarith
  have hlogx : Real.log x = Real.log 49 + Real.log y := by
    rw [hy_def, hκ, Real.log_div hx0.ne' (by norm_num)]; ring
  have hl49 : Real.log 49 ≤ 3.892 := by
    have := log_le_num (z := 49) 3 0.892 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num at this ⊢; linarith
  have hl49' : 3.891 ≤ Real.log 49 := by
    have := le_log_num (z := 49) 3 0.891 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num at this ⊢; linarith
  have hlogq : Real.log q = Real.log y / 4 := by
    rw [hq_def, Real.log_rpow hy0]; ring
  have hL₀ : (234.14 : ℝ) ≤ Real.log x := by
    have := le_log_num (z := 4.9e101) 234 0.14 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    have := Real.log_le_log (by norm_num) hx
    norm_num at *; linarith
  -- size conditions
  have hq2 : (65536 : ℝ) ≤ q ^ 2 := by nlinarith
  have hxq : x = 49 * q ^ 4 := by rw [hq4, hy_def, hκ]; field_simp
  obtain ⟨c1, c2, c3, c4, c5⟩ := cell_conditions (X := x) (ℓr := Real.log (2 * q)) (L₀ := Real.log x)
    (r₂ := r₂) le_rfl hx0 hr₂1
    (by
      have : (20000 * (r₂ : ℝ)) ^ 2 ≤ (20000 * q) ^ 2 := by gcongr
      rw [hxq]; nlinarith)
    (by
      have : (2 * (r₂ : ℝ)) ^ 10 ≤ (2 * q) ^ 10 := by gcongr
      rw [hxq]
      have e : (4 * (49 * q ^ 4) / 784) ^ 3 = (q ^ 2) ^ 6 / 64 := by ring
      have e2 : (2 * q) ^ 10 = 1024 * (q ^ 2) ^ 5 := by ring
      rw [e]; rw [e2] at this
      have : 1024 * (q ^ 2) ^ 5 ≤ (q ^ 2) ^ 6 / 64 := by
        have h5 : 0 < (q ^ 2) ^ 5 := by positivity
        have : (q ^ 2) ^ 6 = q ^ 2 * (q ^ 2) ^ 5 := by ring
        rw [this]; nlinarith
      linarith)
    (by
      have : (6 * (r₂ : ℝ)) ^ 3 ≤ (6 * q) ^ 3 := by gcongr
      rw [hxq]
      have : 216 * q ^ 3 ≤ q ^ 4 := by nlinarith [pow_pos hq0 3]
      nlinarith)
    (by rw [hxq]; nlinarith [pow_pos hq0 3])
    (Real.log_le_log (by positivity) (by linarith))
    (by
      rw [Real.log_mul (by norm_num) hq0.ne', hlogq, hlogx]
      have := Real.log_two_lt_d9
      linarith)
    le_rfl
  refine ⟨r₂, by omega, c1, c2, c3, c4, c5, ?_⟩
  -- the pieces of `Mexprbook`
  have hx26 : (4.9e26 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hsD := sig_div_Dx_le hx26 (by norm_num) hL₀
  obtain ⟨h14a, h14b⟩ := log14_bounds
  have hcE : cEbook = 1.33258 := rfl
  set sD' : ℝ := 1.2947
  have hsD' : sigbook x / Dxbook x ≤ sD' := by
    refine hsD.trans ?_
    rw [div_le_iff₀ (by rw [hcE]; linarith)]; rw [hcE]; norm_num; linarith
  have hDpos : 0 < Dxbook x := by rw [Dx_eq hx0, hcE]; linarith
  have hsig0 : 0 ≤ sigbook x := by
    unfold sigbook
    have : 0 ≤ 366.91 / √x * Real.log x := by
      have := Real.log_nonneg (show (1:ℝ) ≤ x by linarith); positivity
    nlinarith
  have hsD0 : 0 ≤ sigbook x / Dxbook x := div_nonneg hsig0 hDpos.le
  have hsigx : sigbook x ≤ 0.6403 * (Real.log y + 3.9) := by
    have := sig_le_lin hx26; rw [hlogx] at this; nlinarith
  -- base
  have hgb := (ghatY_mono_y (Y := 1e58) (y := y) (M := ((150000 : ℕ) : ℝ)) (by norm_num) (by linarith) (by norm_num) (by
    have := le_rpow_third (Y := (1e58 : ℝ)) (u := 2.15e19) (by norm_num) (by norm_num)
    linarith)).trans c8_g0
  have hgb0 := ghatY_nonneg (y := y) (n := 150000) (by linarith) (by norm_num)
  have hcl0 : cLbook 150000 ≤ 14.61155 := by
    unfold cLbook
    have := log_le_num (z := 2 * (((150000 : ℕ) : ℝ) + 1)) 12 0.61155 (by norm_num) (by norm_num)
      (by unfold taylor6; norm_num)
    norm_num at this ⊢; linarith
  have hcl00 : 0 ≤ cLbook 150000 := by
    unfold cLbook; exact add_nonneg (Real.log_nonneg (by push_cast; norm_num)) (by norm_num)
  have hbase : ghatYbook y 150000 * (cLbook 150000 * sigbook x / Dxbook x - 8.6294) ≤
      0.0510358 * (14.61155 * sD' - 8.6294) := by
    have h1 : cLbook 150000 * sigbook x / Dxbook x ≤ 14.61155 * sD' := by
      rw [mul_div_assoc]; exact mul_le_mul hcl0 hsD' hsD0 (by norm_num)
    have h2 : (0:ℝ) ≤ 14.61155 * sD' - 8.6294 := by norm_num
    calc ghatYbook y 150000 * (cLbook 150000 * sigbook x / Dxbook x - 8.6294)
        ≤ ghatYbook y 150000 * (14.61155 * sD' - 8.6294) := mul_le_mul_of_nonneg_left (by linarith) hgb0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hgb) h2
  -- the middle sum
  set Ξ := 3.8 * y ^ (-1 / 6 : ℝ) + hfunbook y with hΞ
  have hΞ0 : 0 ≤ Ξ := by
    have := hfun_nonneg (z := y) (by linarith); positivity
  have hXi := Xi_le hy
  rw [← hΞ] at hXi
  have hmid2 : ∑ n ∈ Finset.Ico 82861350433499550 r₂, ghatYbook y n * Real.log (((n : ℝ) + 1) / n) ≤
      8.4e-4 + 1.398 * Ξ * (Real.log y + 3.9) := by
    have hpt : ∀ n ∈ Finset.Ico 82861350433499550 r₂, ghatYbook y n * Real.log (((n : ℝ) + 1) / n) ≤
        2 * ((n : ℝ) ^ (-1 / 4 : ℝ) * Real.log (((n : ℝ) + 1) / n)) +
          1.398 * Ξ * Real.log (((n : ℝ) + 1) / n) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
      have hn1' : (82861350433499550 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn2' : (n : ℝ) ≤ q := (by exact_mod_cast hn2.le : (n : ℝ) ≤ r₂).trans hr₂q
      have hn4 : (n : ℝ) ^ 4 ≤ y := by rw [← hq4]; gcongr
      have h := ghatY_le_asym hy (by linarith) hn4
      have hl0 : 0 ≤ Real.log (((n : ℝ) + 1) / n) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      have := mul_le_mul_of_nonneg_right h hl0
      rw [← hΞ] at this
      linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Ico_log_eq (by norm_num) hr₂Nn]
    have h1 := sum_quarter_le (N := 82861350433499550) (M := r₂) (by norm_num) hr₂Nn
    have h2 : ((82861350433499550 : ℕ) - 1 : ℝ) ^ (-1 / 4 : ℝ) ≤ 6e-5 := by
      have e : ((82861350433499550 : ℕ) - 1 : ℝ) = 82861350433499549 := by norm_num
      rw [e]
      have h := Real.rpow_le_rpow_of_nonpos (x := (1 / 6e-5 : ℝ) ^ 4) (y := 82861350433499549)
        (z := -1 / 4) (by norm_num) (by norm_num) (by norm_num)
      have e2 : ((1 / 6e-5 : ℝ) ^ 4) ^ (-1 / 4 : ℝ) = 6e-5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h3 : 0 ≤ ((r₂ : ℝ) - 1) ^ (-1 / 4 : ℝ) := by
      have : (0:ℝ) ≤ r₂ - 1 := by linarith
      positivity
    have h4 : Real.log ((r₂ : ℝ) / (82861350433499550 : ℕ)) ≤ Real.log y + 3.9 := by
      have : Real.log ((r₂ : ℝ) / (82861350433499550 : ℕ)) ≤ Real.log r₂ :=
        Real.log_le_log (by positivity) (div_le_self (by positivity) (by norm_num))
      have : Real.log r₂ ≤ Real.log q := Real.log_le_log (by linarith) hr₂q
      linarith [hlogq]
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1.398 * Ξ by positivity)
    nlinarith
  have hmid1 := chain8 (y := y) (by linarith)
  have hmid : ∑ n ∈ Finset.Ioo 150000 r₂, ghatYbook y n * (Real.log (((n : ℝ) + 1) / n) * sigbook x / Dxbook x) ≤
      sD' * (0.165166588766518519 + (8.4e-4 + 1.398 * 1e-10)) := by
    have e : ∑ n ∈ Finset.Ioo 150000 r₂, ghatYbook y n * (Real.log (((n : ℝ) + 1) / n) * sigbook x / Dxbook x) =
        sigbook x / Dxbook x * (∑ n ∈ Finset.Ico (150001 : ℕ) 82861350433499550,
          ghatYbook y n * Real.log (((n : ℝ) + 1) / n) +
          ∑ n ∈ Finset.Ico 82861350433499550 r₂, ghatYbook y n * Real.log (((n : ℝ) + 1) / n)) := by
      rw [Finset.sum_Ico_consecutive _ (by norm_num) hr₂Nn, ← Finset.Ico_add_one_left_eq_Ioo,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    have hS0 : 0 ≤ ∑ n ∈ Finset.Ico (150001 : ℕ) 82861350433499550,
          ghatYbook y n * Real.log (((n : ℝ) + 1) / n) +
          ∑ n ∈ Finset.Ico 82861350433499550 r₂, ghatYbook y n * Real.log (((n : ℝ) + 1) / n) := by
      refine add_nonneg (Finset.sum_nonneg fun n hn => ?_) (Finset.sum_nonneg fun n hn => ?_)
      all_goals
        have hn1 : (1 : ℝ) ≤ n := by
          have := (Finset.mem_Ico.1 hn).1; exact_mod_cast (by omega : 1 ≤ n)
        exact mul_nonneg (ghatY_nonneg (by linarith) (by linarith))
          (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith))
    have hXi' : 1.398 * Ξ * (Real.log y + 3.9) ≤ 1.398 * 1e-10 := by nlinarith
    calc sigbook x / Dxbook x * _ ≤ sD' * _ := mul_le_mul_of_nonneg_right hsD' hS0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  -- the tail
  have hr₂4 : (r₂ : ℝ) ^ 4 ≤ y := by rw [← hq4]; gcongr
  have hgt := ghatY_le_asym hy (by linarith) hr₂4
  rw [← hΞ] at hgt
  have hr14 : (r₂ : ℝ) ^ (-1 / 4 : ℝ) ≤ 1.1893 * y ^ (-1 / 16 : ℝ) := by
    have h1 : (r₂ : ℝ) ^ (-1 / 4 : ℝ) ≤ (q / 2) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hr₂q' (by norm_num)
    have h2 : (q / 2) ^ (-1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * y ^ (-1 / 16 : ℝ) := by
      rw [Real.div_rpow hq0.le (by norm_num), hq_def, ← Real.rpow_mul hy0.le,
        show (1 / 4 : ℝ) * (-1 / 4) = -1 / 16 by norm_num, show (-1 / 4 : ℝ) = -(1 / 4) by norm_num,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
      ring
    have h3 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.1893 := by
      rw [show (1.1893 : ℝ) = ((1.1893 : ℝ) ^ (4:ℕ)) ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [h2] at h1
    have : 0 ≤ y ^ (-1 / 16 : ℝ) := by positivity
    nlinarith
  have hP1 := Phi1_le hy
  have htail : ghatYbook y r₂ * (sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x) ≤ 2.2e-4 := by
    have hgt0 := ghatY_nonneg (y := y) (n := r₂) (by linarith) (by linarith)
    have hc0 : 0 ≤ cLbook (r₂ - 1) := by
      unfold cLbook; exact add_nonneg (Real.log_nonneg (by
        have := Nat.cast_nonneg (α := ℝ) (r₂ - 1); linarith)) (by norm_num)
    have h1 : sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x ≤ sigbook x := by
      have : 0 ≤ cLbook (r₂ - 1) * sigbook x / Dxbook x := by positivity
      linarith
    have h2 : 0 ≤ sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x := by
      have e : sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x = sigbook x * (1 - cLbook (r₂ - 1) / Dxbook x) := by field_simp
      rw [e]; exact mul_nonneg hsig0 (by rw [sub_nonneg, div_le_one hDpos]; exact c5)
    have hW0 : 0 ≤ Real.log y + 3.9 := by linarith
    calc ghatYbook y r₂ * (sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x)
        ≤ ghatYbook y r₂ * sigbook x := mul_le_mul_of_nonneg_left h1 hgt0
      _ ≤ (2 * (1.1893 * y ^ (-1 / 16 : ℝ)) + 1.398 * Ξ) * (0.6403 * (Real.log y + 3.9)) := by
          refine mul_le_mul (hgt.trans (by linarith)) hsigx hsig0 (by positivity)
      _ = 0.6403 * (2.3786 * ((Real.log y + 3.9) * y ^ (-1 / 16 : ℝ)) +
            1.398 * ((Real.log y + 3.9) * Ξ)) := by ring
      _ ≤ 0.6403 * (2.3786 * 1.4e-4 + 1.398 * 1e-10) := by
          gcongr
      _ ≤ 2.2e-4 := by norm_num
  unfold Mexprbook
  rw [← hy_def]
  have : 0.0510358 * (14.61155 * sD' - 8.6294) +
      sD' * (0.165166588766518519 + (8.4e-4 + 1.398 * 1e-10)) + 2.2e-4 ≤ 1.007 := by norm_num
  linarith

theorem solution (x : ℝ) (hx : (49 : ℝ)*10^100 ≤ x) :
    ∃ r₂ : ℕ, 150000 < r₂ ∧ (20000 * (r₂ : ℝ)) ^ 2 ≤ x / 784 ∧
      2 * (r₂ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ) ∧
      (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6 ∧
      2.16e20 * r₂ ≤ 670 * (x / 49) ∧ cLbook (r₂ - 1) ≤ Dxbook x ∧
      Mexprbook x r₂ ≤ 1.007 := by
  have h : (4.9e101 : ℝ) ≤ x := by
    have := hx
    norm_num at this ⊢
    linarith
  exact asymp_goal h