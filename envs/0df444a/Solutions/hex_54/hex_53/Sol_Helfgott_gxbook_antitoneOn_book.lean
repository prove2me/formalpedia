-- Prove2me | solution 1 for Helfgott.gxbook_antitoneOn_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T03:01:24.0362+00:00
-- url     : https://prove2.me/submissions/c849494e-620f-45a4-8581-830e9a7e998e

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open MeasureTheory
open Real
open scoped BigOperators Classical

open Helfgott Real Set

set_option maxHeartbeats 2000000

noncomputable def Fsg (s : ℝ) : ℝ :=
  Real.exp 0.5772156649015328606065120900824024 * Real.log s + 2.50637 / Real.log s

theorem Frbook_eq_Fsg (r : ℝ) : Frbook r = Fsg (Real.log r) := rfl

theorem exp_c_le : Real.exp 0.5772156649015328606065120900824024 ≤ 1.7882 := by
  have hm : Real.exp 0.5772156649015328606065120900824024 ≤ Real.exp 0.57722 :=
    Real.exp_le_exp.2 (by norm_num)
  have h := Real.exp_bound' (x := 0.57722) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem one_half_le_exp_c : 1.5 ≤ Real.exp 0.5772156649015328606065120900824024 := by
  have h := Real.add_one_le_exp 0.5772156649015328606065120900824024
  linarith

theorem Fsg_ge {s : ℝ} (hs : 1 < s) : 3.8 ≤ Fsg s := by
  unfold Fsg
  set t := Real.log s
  have ht : 0 < t := Real.log_pos hs
  have hc := one_half_le_exp_c
  have h1 : 3.8 * t ≤ 1.5 * t ^ 2 + 2.50637 := by nlinarith [sq_nonneg (t - 1.2667)]
  have h2 : (Real.exp 0.5772156649015328606065120900824024 * t + 2.50637 / t) * t =
      Real.exp 0.5772156649015328606065120900824024 * t ^ 2 + 2.50637 := by field_simp
  refine le_of_mul_le_mul_right ?_ ht
  rw [h2]; nlinarith

theorem Fsg_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt Fsg (Real.exp 0.5772156649015328606065120900824024 / s - 2.50637 / (s * Real.log s ^ 2)) s := by
  have hs0 : s ≠ 0 := by linarith
  have hl : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  have h1 := Real.hasDerivAt_log hs0
  unfold Fsg
  refine ((h1.const_mul (Real.exp 0.5772156649015328606065120900824024)).add
    ((hasDerivAt_const s (2.50637 : ℝ)).div h1 hl)).congr_deriv ?_
  field_simp
  ring

theorem Fsg_deriv_le {s : ℝ} (hs : 1 < s) :
    Real.exp 0.5772156649015328606065120900824024 / s - 2.50637 / (s * Real.log s ^ 2) ≤ 1.7882 / s := by
  have hs0 : 0 < s := by linarith
  have hpos : 0 ≤ 2.50637 / (s * Real.log s ^ 2) := by positivity
  have h := exp_c_le
  have h2 : Real.exp 0.5772156649015328606065120900824024 / s ≤ 1.7882 / s :=
    div_le_div_of_nonneg_right h hs0.le
  linarith

noncomputable def Rsg (B s : ℝ) : ℝ :=
  0.27125 * Real.log (1 + (Real.log 8 + s) / (2 * (B - s))) + 0.41415

theorem Rbook_eq_Rsg {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Rbook x (2 * r) = Rsg (Real.log (9 * x ^ (1 / 3 : ℝ) / 4.008)) (Real.log r) := by
  unfold Rbook Rsg
  have hT : 0 < x ^ (1 / 3 : ℝ) := by positivity
  rw [show 4 * (2 * r) = 8 * r by ring, Real.log_mul (by norm_num) hr.ne',
    show 9 * x ^ (1 / 3 : ℝ) / (2.004 * (2 * r)) = 9 * x ^ (1 / 3 : ℝ) / 4.008 / r by
      (field_simp; ring),
    Real.log_div (by positivity) hr.ne']

theorem Rsg_ge {B s : ℝ} (hs : 0 ≤ Real.log 8 + s) (hB : s < B) : 0.41415 ≤ Rsg B s := by
  unfold Rsg
  have h1 : 0 ≤ (Real.log 8 + s) / (2 * (B - s)) := div_nonneg hs (by linarith)
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (Real.log 8 + s) / (2 * (B - s)) by linarith)
  linarith

lemma rsg_deriv_id {B s : ℝ} (hX : 2 * B - s + Real.log 8 ≠ 0) (hBs2 : 2 * (B - s) ≠ 0) :
    (1 * (2 * (B - s)) - (Real.log 8 + s) * (2 * -1)) / (2 * (B - s)) ^ 2
        / (1 + (Real.log 8 + s) / (2 * (B - s)))
      = (B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8)) := by
  have hA : 1 * (2 * (B - s)) - (Real.log 8 + s) * (2 * -1) = 2 * (B + Real.log 8) := by ring
  have hBs : B - s ≠ 0 := fun h => hBs2 (by rw [h]; ring)
  have hu : 1 + (Real.log 8 + s) / (2 * (B - s)) = (2 * B - s + Real.log 8) / (2 * (B - s)) := by
    rw [eq_div_iff hBs2]
    field_simp
    ring
  have hden : (2 * (B - s)) ^ 2 * (1 + (Real.log 8 + s) / (2 * (B - s)))
      = 2 * ((B - s) * (2 * B - s + Real.log 8)) := by
    rw [hu]
    have h4 : (2 * (B - s)) ^ 2 = 2 * (B - s) * (2 * (B - s)) := by ring
    rw [h4]
    field_simp
  rw [hA, div_div, hden]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem Rsg_hasDerivAt {B s : ℝ} (hs : 0 ≤ Real.log 8 + s) (hB : s < B) :
    HasDerivAt (Rsg B) (0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8)))) s := by
  have hBs : B - s ≠ 0 := by linarith
  have hu := ((hasDerivAt_id s).const_add (Real.log 8)).div
    (((hasDerivAt_id s).const_sub B).const_mul 2) (by simp; exact hBs)
  have hpos : 0 < 1 + (Real.log 8 + s) / (2 * (B - s)) := by
    have h' : 0 ≤ (Real.log 8 + s) / (2 * (B - s)) := div_nonneg hs (by linarith)
    linarith
  have h2 : 2 * B - s + Real.log 8 ≠ 0 := by linarith
  have hBs2 : 2 * (B - s) ≠ 0 := by positivity
  unfold Rsg
  have hid := rsg_deriv_id (B := B) (s := s) h2 hBs2
  have hder := ((((hu.const_add 1).log hpos.ne').const_mul 0.27125).add_const 0.41415)
  refine hder.congr_deriv ?_
  simp only [id, Pi.div_apply]
  rw [hid]

theorem Rsg_deriv_le {B s : ℝ} (hs : 0 ≤ Real.log 8 + s) (hB : s < B) :
    0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) ≤ 0.27125 / (B - s) := by
  have hBs : 0 < B - s := by linarith
  have h2 : 0 < 2 * B - s + Real.log 8 := by linarith
  rw [mul_div_assoc']
  rw [div_le_div_iff₀ (by positivity) hBs]
  have h3 : (B + Real.log 8) * (B - s) ≤ (B - s) * (2 * B - s + Real.log 8) := by nlinarith
  nlinarith

theorem exp_six_le : Real.exp 6 ≤ 670 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := by gcongr
    _ ≤ 670 := by norm_num

theorem exp_two_point_five_le : Real.exp 2.5 ≤ 13.4 := by
  have h := Real.exp_one_lt_d9
  have hh : Real.exp 0.5 ≤ 1.65 := by
    have e : Real.exp 0.5 ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 0.5]
  have e : Real.exp 2.5 = Real.exp 1 ^ 2 * Real.exp 0.5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  calc Real.exp 1 ^ 2 * Real.exp 0.5 ≤ 2.7182818286 ^ 2 * 1.65 := by gcongr
    _ ≤ 13.4 := by norm_num

theorem antitoneOn_mul_exp_neg {Q Q' : ℝ → ℝ} {s₁ s₂ p : ℝ}
    (hd : ∀ s ∈ Icc s₁ s₂, HasDerivAt Q (Q' s) s) (hle : ∀ s ∈ Icc s₁ s₂, Q' s ≤ p * Q s) :
    AntitoneOn (fun s => Q s * Real.exp (-p * s)) (Icc s₁ s₂) := by
  have hD : ∀ s ∈ Icc s₁ s₂, HasDerivAt (fun s => Q s * Real.exp (-p * s))
      (Q' s * Real.exp (-p * s) + Q s * (Real.exp (-p * s) * (-p))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => -p * s) (-p) s := by
      simpa using (hasDerivAt_id s).const_mul (-p)
    exact (hd s hs).mul h1.exp
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hD s (interior_subset hs)).deriv]
  have h := hle s (interior_subset hs)
  have he := (Real.exp_pos (-p * s)).le
  nlinarith [mul_nonneg (sub_nonneg.2 h) he]

theorem antitoneOn_comp_log {f : ℝ → ℝ} {s₁ s₂ : ℝ} (h : AntitoneOn f (Icc s₁ s₂)) :
    AntitoneOn (fun r => f (Real.log r)) (Icc (Real.exp s₁) (Real.exp s₂)) := by
  intro a ha b hb hab
  have mem : ∀ c ∈ Icc (Real.exp s₁) (Real.exp s₂), Real.log c ∈ Icc s₁ s₂ := fun c hc =>
    ⟨by rw [← Real.log_exp s₁]; exact Real.log_le_log (Real.exp_pos _) hc.1,
     by rw [← Real.log_exp s₂]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hc.1) hc.2⟩
  exact h (mem a ha) (mem b hb) (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) ha.1) hab)

noncomputable def QAg (B s : ℝ) : ℝ := (Rsg B s * (Real.log 2 + s) + 0.8764) * √(Fsg s)

theorem QAg_antitoneOn {B : ℝ} (hB : 8.5 ≤ B) :
    AntitoneOn (fun s => QAg B s * Real.exp (-(1 / 2) * s)) (Icc 6 (B - 2.5)) := by
  have hl2 : 0.69 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine antitoneOn_mul_exp_neg (Q' := fun s =>
      (0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) * (Real.log 2 + s) +
        Rsg B s) * √(Fsg s) + (Rsg B s * (Real.log 2 + s) + 0.8764) *
        ((Real.exp 0.5772156649015328606065120900824024 / s - 2.50637 / (s * Real.log s ^ 2)) / (2 * √(Fsg s))))
    (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨hs1, hs2⟩ := hs
    have hsB : s < B := by linarith
    have hF := Fsg_ge (show (1:ℝ) < s by linarith)
    have hRd := Rsg_hasDerivAt (B := B) (s := s) (by linarith) hsB
    have hFd := (Fsg_hasDerivAt (show (1:ℝ) < s by linarith)).sqrt (by linarith)
    have hlin : HasDerivAt (fun s => Real.log 2 + s) 1 s := (hasDerivAt_id s).const_add _
    unfold QAg
    exact (((hRd.mul hlin).add_const 0.8764).mul hFd).congr_deriv (by simp only [Pi.mul_apply]; ring)
  · obtain ⟨hs1, hs2⟩ := hs
    simp only [QAg]
    have hsB : s < B := by linarith
    have hBs : 2.5 ≤ B - s := by linarith
    have hF := Fsg_ge (show (1:ℝ) < s by linarith)
    have ha : 0 < √(Fsg s) := Real.sqrt_pos.2 (by linarith)
    have ha2 : √(Fsg s) ^ 2 = Fsg s := Real.sq_sqrt (by linarith)
    have hR := Rsg_ge (B := B) (s := s) (by linarith) hsB
    have hRd := Rsg_deriv_le (B := B) (s := s) (by linarith) hsB
    have hRd' : 0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) ≤ 0.1085 := by
      refine hRd.trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hFd := Fsg_deriv_le (show (1:ℝ) < s by linarith)
    set D := Real.exp 0.5772156649015328606065120900824024 / s - 2.50637 / (s * Real.log s ^ 2) with hD
    have hD' : D ≤ 0.29804 := by
      refine hFd.trans ?_; rw [div_le_iff₀ (by linarith)]; nlinarith
    have hq : D / (2 * √(Fsg s)) ≤ 0.0393 * √(Fsg s) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    set L := Real.log 2 + s
    have hL : 6.69 ≤ L := by simp only [L]; linarith
    set N := Rsg B s * L + 0.8764
    have hN : 0 ≤ N := by positivity
    set a := √(Fsg s)
    have hRL : 0 ≤ 0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) := by
      have h2b : 0 < 2 * B - s + Real.log 8 := by linarith
      positivity
    have t1 : (0.27125 * ((B + Real.log 8) / ((B - s) * (2 * B - s + Real.log 8))) * L + Rsg B s) * a
        ≤ (0.1085 * L + Rsg B s) * a := by gcongr
    have t2 : N * (D / (2 * a)) ≤ N * (0.0393 * a) := mul_le_mul_of_nonneg_left hq hN
    have key : 0.1085 * L + Rsg B s + 0.0393 * N ≤ 1 / 2 * N := by
      simp only [N]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right key ha.le]

noncomputable def QCg (s : ℝ) : ℝ :=
  Fsg s * (13 / 4 * (Real.log 2 + s) + 7.82) + 13.66 * (Real.log 2 + s) + 37.55

theorem QCg_antitoneOn (S₂ : ℝ) : AntitoneOn (fun s => QCg s * Real.exp (-1 * s)) (Icc 6 S₂) := by
  have hl2 : 0.69 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  refine antitoneOn_mul_exp_neg (Q' := fun s =>
      (Real.exp 0.5772156649015328606065120900824024 / s - 2.50637 / (s * Real.log s ^ 2)) *
        (13 / 4 * (Real.log 2 + s) + 7.82) + Fsg s * (13 / 4 * 1) + 13.66 * 1)
    (fun s hs => ?_) (fun s hs => ?_)
  · have hs1 : (1 : ℝ) < s := by linarith [hs.1]
    have hlin : HasDerivAt (fun s => Real.log 2 + s) 1 s := (hasDerivAt_id s).const_add _
    unfold QCg
    exact ((((Fsg_hasDerivAt hs1).mul ((hlin.const_mul (13 / 4)).add_const 7.82)).add
      (hlin.const_mul 13.66)).add_const 37.55).congr_deriv
      (by ring)
  · have hs1 : 6 ≤ s := hs.1
    simp only [QCg]
    have hF := Fsg_ge (show (1:ℝ) < s by linarith)
    have hD := Fsg_deriv_le (show (1:ℝ) < s by linarith)
    set D := Real.exp 0.5772156649015328606065120900824024 / s - 2.50637 / (s * Real.log s ^ 2)
    have hD' : D ≤ 0.29804 := by
      refine hD.trans ?_; rw [div_le_iff₀ (by linarith)]; nlinarith
    set M := 13 / 4 * (Real.log 2 + s) + 7.82
    have hM : 29 ≤ M := by simp only [M]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hD' (by linarith : (0:ℝ) ≤ M),
      mul_le_mul_of_nonneg_right hF (by linarith : (0:ℝ) ≤ M - 13 / 4)]

theorem exp_nine_le : Real.exp 9 ≤ 8200 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 1 ^ 9 ≤ 2.7182818286 ^ 9 := by gcongr
    _ ≤ 8200 := by norm_num

theorem cube_root_facts {x : ℝ} (hx : 2.16e20 ≤ x) :
    6e6 ≤ x ^ (1 / 3 : ℝ) ∧ (x ^ (1 / 3 : ℝ)) ^ 3 = x ∧ x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 ∧
      x ^ (5 / 6 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 * √(x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have h3 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  refine ⟨?_, h3, ?_, ?_⟩
  · have h6 : (6e6 : ℝ) = ((6e6 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h6]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0,
      ← Real.rpow_add' hx0 (by norm_num)]
    norm_num

theorem gxbook_eq {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    gxbook x r = QAg (Real.log (9 * x ^ (1 / 3 : ℝ) / 4.008)) (Real.log r) *
        Real.exp (-(1 / 2) * Real.log r) / √2 + 2.511 / √(2 * r) +
      QCg (Real.log r) * Real.exp (-1 * Real.log r) + 3.8 * x ^ (-1 / 6 : ℝ) := by
  have e1 : Real.exp (-(1 / 2) * Real.log r) = (√r)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ← Real.exp_neg]; ring_nf
  have e2 : Real.exp (-1 * Real.log r) = r⁻¹ := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hr]
  unfold gxbook QAg QCg Lgbook
  rw [e1, e2, Rbook_eq_Rsg hx hr, Frbook_eq_Fsg, show 2 * r / 2 = r by ring, Frbook_eq_Fsg,
    Real.log_mul (by norm_num) hr.ne', Real.sqrt_mul (by norm_num)]
  field_simp

theorem gxbook_antitoneOn {x : ℝ} (hx : 2.16e20 ≤ x) :
    AntitoneOn (gxbook x) (Icc 670 (x ^ (1 / 3 : ℝ) / 6)) := by
  obtain ⟨hT, -, -, -⟩ := cube_root_facts hx
  have hx0 : 0 < x := by linarith
  obtain ⟨T, hTdef⟩ : ∃ T, T = x ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hTdef] at hT ⊢
  obtain ⟨B, hBdef⟩ : ∃ B, B = Real.log (9 * T / 4.008) := ⟨_, rfl⟩
  have hB : 8.5 ≤ B := by
    rw [hBdef, Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 8.5 ≤ Real.exp 9 := Real.exp_le_exp.2 (by norm_num)
    have h9 : (8200 : ℝ) ≤ 9 * T / 4.008 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [exp_nine_le]
  have hsub : Icc 670 (T / 6) ⊆ Icc (Real.exp 6) (Real.exp (B - 2.5)) := by
    intro r hr
    refine ⟨exp_six_le.trans hr.1, hr.2.trans ?_⟩
    rw [Real.exp_sub, hBdef, Real.exp_log (by positivity), le_div_iff₀ (Real.exp_pos _)]
    have h1 : T / 6 * Real.exp 2.5 ≤ T / 6 * 13.4 := by
      gcongr
      exact exp_two_point_five_le
    have h2 : T / 6 * 13.4 ≤ 9 * T / 4.008 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith
  have hA := (antitoneOn_comp_log (QAg_antitoneOn hB)).mono hsub
  have hC := (antitoneOn_comp_log (QCg_antitoneOn (B - 2.5))).mono hsub
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  rw [gxbook_eq hx0 ha0, gxbook_eq hx0 hb0, ← hTdef, ← hBdef]
  have h1 := hA ha hb hab
  have h2 := hC ha hb hab
  simp only at h1 h2
  have h3 : 2.511 / √(2 * b) ≤ 2.511 / √(2 * a) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.sqrt_le_sqrt (by linarith))
  have h4 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg 2)
  linarith

theorem solution (z : ℝ) (hz : 2.16e20 ≤ z) :
    AntitoneOn (fun r => gxbook z r) (Set.Icc 670 (z ^ (1 / 3 : ℝ) / 6)) :=
  gxbook_antitoneOn hz
