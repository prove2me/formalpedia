-- Prove2me | solution 1 for P2M_UpperTheory_N_Num_cost_le__7d6426c9344d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:25:46.98333+00:00
-- url     : https://prove2.me/submissions/45ecf48e-05dd-4216-811a-3367fc92f935

import Mathlib
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Theorems.hex_68.hex_04.Thm_UpperTheory_N_Num_hB_bounds
import Theorems.hex_18.hex_5b.Thm_P2M_UpperTheory_N_Num_level_le__ab98fa6f7a3f
import Theorems.hex_22.hex_6f.Thm_UpperTheory_N_Num_one_le_L
import Theorems.hex_9d.hex_1e.Thm_UpperTheory_N_Num_one_le_b
import Theorems.hex_5a.hex_d8.Thm_UpperTheory_N_Num_one_le_lam
import Theorems.hex_10.hex_94.Thm_UpperTheory_N_Num_ranks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
set_option maxHeartbeats 800000
namespace UpperTheory.N.Num
theorem _root_.solution (L : SizeData₂ D) (P : ParameterChoice' D L) {A B C0 : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C0)
    (hx : 1 ≤ Real.log L.sc.x) (hn : (D.R.n : ℝ) ≤ L.sc.x ^ C0) (ht : (D.R.t : ℝ) ≤ L.sc.x ^ C0) {l : ℕ}
    (hl : l.Prime) (hfac : D.host.condN.factorization l = D.host.QS.factorization l) {C : ℝ}
    (hC' : 18 * A * C0 + 2 * B * (3 * C0 + 9) + 5 * C0 + 1 ≤ C) :
    A * D.R.f * D.R.m * (L.sc.b + L.Sc + L.etaSz + D.R.t + 2) * ((max 1 (D.host.condN.factorization l) : ℕ) : ℝ) +
      B * (D.R.f : ℝ) ^ 2 * (D.R.t : ℝ) ^ 2 * D.R.nV *
        lam l (max 1 (D.host.condN.factorization l)) (L.sc.b + L.Sc + L.etaSz + D.R.t + 2) ≤
      C * D.R.f * D.R.m * L.sc.b * Real.log L.sc.x + C * L.sc.x ^ C * L.sc.L ^ 2 := by
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have hS := level_le' D hl hfac hx hx0 hC hn
  obtain ⟨hh1, hh2⟩ := hB_bounds L P
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ranks D
  have hb := one_le_b L
  have hL := one_le_L L
  set s : ℕ := max 1 (D.host.condN.factorization l)
  set h : ℝ := L.sc.b + L.Sc + L.etaSz + D.R.t + 2
  set x := L.sc.x
  have hAC : 0 ≤ A * C0 := by positivity
  have hBC : 0 ≤ B * (3 * C0 + 9) := by positivity
  have t1 : A * D.R.f * D.R.m * h * (s : ℝ) ≤ C * D.R.f * D.R.m * L.sc.b * Real.log x := by
    calc A * D.R.f * D.R.m * h * (s : ℝ) ≤ A * D.R.f * D.R.m * (6 * L.sc.b) * (3 * C0 * Real.log x) := by gcongr
      _ = (18 * A * C0) * (D.R.f * D.R.m * L.sc.b * Real.log x) := by ring
      _ ≤ C * (D.R.f * D.R.m * L.sc.b * Real.log x) := by gcongr; linarith
      _ = _ := by ring
  have hlog : Real.logb l (2 * h) ≤ 2 * L.sc.L + 6 := by
    have a : Real.log (2 * h) ≤ L.sc.L + 3 := by
      have a1 : Real.log (2 * h) ≤ Real.log (12 * L.sc.b) := Real.log_le_log (by linarith) (by linarith)
      have a2 : Real.log L.sc.b = L.sc.L := Real.log_exp _
      have a3 : Real.log 12 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.add_one_le_exp (1 : ℝ)
        have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have := Real.exp_one_gt_d9
        rw [e]
        calc (12 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith
      rw [Real.log_mul (x := 12) (by norm_num) (by linarith), a2] at a1
      linarith
    have b : (1 / 2 : ℝ) ≤ Real.log l := by
      have : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) (by exact_mod_cast hl.two_le)
      have := Real.log_two_gt_d9
      linarith
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hΛ : lam l s h ≤ (3 * C0 + 9) * (x * L.sc.L) := by
    have c1 : 1 ≤ x * L.sc.L := one_le_mul_of_one_le_of_one_le hx1.le hL
    have c2 : L.sc.L ≤ x * L.sc.L := by nlinarith
    have c3 : x ≤ x * L.sc.L := by nlinarith
    have c4 : 3 * C0 * Real.log x ≤ 3 * C0 * (x * L.sc.L) := by gcongr; linarith
    unfold lam
    nlinarith
  have hΛ0 : 0 ≤ lam l s h := by linarith [one_le_lam (s := s) hl.two_le (show 1 ≤ h by linarith)]
  have hP : 0 < x ^ C0 := Real.rpow_pos_of_pos hx0 _
  have hpow : (x ^ C0) ^ 5 * x ≤ x ^ C := by
    have e : (x ^ C0) ^ 5 * x = x ^ (5 * C0 + 1) := by
      rw [Real.rpow_add hx0, Real.rpow_one, mul_comm 5 C0, Real.rpow_mul hx0.le]
      norm_cast
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hf : (D.R.f : ℝ) ≤ x ^ C0 := by linarith
  have hV : (D.R.nV : ℝ) ≤ 2 * x ^ C0 := by linarith
  have t2 : B * (D.R.f : ℝ) ^ 2 * (D.R.t : ℝ) ^ 2 * D.R.nV * lam l s h ≤ C * x ^ C * L.sc.L ^ 2 := by
    calc B * (D.R.f : ℝ) ^ 2 * (D.R.t : ℝ) ^ 2 * D.R.nV * lam l s h
        ≤ B * (x ^ C0) ^ 2 * (x ^ C0) ^ 2 * (2 * x ^ C0) * ((3 * C0 + 9) * (x * L.sc.L)) := by gcongr
      _ = (2 * B * (3 * C0 + 9)) * ((x ^ C0) ^ 5 * x) * (L.sc.L * 1) := by ring
      _ ≤ C * x ^ C * (L.sc.L * L.sc.L) := by
          have : 0 ≤ C := by linarith
          have h9 : 2 * B * (3 * C0 + 9) ≤ C := by linarith
          gcongr
      _ = _ := by ring
  linarith
end UpperTheory.N.Num
