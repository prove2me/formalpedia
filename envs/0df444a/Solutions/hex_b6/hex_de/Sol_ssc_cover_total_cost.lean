-- Prove2me | solution 1 for ssc_cover_total_cost
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:02.662485+00:00
-- url     : https://prove2.me/submissions/778048a9-a92f-467e-97b5-730b9d9c9ac3

import Definitions.hex_28.hex_9f.Def_SscInputs
import Theorems.hex_9d.hex_fd.Thm_ssc_cover_input_cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution {n m k : ℕ} (hn : 2≤n) (hk : 0<k) (sets : Fin m → Finset (Fin n))
    (distinct : Function.Injective sets) (small : ∀ i, (sets i).card≤k) (ell p : ℕ)
    (d c : ℝ) (d1 : 1≤d) (nonneg : 0≤c) (range : Ssc.epsilon k n≤1/3)
    (width : ((k*ell:ℕ):ℝ) ≤ Ssc.epsilon k n*n) (budget : d≤(12/Ssc.epsilon k n)^k) :
    ((2:ℝ)^(k*ell) * d^(2*ell) + d^ell*(12/Ssc.epsilon k n)^(c*(Ssc.epsilon k n*n))) *
      (((Ssc.encodeCover k sets).length+2:ℕ):ℝ)^p ≤
        (2:ℝ)^((11+5*c+160*((p:ℝ)+1))*Ssc.coverExponent k n) := by
  let e := Ssc.epsilon k n
  let X := e*n
  let h := Real.logb 2 (1/e)
  let F := (12:ℝ)/e
  let E := Ssc.coverExponent k n
  have d0 : 0≤d := by linarith
  have n2 : (2:ℝ)≤n := by exact_mod_cast hn
  have ep : 0<e := div_pos (by exact_mod_cast hk)
    (Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) (by linarith : (1:ℝ)<n)))
  have X0 : 0≤X := by dsimp [X]; positivity
  have three : (2:ℝ)≤1/e := (le_div_iff₀ ep).mpr (by change e≤1/3 at range; linarith)
  have h1 : 1≤h := (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) three)
  have EX : E=h*X := by dsimp [E,Ssc.coverExponent,h,X,e]; ring
  have E0 : 0≤E := by rw [EX]; positivity
  have XE : X≤E := by rw [EX]; simpa using mul_le_mul_of_nonneg_right h1 X0
  have Fpos : 0<F := div_pos (by norm_num) ep
  have F1 : 1≤F := by dsimp [F]; apply (le_div_iff₀ ep).mpr; change e≤1/3 at range; linarith
  have logF : Real.logb 2 F ≤ 5*h := by
    have twelve : Real.logb (2:ℝ) 12≤4 := by
      calc
        _ ≤ Real.logb 2 ((2:ℝ)^4) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = _ := by rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [show F=12*(1/e) by dsimp [F];ring,Real.logb_mul (by norm_num) (by positivity)]
    dsimp [h] at h1 ⊢
    linarith
  have base (c' : ℝ) (hc : 0≤c') : F^(c'*X)≤(2:ℝ)^((5*c')*E) := by
    calc
      _ = (2:ℝ)^(Real.logb 2 F*(c'*X)) := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2) (Real.logb 2 F) (c'*X),
          Real.rpow_logb (by norm_num) (by norm_num) Fpos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [EX]; nlinarith [mul_le_mul_of_nonneg_right logF (mul_nonneg hc X0)])
  have dBound : d^ell≤(2:ℝ)^(5*E) := by
    calc
      _ ≤ (F^k)^ell := pow_le_pow_left₀ (by linarith) budget _
      _ = F^((k*ell:ℕ):ℝ) := by rw [Real.rpow_natCast,pow_mul]
      _ ≤ F^X := Real.rpow_le_rpow_of_exponent_le F1 width
      _ ≤ _ := by simpa using base 1 (by norm_num)
  have tBound : (2:ℝ)^(k*ell)≤(2:ℝ)^E := by
    rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (width.trans XE)
  let U := (2:ℝ)^((11+5*c)*E)
  have front : (2:ℝ)^(k*ell)*d^(2*ell) ≤ U := by
    rw [show d^(2*ell)=d^ell*d^ell by rw [Nat.mul_comm 2 ell,pow_mul,pow_two]]
    calc
      _ ≤ (2:ℝ)^E*((2:ℝ)^(5*E)*(2:ℝ)^(5*E)) := by gcongr
      _ ≤ U := by
        rw [←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_nonneg nonneg E0])
  have rest : d^ell*F^(c*X) ≤ U := by
    calc
      _ ≤ (2:ℝ)^(5*E)*(2:ℝ)^((5*c)*E) := by gcongr; exact base c nonneg
      _ ≤ U := by rw [←Real.rpow_add (by norm_num)]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  let len := (((Ssc.encodeCover k sets).length+2:ℕ):ℝ)
  have len2 : (2:ℝ)≤len := by dsimp [len]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Ssc.encodeCover k sets).length]
  have poly := (ssc_cover_input_cost hn hk sets distinct small (p+1) range).2
  calc
    _ ≤ (U+U)*len^p := mul_le_mul_of_nonneg_right (add_le_add front rest) (by positivity)
    _ ≤ U*len^(p+1) := by
      rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left len2 (show 0≤U*len^p by dsimp [U];positivity)]
    _ ≤ U*(2:ℝ)^((160*((p:ℝ)+1))*E) := by
      exact mul_le_mul_of_nonneg_left (by simpa [len,E] using poly) (by dsimp [U]; positivity)
    _ = _ := by dsimp only [U]; rw [←Real.rpow_add (by norm_num)]; congr 1; ring
