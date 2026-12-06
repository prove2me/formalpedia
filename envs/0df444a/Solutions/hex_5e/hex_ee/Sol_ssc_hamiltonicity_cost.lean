-- Prove2me | solution 1 for ssc_hamiltonicity_cost
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:43.506325+00:00
-- url     : https://prove2.me/submissions/986c8851-3287-4aa1-ab8c-e3bb553ce46c

import Definitions.hex_69.hex_63.Def_SscTensor
import Theorems.hex_f4.hex_d4.Thm_ssc_csp_absorbs_polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


theorem solution (n d : ℕ) (large : 4 ≤ n) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let L := Real.logb 2 (n : ℝ)
    let l := Real.logb 2 L
    let E := Ssc.hamExponent n
    (2:ℝ)^(a*((n:ℝ)/L)) * (((n+2:ℕ):ℝ)^d) +
      (2:ℝ)^(b*((n:ℝ)*l/L^2)) * (2:ℝ)^(c*E) ≤ (2:ℝ)^((a+32*d+b+c+1)*E) := by
  dsimp only
  let x := (n:ℝ)
  let L := Real.logb 2 x
  let l := Real.logb 2 L
  let E := Ssc.hamExponent n
  have x4 : 4≤x := by dsimp [x]; exact_mod_cast large
  have quad : Real.logb (2:ℝ) 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have L2 : 2≤L := quad ▸ Real.logb_le_logb_of_le (by norm_num) (by norm_num) x4
  have logl : 1≤l := (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) L2)
  have Lpos : 0<L := by linarith
  have rootpos := Real.sqrt_pos.mpr Lpos
  have sq := Real.sq_sqrt Lpos.le
  have root1 : 1≤Real.sqrt L := (Real.le_sqrt (by norm_num) Lpos.le).mpr (by nlinarith)
  have rootL : Real.sqrt L ≤ L := by nlinarith [mul_nonneg (sub_nonneg.mpr root1) (Real.sqrt_nonneg L)]
  have csp : Ssc.cspExponent n ≤ E := by
    change x/Real.sqrt L ≤ x*l^2/Real.sqrt L
    gcongr
    nlinarith [sq_nonneg (l-1)]
  have hL : x/L ≤ E := (show x/L≤x/Real.sqrt L from
    div_le_div_of_nonneg_left (by linarith) rootpos rootL).trans csp
  have lpos : 0≤l := by linarith
  have hguess : x*l/L^2 ≤ E := by
    change x*l/L^2 ≤ x*l^2/Real.sqrt L
    apply div_le_div₀ (by positivity) _ rootpos _
    · gcongr
      nlinarith [sq_nonneg (l-1)]
    · nlinarith [sq_nonneg (L-1)]
  have rootx : Real.sqrt L ≤ x := by
    apply (Real.sqrt_le_iff).mpr ⟨by linarith,?_⟩
    change Real.log x / Real.log 2 ≤ x^2
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    have logx := Real.log_le_sub_one_of_pos (by linarith : 0<x)
    nlinarith [mul_nonneg (sq_nonneg x) (show 0≤Real.log 2-1/2 by linarith [Real.log_two_gt_d9]),
      sq_nonneg (x-1)]
  have E1 : 1≤E := (show 1≤Ssc.cspExponent n from (one_le_div rootpos).mpr rootx).trans csp
  have Epos : 0≤E := E1.trans' (by norm_num)
  let z := (a+32*(d:ℝ)+b+c)*E
  have poly := ssc_csp_absorbs_polynomial n d (by omega)
  have hfirst : (2:ℝ)^(a*(x/L)) * (((n+2:ℕ):ℝ)^d) ≤ (2:ℝ)^z := by
    calc
      _ ≤ (2:ℝ)^(a*(x/L))*(2:ℝ)^((32*(d:ℝ))*Ssc.cspExponent n) := by gcongr
      _ = _ := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        dsimp [z]
        nlinarith [mul_le_mul_of_nonneg_left hL ha, mul_le_mul_of_nonneg_left csp
          (show (0:ℝ)≤32*d by positivity),mul_nonneg hb Epos,mul_nonneg hc Epos])
  have hsecond : (2:ℝ)^(b*(x*l/L^2)) * (2:ℝ)^(c*E) ≤ (2:ℝ)^z := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [z]
    nlinarith [mul_le_mul_of_nonneg_left hguess hb,mul_nonneg ha Epos,
      mul_nonneg (show (0:ℝ)≤32*d by positivity) Epos]
  calc
    _ ≤ (2:ℝ)^z + (2:ℝ)^z := add_le_add hfirst hsecond
    _ = (2:ℝ)^(z+1) := by rw [Real.rpow_add (by norm_num),Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change z+1 ≤ _*E; dsimp [z]; nlinarith)
