-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_lehmer_mean_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:11:52.199609+00:00
-- url     : https://prove2.me/submissions/084c780b-3768-4793-8583-7d59997e6bfd

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_f0.hex_9e.Thm_PriorAgnosticAgg_RegGen_lehmer_mean_iff

universe u

namespace PriorAgnosticAgg
namespace R01Leh

/-- Lehmer means are nondecreasing in the exponent. -/
lemma mono {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hpq : p ≤ q) :
    (a ^ p + b ^ p) / (a ^ (p - 1) + b ^ (p - 1)) ≤ (a ^ q + b ^ q) / (a ^ (q - 1) + b ^ (q - 1)) := by
  have hr : 0 ≤ q - p := by linarith
  have ea1 : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have eb1 : b ^ p = b ^ (p - 1) * b := by
    rw [← Real.rpow_add_one hb.ne']; congr 1; ring
  have ea2 : a ^ q = a ^ (p - 1) * a * a ^ (q - p) := by
    rw [← Real.rpow_add_one ha.ne', ← Real.rpow_add ha]; congr 1; ring
  have eb2 : b ^ q = b ^ (p - 1) * b * b ^ (q - p) := by
    rw [← Real.rpow_add_one hb.ne', ← Real.rpow_add hb]; congr 1; ring
  have ea3 : a ^ (q - 1) = a ^ (p - 1) * a ^ (q - p) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have eb3 : b ^ (q - 1) = b ^ (p - 1) * b ^ (q - p) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  rw [ea1, eb1, ea2, eb2, ea3, eb3]
  set A1 := a ^ (p - 1) with hA1
  set B1 := b ^ (p - 1) with hB1
  set Ar := a ^ (q - p) with hAr
  set Br := b ^ (q - p) with hBr
  have hA1p : 0 < A1 := Real.rpow_pos_of_pos ha _
  have hB1p : 0 < B1 := Real.rpow_pos_of_pos hb _
  have hArp : 0 < Ar := Real.rpow_pos_of_pos ha _
  have hBrp : 0 < Br := Real.rpow_pos_of_pos hb _
  have hprod : 0 ≤ (a - b) * (Ar - Br) := by
    rcases le_total a b with h | h
    · have : Ar ≤ Br := Real.rpow_le_rpow ha.le h hr
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : Br ≤ Ar := Real.rpow_le_rpow hb.le h hr
      exact mul_nonneg (by linarith) (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hA1p.le hB1p.le) hprod]

lemma at_neg_one :
    ((1/3:ℝ) ^ (-1:ℝ) + (2/3:ℝ) ^ (-1:ℝ)) / ((1/3:ℝ) ^ ((-1:ℝ) - 1) + (2/3:ℝ) ^ ((-1:ℝ) - 1))
      = 2 / 5 := by
  have e : (-1:ℝ) - 1 = -((2:ℕ):ℝ) := by norm_num
  rw [Real.rpow_neg_one, Real.rpow_neg_one, e, Real.rpow_neg (by norm_num),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-- coordination parity structure with an empty `HH` cell -/
lemma gt_of_vals (f : ℝ → ℝ → ℝ) (h1 : f (2/3) (2/3) = 2/3) (h2 : f (2/3) 0 = 2/3)
    (h3 : f 0 (2/3) = 2/3) : ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have h := (RegGen_parity_ge.{u} f (1/2) (1/4) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)).2.2.1
  rw [show (1/2:ℝ) / (1/4 + 1/2) = 2/3 by norm_num, show (0:ℝ) / (1/4 + 0) = 0 by norm_num,
    h1, h2, h3] at h
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  norm_num

/-- anti-coordination parity structure `(4,2,1)/9` -/
lemma gt_of_vals_anti (f : ℝ → ℝ → ℝ) (h1 : f (1/3) (1/3) = 1/3) (h2 : f (2/3) (2/3) = 2/3)
    (h3 : f (1/3) (2/3) ≤ 41/100) (h4 : f (2/3) (1/3) ≤ 41/100) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have h := (RegGen_parity_ge.{u} f (4/9) (2/9) (1/9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1
  rw [show (2/9:ℝ) / (4/9 + 2/9) = 1/3 by norm_num, show (2/9:ℝ) / (1/9 + 2/9) = 2/3 by norm_num,
    h1, h2] at h
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  have s1 : (59/100 : ℝ) ^ 2 ≤ (1 - f (1/3) (2/3)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have s2 : (59/100 : ℝ) ^ 2 ≤ (1 - f (2/3) (1/3)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [s1, s2]

end R01Leh

namespace LehNeg

noncomputable def Hpoly (t : ℝ) : ℝ := -t^15/16384 + 7*t^14/4096 - 173*t^13/8192 + 309*t^12/2048 - 11065*t^11/16384 + 7555*t^10/4096 - 9111*t^9/4096 - 4037*t^8/1024 + 24347*t^7/1024 - 6495*t^6/128 + 3537*t^5/64 - 55*t^4/4 - 389*t^3/8 + 77*t^2 - 54*t + 16

set_option maxHeartbeats 2000000 in
lemma Hpoly_pos (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/2) : 0 < Hpoly t := by
  have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ 7516192768 * Y ^ (15:ℕ) + 98247376896 * X * Y ^ (14:ℕ) + 596597800960 * X ^ (2:ℕ) * Y ^ (13:ℕ) + 2231864655872 * X ^ (3:ℕ) * Y ^ (12:ℕ) + 5749728083968 * X ^ (4:ℕ) * Y ^ (11:ℕ) + 10797342523392 * X ^ (5:ℕ) * Y ^ (10:ℕ) + 15253455306752 * X ^ (6:ℕ) * Y ^ (9:ℕ) + 16484110610432 * X ^ (7:ℕ) * Y ^ (8:ℕ) + 13712598718464 * X ^ (8:ℕ) * Y ^ (7:ℕ) + 8756338659584 * X ^ (9:ℕ) * Y ^ (6:ℕ) + 4239785750400 * X ^ (10:ℕ) * Y ^ (5:ℕ) + 1519169430256 * X ^ (11:ℕ) * Y ^ (4:ℕ) + 385986349568 * X ^ (12:ℕ) * Y ^ (3:ℕ) + 64468310776 * X ^ (13:ℕ) * Y ^ (2:ℕ) + 6095746152 * X ^ (14:ℕ) * Y + 222381823 * X ^ (15:ℕ) := by
    intro X Y hX hY; positivity
  have hk := key t (1/2 - t) h0 (by linarith)
  have e : (16384:ℝ) * (Hpoly t - 2) = 7516192768 * (1/2 - t) ^ (15:ℕ) + 98247376896 * t * (1/2 - t) ^ (14:ℕ) + 596597800960 * t ^ (2:ℕ) * (1/2 - t) ^ (13:ℕ) + 2231864655872 * t ^ (3:ℕ) * (1/2 - t) ^ (12:ℕ) + 5749728083968 * t ^ (4:ℕ) * (1/2 - t) ^ (11:ℕ) + 10797342523392 * t ^ (5:ℕ) * (1/2 - t) ^ (10:ℕ) + 15253455306752 * t ^ (6:ℕ) * (1/2 - t) ^ (9:ℕ) + 16484110610432 * t ^ (7:ℕ) * (1/2 - t) ^ (8:ℕ) + 13712598718464 * t ^ (8:ℕ) * (1/2 - t) ^ (7:ℕ) + 8756338659584 * t ^ (9:ℕ) * (1/2 - t) ^ (6:ℕ) + 4239785750400 * t ^ (10:ℕ) * (1/2 - t) ^ (5:ℕ) + 1519169430256 * t ^ (11:ℕ) * (1/2 - t) ^ (4:ℕ) + 385986349568 * t ^ (12:ℕ) * (1/2 - t) ^ (3:ℕ) + 64468310776 * t ^ (13:ℕ) * (1/2 - t) ^ (2:ℕ) + 6095746152 * t ^ (14:ℕ) * (1/2 - t) + 222381823 * t ^ (15:ℕ) := by unfold Hpoly; ring
  rw [← e] at hk
  have := (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 16384)).1 hk
  linarith

lemma Epoly_pos (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1/2) :
    let s := 1 - t / 2
    let Ab := (1 - 2 * t) * s ^ 3 + 2 * t * s ^ 4
    (1 + s ^ 2) ^ 4 * (1 + Ab) ^ 2 < 8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) := by
  intro s Ab
  have hH := Hpoly_pos t h0.le h1
  have e : 8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) - (1 + s ^ 2) ^ 4 * (1 + Ab) ^ 2
      = t ^ 3 * Hpoly t := by
    simp only [s, Ab]; unfold Hpoly; ring
  have : 0 < t ^ 3 * Hpoly t := by positivity
  linarith

lemma chord {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) :
    (s ^ 2) ^ (3/2 + t) ≤ (1 - 2 * t) * s ^ 3 + 2 * t * s ^ 4 := by
  have e1 : (s ^ 2) ^ (3/2 + t) = (s ^ 3) ^ (1 - 2 * t) * (s ^ 4) ^ (2 * t) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_natCast s 3, ← Real.rpow_natCast s 4,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  rw [e1]
  exact Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith) (by positivity)
    (by positivity) (by ring)

lemma lval {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ^ p + y ^ p) / (x ^ (p - 1) + y ^ (p - 1)) = (x + y * (y / x) ^ (p - 1)) / (1 + (y / x) ^ (p - 1)) := by
  have e1 : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  have e2 : y ^ p = y ^ (p - 1) * y := by
    rw [← Real.rpow_add_one hy.ne']; congr 1; ring
  have e3 : (y / x) ^ (p - 1) = y ^ (p - 1) / x ^ (p - 1) := Real.div_rpow hy.le hx.le _
  have hX : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx _
  have hY : 0 < y ^ (p - 1) := Real.rpow_pos_of_pos hy _
  rw [e1, e2, e3]
  field_simp

lemma diag {x p : ℝ} (hx : 0 < x) : (x ^ p + x ^ p) / (x ^ (p - 1) + x ^ (p - 1)) = x := by
  rw [Real.rpow_sub_one hx.ne']
  have : 0 < x ^ p := Real.rpow_pos_of_pos hx _
  field_simp

end LehNeg

/-- **Lehmer means `L_p` with `p < -1/2` are not general-minimax.** -/
lemma Reg01_lehmer_mean_lt_neg_half (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    p < -1/2 → ((1 / 4 : ℝ) : EReal) < Reg.{u} L (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  intro L hp
  rcases le_or_gt p (-1) with h | h
  · have h13 : (0:ℝ) < 1/3 := by norm_num
    have h23 : (0:ℝ) < 2/3 := by norm_num
    apply R01Leh.gt_of_vals_anti
    · show (if 0 < (1/3:ℝ) ∧ 0 < (1/3:ℝ) then _ else _) = _
      rw [if_pos ⟨h13, h13⟩, LehNeg.diag h13]
    · show (if 0 < (2/3:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) = _
      rw [if_pos ⟨h23, h23⟩, LehNeg.diag h23]
    · show (if 0 < (1/3:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) ≤ _
      rw [if_pos ⟨h13, h23⟩]
      have := R01Leh.mono h13 h23 h
      rw [R01Leh.at_neg_one] at this
      linarith
    · show (if 0 < (2/3:ℝ) ∧ 0 < (1/3:ℝ) then _ else _) ≤ _
      rw [if_pos ⟨h23, h13⟩]
      have := R01Leh.mono h23 h13 h
      have e : ((2/3:ℝ) ^ (-1:ℝ) + (1/3:ℝ) ^ (-1:ℝ)) / ((2/3:ℝ) ^ ((-1:ℝ) - 1) + (1/3:ℝ) ^ ((-1:ℝ) - 1))
          = 2 / 5 := by rw [add_comm, add_comm ((2/3:ℝ) ^ _)]; exact R01Leh.at_neg_one
      rw [e] at this
      linarith
  set t := -1/2 - p with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t ≤ 1/2 := by rw [ht]; linarith
  set s := 1 - t / 2 with hs
  have s0 : 0 < s := by rw [hs]; linarith
  have s1 : s < 1 := by rw [hs]; linarith
  set W := 1 + s ^ 2 with hW
  have W0 : 0 < W := by positivity
  set x := s ^ 2 / W with hx
  set y := 1 / W with hy
  have x0 : 0 < x := by positivity
  have y0 : 0 < y := by positivity
  clear_value x y W s t
  have hxy : x + y = 1 := by rw [hx, hy, hW]; field_simp; ring
  have s21 : 0 ≤ 1 - s ^ 2 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s) (by linarith : (0:ℝ) ≤ 1 + s); linarith
  have hpar := (RegGen_parity_ge.{u} L (y ^ 2) (x * y) (x ^ 2) (by positivity) (by positivity)
    (by positivity) (by nlinarith [hxy])).1
  have r1 : x * y / (y ^ 2 + x * y) = x := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x * y)) * hxy
  have r2 : x * y / (x ^ 2 + x * y) = y := by
    rw [div_eq_iff (by positivity)]; linear_combination (-(x * y)) * hxy
  rw [r1, r2] at hpar
  have Lxx : L x x = x := by
    show (if 0 < x ∧ 0 < x then _ else _) = _; rw [if_pos ⟨x0, x0⟩, LehNeg.diag x0]
  have Lyy : L y y = y := by
    show (if 0 < y ∧ 0 < y then _ else _) = _; rw [if_pos ⟨y0, y0⟩, LehNeg.diag y0]
  set A := (y / x) ^ (p - 1) with hA
  have hyx : y / x = (s ^ 2)⁻¹ := by rw [hx, hy]; field_simp
  have hA' : A = (s ^ 2) ^ (3/2 + t) := by
    rw [hA, hyx, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; rw [ht]; ring
  have A0 : 0 < A := by rw [hA']; positivity
  have Lxy : L x y = (x + y * A) / (1 + A) := by
    show (if 0 < x ∧ 0 < y then _ else _) = _; rw [if_pos ⟨x0, y0⟩, LehNeg.lval x0 y0]
  have Lyx : L y x = (x + y * A) / (1 + A) := by
    show (if 0 < y ∧ 0 < x then _ else _) = _; rw [if_pos ⟨y0, x0⟩, add_comm (y ^ p), add_comm (y ^ (p - 1)),
      LehNeg.lval x0 y0]
  rw [Lxx, Lyy, Lxy, Lyx] at hpar
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hpar
  set Ab := (1 - 2 * t) * s ^ 3 + 2 * t * s ^ 4 with hAb
  have hAA : A ≤ Ab := by rw [hA', hAb]; exact LehNeg.chord s0 ht0.le ht1
  have Ab0 : 0 < Ab := lt_of_lt_of_le A0 hAA
  have hE := LehNeg.Epoly_pos t ht0 ht1
  simp only [] at hE
  rw [← hs, ← hAb, ← hW] at hE
  -- 1 - m ≥ (1 + s²Ab)/(W(1+Ab)) ≥ 0
  have e1m : 1 - (x + y * A) / (1 + A) = (1 + s ^ 2 * A) / (W * (1 + A)) := by
    rw [hx, hy, hW]; field_simp; ring
  have hmono : (1 + s ^ 2 * Ab) / (W * (1 + Ab)) ≤ (1 + s ^ 2 * A) / (W * (1 + A)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (Ab - A) * (1 - s ^ 2) := mul_nonneg (by linarith) s21
    nlinarith [W0]
  have hsq : ((1 + s ^ 2 * Ab) / (W * (1 + Ab))) ^ 2 ≤ (1 - (x + y * A) / (1 + A)) ^ 2 := by
    rw [e1m]; exact pow_le_pow_left₀ (by positivity) hmono 2
  have hfin : 1 / 4 < 2 * (x ^ 2 * y ^ 2) + 2 * (x * y) * ((1 + s ^ 2 * Ab) / (W * (1 + Ab))) ^ 2 := by
    have e : 2 * (x ^ 2 * y ^ 2) + 2 * (x * y) * ((1 + s ^ 2 * Ab) / (W * (1 + Ab))) ^ 2 - 1 / 4
        = (8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) - W ^ 4 * (1 + Ab) ^ 2)
          / (4 * W ^ 4 * (1 + Ab) ^ 2) := by
      rw [hx, hy, hW]; field_simp; ring
    have : 0 < (8 * s ^ 2 * (s ^ 2 * (1 + Ab) ^ 2 + (1 + s ^ 2 * Ab) ^ 2) - W ^ 4 * (1 + Ab) ^ 2)
          / (4 * W ^ 4 * (1 + Ab) ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  have hxy0 : 0 ≤ x * y := by positivity
  linarith [mul_le_mul_of_nonneg_left hsq hxy0]


lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

/-- **Exact characterization for `Reg_{0,1}`: the Lehmer mean `L_p` is minimax over
known-state structures iff `-1/2 ≤ p ≤ 1`.** -/
theorem Reg01_lehmer_mean_iff_aux (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    Reg.{u} L (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ (-1/2 ≤ p ∧ p ≤ 1) := by
  intro L
  have hlow : ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} L (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
    refine le_trans ?_ (RegGen_ge_diag.{u} L (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (L (1 / 2) (1 / 2) - 1 / 2)]
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.1 hc with h1 | h1
    · have h2 := Reg01_lehmer_mean_lt_neg_half.{u} p (not_le.1 h1)
      rw [h] at h2; exact lt_irrefl _ h2
    · have hp : 1 < p := not_le.1 h1
      have hp0 : (0:ℝ) < 2/3 := by norm_num
      have h2 : ((1 / 4 : ℝ) : EReal) < Reg.{u} L (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
        apply R01Leh.gt_of_vals
        · show (if 0 < (2/3:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) = _
          rw [if_pos ⟨hp0, hp0⟩, LehNeg.diag hp0]
        · show (if 0 < (2/3:ℝ) ∧ 0 < (0:ℝ) then _ else _) = _
          rw [if_neg (by norm_num), if_pos hp]; norm_num
        · show (if 0 < (0:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) = _
          rw [if_neg (by norm_num), if_pos hp]; norm_num
      rw [h] at h2; exact lt_irrefl _ h2
  · intro h
    refine le_antisymm ?_ hlow
    exact (reg01_le_gen.{u} L).trans ((RegGen_lehmer_mean_iff.{u} p).2 h).le

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    Reg.{u} L (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ (-1/2 ≤ p ∧ p ≤ 1) :=
  Reg01_lehmer_mean_iff_aux.{u} p
