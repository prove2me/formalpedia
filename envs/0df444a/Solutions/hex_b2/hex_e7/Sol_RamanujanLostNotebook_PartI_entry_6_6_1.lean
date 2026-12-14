-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:35.39497+00:00
-- url     : https://prove2.me/submissions/4648a8d9-0e06-4a61-b711-529323849eef

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_1`

Title: Approximate location of the smallest real zero.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.1, p. 165, eq. (6.6.1)–(6.6.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open scoped BigOperators Topology

noncomputable section

/-- The polynomial of Entry 6.6.1, p. 165. -/
def P5 (x : ℝ) : ℝ :=
  1 - 2*x - x^2 + x^3 + 2*x^4 + 2*x^5 + x^6 - x^7 - 4*x^8 - 4*x^9 - x^10
    + 2*x^11 + 2*x^12 + 4*x^13 + 2*x^14 - 2*x^15 - x^18 - x^21 - x^25

/-- The box value of `P5'` on `[a,b]` (positive coefficients at `b`, negative at `a`). -/
def V (a b : ℝ) : ℝ :=
  3*b^2 + 8*b^3 + 10*b^4 + 6*b^5 + 22*b^10 + 24*b^11 + 52*b^12 + 28*b^13
  - 2 - 2*a - 7*a^6 - 32*a^7 - 36*a^8 - 10*a^9 - 30*a^14
    - 18*a^17 - 21*a^20 - 25*a^24

/-- Monomial box lemma: `a ≤ x ≤ y ≤ b` implies
`(y-x) * i * a^(i-1) ≤ y^i - x^i ≤ (y-x) * i * b^(i-1)` for `i ≥ 1`. -/
theorem monom_box {a x y b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (i : ℕ) (hi : 1 ≤ i) :
    (y - x) * (i:ℝ) * a^(i-1) ≤ y^i - x^i ∧
      y^i - x^i ≤ (y - x) * (i:ℝ) * b^(i-1) := by
  have hgeom : (∑ j ∈ Finset.range i, y^j * x^(i-1-j)) * (y-x) = y^i - x^i :=
    geom_sum₂_mul y x i
  have hsum_lo : (i:ℝ) * a^(i-1) ≤ ∑ j ∈ Finset.range i, y^j * x^(i-1-j) := by
    have hconst : (i:ℝ) * a^(i-1) = ∑ j ∈ Finset.range i, a^(i-1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < i := Finset.mem_range.mp hj
    have h3 := mul_le_mul (pow_le_pow_left₀ ha (le_trans hax hxy) j)
      (pow_le_pow_left₀ ha hax (i-1-j)) (pow_nonneg ha _)
      (pow_nonneg (le_trans ha (le_trans hax hxy)) _)
    have he : a^j * a^(i-1-j) = a^(i-1) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ i-1)]
    simpa [he] using h3
  have hsum_hi : (∑ j ∈ Finset.range i, y^j * x^(i-1-j)) ≤ (i:ℝ) * b^(i-1) := by
    have hconst : (i:ℝ) * b^(i-1) = ∑ j ∈ Finset.range i, b^(i-1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < i := Finset.mem_range.mp hj
    have h1 : y^j ≤ b^j := pow_le_pow_left₀ (le_trans ha (le_trans hax hxy)) hyb j
    -- (base nonneg from a ≤ x ≤ y, and y ≤ b)
    have h2 : x^(i-1-j) ≤ b^(i-1-j) :=
      pow_le_pow_left₀ (le_trans ha hax) (le_trans hxy hyb) (i-1-j)
    have h3 := mul_le_mul h1 h2 (pow_nonneg (le_trans ha hax) _)
      (pow_nonneg (le_trans ha (le_trans (le_trans hax hxy) hyb)) _)
    have he : b^j * b^(i-1-j) = b^(i-1) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ i-1)]
    linarith
  constructor
  · have h := mul_le_mul_of_nonneg_right hsum_lo (by linarith : 0 ≤ y - x)
    rw [hgeom] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right hsum_hi (by linarith : 0 ≤ y - x)
    rw [hgeom] at h
    linarith

/-- `P5` is decreasing on any box `[a,b]` on which `V a b ≤ 0`. -/
theorem P5_box (a b x y : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hV : V a b ≤ 0) : P5 y ≤ P5 x := by
  have h1 := monom_box ha hax hxy hyb 1 (le_refl 1)
  have h2 := monom_box ha hax hxy hyb 2 (by norm_num)
  have h3 := monom_box ha hax hxy hyb 3 (by norm_num)
  have h4 := monom_box ha hax hxy hyb 4 (by norm_num)
  have h5 := monom_box ha hax hxy hyb 5 (by norm_num)
  have h6 := monom_box ha hax hxy hyb 6 (by norm_num)
  have h7 := monom_box ha hax hxy hyb 7 (by norm_num)
  have h8 := monom_box ha hax hxy hyb 8 (by norm_num)
  have h9 := monom_box ha hax hxy hyb 9 (by norm_num)
  have h10 := monom_box ha hax hxy hyb 10 (by norm_num)
  have h11 := monom_box ha hax hxy hyb 11 (by norm_num)
  have h12 := monom_box ha hax hxy hyb 12 (by norm_num)
  have h13 := monom_box ha hax hxy hyb 13 (by norm_num)
  have h14 := monom_box ha hax hxy hyb 14 (by norm_num)
  have h15 := monom_box ha hax hxy hyb 15 (by norm_num)
  have h18 := monom_box ha hax hxy hyb 18 (by norm_num)
  have h21 := monom_box ha hax hxy hyb 21 (by norm_num)
  have h25 := monom_box ha hax hxy hyb 25 (by norm_num)
  have hdiff : P5 y - P5 x =
      (-2)*(y^1 - x^1) + (-1)*(y^2 - x^2) + 1*(y^3 - x^3) + 2*(y^4 - x^4)
      + 2*(y^5 - x^5) + 1*(y^6 - x^6) + (-1)*(y^7 - x^7) + (-4)*(y^8 - x^8)
      + (-4)*(y^9 - x^9) + (-1)*(y^10 - x^10) + 2*(y^11 - x^11) + 2*(y^12 - x^12)
      + 4*(y^13 - x^13) + 2*(y^14 - x^14) + (-2)*(y^15 - x^15)
      + (-1)*(y^18 - x^18) + (-1)*(y^21 - x^21) + (-1)*(y^25 - x^25) := by
    unfold P5; ring
  have hVeq : (y - x) * V a b =
      (-2)*((y-x)*1*a^0) + (-1)*((y-x)*2*a^1) + 1*((y-x)*3*b^2) + 2*((y-x)*4*b^3)
      + 2*((y-x)*5*b^4) + 1*((y-x)*6*b^5) + (-1)*((y-x)*7*a^6) + (-4)*((y-x)*8*a^7)
      + (-4)*((y-x)*9*a^8) + (-1)*((y-x)*10*a^9) + 2*((y-x)*11*b^10)
      + 2*((y-x)*12*b^11) + 4*((y-x)*13*b^12) + 2*((y-x)*14*b^13)
      + (-2)*((y-x)*15*a^14) + (-1)*((y-x)*18*a^17) + (-1)*((y-x)*21*a^20)
      + (-1)*((y-x)*25*a^24) := by
    unfold V; ring_nf
  have hVle : (y - x) * V a b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hV
  have hb1 : (-2)*(y^1 - x^1) ≤ (-2)*((y-x)*1*a^0) := by
    have h := mul_le_mul_of_nonpos_left h1.1 (by norm_num : (-2:ℝ) ≤ 0)
    simpa using h
  have hb2 : (-1)*(y^2 - x^2) ≤ (-1)*((y-x)*2*a^1) := by
    have h := mul_le_mul_of_nonpos_left h2.1 (by norm_num : (-1:ℝ) ≤ 0)
    simpa using h
  have hb3 : 1*(y^3 - x^3) ≤ 1*((y-x)*3*b^2) :=
    mul_le_mul_of_nonneg_left h3.2 (by norm_num)
  have hb4 : 2*(y^4 - x^4) ≤ 2*((y-x)*4*b^3) :=
    mul_le_mul_of_nonneg_left h4.2 (by norm_num)
  have hb5 : 2*(y^5 - x^5) ≤ 2*((y-x)*5*b^4) :=
    mul_le_mul_of_nonneg_left h5.2 (by norm_num)
  have hb6 : 1*(y^6 - x^6) ≤ 1*((y-x)*6*b^5) :=
    mul_le_mul_of_nonneg_left h6.2 (by norm_num)
  have hb7 : (-1)*(y^7 - x^7) ≤ (-1)*((y-x)*7*a^6) :=
    mul_le_mul_of_nonpos_left h7.1 (by norm_num)
  have hb8 : (-4)*(y^8 - x^8) ≤ (-4)*((y-x)*8*a^7) :=
    mul_le_mul_of_nonpos_left h8.1 (by norm_num)
  have hb9 : (-4)*(y^9 - x^9) ≤ (-4)*((y-x)*9*a^8) :=
    mul_le_mul_of_nonpos_left h9.1 (by norm_num)
  have hb10 : (-1)*(y^10 - x^10) ≤ (-1)*((y-x)*10*a^9) :=
    mul_le_mul_of_nonpos_left h10.1 (by norm_num)
  have hb11 : 2*(y^11 - x^11) ≤ 2*((y-x)*11*b^10) :=
    mul_le_mul_of_nonneg_left h11.2 (by norm_num)
  have hb12 : 2*(y^12 - x^12) ≤ 2*((y-x)*12*b^11) :=
    mul_le_mul_of_nonneg_left h12.2 (by norm_num)
  have hb13 : 4*(y^13 - x^13) ≤ 4*((y-x)*13*b^12) :=
    mul_le_mul_of_nonneg_left h13.2 (by norm_num)
  have hb14 : 2*(y^14 - x^14) ≤ 2*((y-x)*14*b^13) :=
    mul_le_mul_of_nonneg_left h14.2 (by norm_num)
  have hb15 : (-2)*(y^15 - x^15) ≤ (-2)*((y-x)*15*a^14) :=
    mul_le_mul_of_nonpos_left h15.1 (by norm_num)
  have hb18 : (-1)*(y^18 - x^18) ≤ (-1)*((y-x)*18*a^17) :=
    mul_le_mul_of_nonpos_left h18.1 (by norm_num)
  have hb21 : (-1)*(y^21 - x^21) ≤ (-1)*((y-x)*21*a^20) :=
    mul_le_mul_of_nonpos_left h21.1 (by norm_num)
  have hb25 : (-1)*(y^25 - x^25) ≤ (-1)*((y-x)*25*a^24) :=
    mul_le_mul_of_nonpos_left h25.1 (by norm_num)
  rw [← sub_nonpos, hdiff]
  linarith [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13,
    hb14, hb15, hb18, hb21, hb25, hVeq, hVle]

theorem V_box_1 : V 0 (2/5) < 0 := by unfold V; norm_num
theorem V_box_2 : V (2/5) (1/2) < 0 := by unfold V; norm_num
theorem V_box_3 : V (1/2) (27/50) < 0 := by unfold V; norm_num
theorem V_box_4 : V (27/50) (14/25) < 0 := by unfold V; norm_num
theorem V_box_5 : V (14/25) (577/1000) < 0 := by unfold V; norm_num

/-- `P5 x ≥ P5 x_lo` for all `0 < x ≤ x_lo`. -/
theorem P5_ge_xlo (x : ℝ) (hx0 : 0 < x) (hxle : x ≤ 576148/10^6) :
    P5 (576148/10^6) ≤ P5 x := by
  have h1 : P5 (2/5) ≤ P5 0 :=
    P5_box 0 (2/5) 0 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_1.le
  have h2 : P5 (1/2) ≤ P5 (2/5) :=
    P5_box (2/5) (1/2) (2/5) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_2.le
  have h3 : P5 (27/50) ≤ P5 (1/2) :=
    P5_box (1/2) (27/50) (1/2) (27/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_3.le
  have h4 : P5 (14/25) ≤ P5 (27/50) :=
    P5_box (27/50) (14/25) (27/50) (14/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_4.le
  have h5 : P5 (577/1000) ≤ P5 (14/25) :=
    P5_box (14/25) (577/1000) (14/25) (577/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_5.le
  have hV6 : V (14/25) (576148/10^6) < 0 := by unfold V; norm_num
  have h6 : P5 (576148/10^6) ≤ P5 (14/25) :=
    P5_box (14/25) (576148/10^6) (14/25) (576148/10^6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hV6.le
  rcases le_or_gt x (2/5) with hx | hxlo
  · have h := P5_box 0 (2/5) x (2/5) (by norm_num) hx0.le hx (le_refl _) V_box_1.le
    linarith [h, h6, h4, h3, h2]
  rcases le_or_gt x (1/2) with hx | hx2
  · have h := P5_box (2/5) (1/2) x (1/2) (by norm_num) hxlo.le hx (le_refl _) V_box_2.le
    linarith [h, h6, h4, h3, h2]
  rcases le_or_gt x (27/50) with hx | hx3
  · have h := P5_box (1/2) (27/50) x (27/50) (by norm_num) hx2.le hx (le_refl _) V_box_3.le
    linarith [h, h6, h4, h3]
  rcases le_or_gt x (14/25) with hx | hx4
  · have h := P5_box (27/50) (14/25) x (14/25) (by norm_num) hx3.le hx (le_refl _) V_box_4.le
    linarith [h, h6, h4]
  · have h := P5_box (14/25) (576148/10^6) x (576148/10^6)
      (by norm_num) hx4.le hxle (le_refl _) hV6.le
    exact h

/-- `P5 x_hi ≥ P5 x` for all `0 < x ≤ x_hi`. -/
theorem P5_ge_xhi (x : ℝ) (hx0 : 0 < x) (hxle : x ≤ 576149/10^6) :
    P5 (576149/10^6) ≤ P5 x := by
  have h1 : P5 (2/5) ≤ P5 0 :=
    P5_box 0 (2/5) 0 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_1.le
  have h2 : P5 (1/2) ≤ P5 (2/5) :=
    P5_box (2/5) (1/2) (2/5) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_2.le
  have h3 : P5 (27/50) ≤ P5 (1/2) :=
    P5_box (1/2) (27/50) (1/2) (27/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_3.le
  have h4 : P5 (14/25) ≤ P5 (27/50) :=
    P5_box (27/50) (14/25) (27/50) (14/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_4.le
  have h5 : P5 (577/1000) ≤ P5 (14/25) :=
    P5_box (14/25) (577/1000) (14/25) (577/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V_box_5.le
  have hV6 : V (14/25) (576149/10^6) < 0 := by unfold V; norm_num
  have h6 : P5 (576149/10^6) ≤ P5 (14/25) :=
    P5_box (14/25) (576149/10^6) (14/25) (576149/10^6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hV6.le
  rcases le_or_gt x (2/5) with hx | hxlo
  · have h := P5_box 0 (2/5) x (2/5) (by norm_num) hx0.le hx (le_refl _) V_box_1.le
    linarith [h, h6, h4, h3, h2]
  rcases le_or_gt x (1/2) with hx | hx2
  · have h := P5_box (2/5) (1/2) x (1/2) (by norm_num) hxlo.le hx (le_refl _) V_box_2.le
    linarith [h, h6, h4, h3, h2]
  rcases le_or_gt x (27/50) with hx | hx3
  · have h := P5_box (1/2) (27/50) x (27/50) (by norm_num) hx2.le hx (le_refl _) V_box_3.le
    linarith [h, h6, h4, h3]
  rcases le_or_gt x (14/25) with hx | hx4
  · have h := P5_box (27/50) (14/25) x (14/25) (by norm_num) hx3.le hx (le_refl _) V_box_4.le
    linarith [h, h6, h4]
  · have h := P5_box (14/25) (576149/10^6) x (576149/10^6)
      (by norm_num) hx4.le hxle (le_refl _) hV6.le
    exact h

theorem P5_xlo_pos : 0 < P5 (576148/10^6) := by
  unfold P5; norm_num

theorem P5_xhi_neg : P5 (576149/10^6) ≤ -8/10^8 := by
  unfold P5; norm_num

/-- Summability of the positive numerator terms (for `0 ≤ q < 1`). -/
theorem tR_summable' (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => tR a q n) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsumC : Summable (fun n : ℕ => ((tR a q n : ℝ) : ℂ)) := by
    have h := Entry_1_6_1.squareTerm_summable (a:ℂ) (q:ℂ) hqC
    refine h.congr (fun n => ?_)
    rw [Entry_1_6_1.squareTerm, RNotes.finiteQPoch_eq_prod_range, tR]
    push_cast <;> ring
  exact Complex.summable_ofReal.mp hsumC

/-- Summability of the positive denominator terms (for `0 ≤ q < 1`). -/
theorem sR_summable' (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => sR a q n) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsumC : Summable (fun n : ℕ => ((sR a q n : ℝ) : ℂ)) := by
    have h := Entry_1_6_1.squareTerm_summable ((a:ℂ)*(q:ℂ)) (q:ℂ) hqC
    refine h.congr (fun n => ?_)
    have he : n * (n+1) = n + n^2 := by ring
    rw [Entry_1_6_1.squareTerm, RNotes.finiteQPoch_eq_prod_range, sR, he, pow_add]
    push_cast <;> ring
  exact Complex.summable_ofReal.mp hsumC

/-- Antitonicity of the positive numerator terms for `a = 1`. -/
theorem tR_anti' (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 3/5) :
    ∀ i : ℕ, tR 1 q (i+2) ≤ tR 1 q (i+1) := by
  have hq1 : q < 1 := by linarith
  have hxk_lt : ∀ k : ℕ, q * q^k < 1 := by
    intro k
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (by omega)
  intro i
  have hP : 0 < ∏ k ∈ Finset.range (i+1), (1 - q * q^k) := by
    apply Finset.prod_pos
    intro k hk
    linarith [hxk_lt k]
  have hfac : 0 < 1 - q * q^(i+1) := by linarith [hxk_lt (i+1)]
  have hkey : q^(2*i+3) + q^(i+2) ≤ 1 := by
    have h1 : q^(2*i+3) ≤ q^3 := pow_le_pow_of_le_one hq0 hq1.le (by omega : 3 ≤ 2*i+3)
    have h2 : q^(i+2) ≤ q^2 := pow_le_pow_of_le_one hq0 hq1.le (by omega : 2 ≤ i+2)
    have h3 : q^3 ≤ (3/5)^3 := pow_le_pow_left₀ hq0 hq 3
    have h4 : q^2 ≤ (3/5)^2 := pow_le_pow_left₀ hq0 hq 2
    nlinarith [h1, h2, h3, h4]
  have hstep : 1^(i+1+1) * q^((i+1+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k))
      = 1^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) * (1 * q^(2*i+3)) := by
    have e1 : (i+1+1)^2 = (i+1)^2 + (2*i+3) := by ring
    rw [e1, pow_add q ((i+1)^2) (2*i+3), pow_succ (1:ℝ) (i+1)]
    ring
  have hbase : 0 ≤ 1^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0 _)) hP.le
  have hle : 1 * q^(2*i+3) ≤ 1 - q * q^(i+1) := by
    have hqq : q * q^(i+1) = q^(i+2) := by ring
    rw [hqq]; linarith [hkey]
  show tR 1 q (i+1+1) ≤ tR 1 q (i+1)
  unfold tR
  rw [Finset.prod_range_succ, div_le_div_iff₀ (mul_pos hP hfac) hP, hstep]
  calc 1^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) * (1 * q^(2*i+3))
      ≤ 1^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k))
          * (1 - q * q^(i+1)) := mul_le_mul_of_nonneg_left hle hbase
    _ = _ := by ring

/-- Antitonicity of the positive denominator terms for `a = 1`. -/
theorem sR_anti' (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 3/5) :
    ∀ n : ℕ, sR 1 q (n+1) ≤ sR 1 q n := by
  have hq1 : q < 1 := by linarith
  have hxk_lt : ∀ k : ℕ, q * q^k < 1 := by
    intro k
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (by omega)
  intro n
  have hP : 0 < ∏ k ∈ Finset.range n, (1 - q * q^k) := by
    apply Finset.prod_pos
    intro k hk
    linarith [hxk_lt k]
  have hfac : 0 < 1 - q * q^n := by linarith [hxk_lt n]
  have hkey : 1 * q^(2*n+2) + q^(n+1) ≤ 1 := by
    have h1 : 1 * q^(2*n+2) ≤ 1 * q^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by omega : 2 ≤ 2*n+2)) (by norm_num)
    have h2 : q^(n+1) ≤ q :=
      (pow_le_pow_of_le_one hq0 hq1.le (by omega : 1 ≤ n+1)).trans_eq (pow_one q)
    have h3 : q^2 ≤ (3/5)^2 := pow_le_pow_left₀ hq0 hq 2
    have h4 : q ≤ 3/5 := hq
    nlinarith [h1, h2, h3, h4]
  have hstep : 1^(n+1) * q^((n+1)*(n+1+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k))
      = 1^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (1 * q^(2*n+2)) := by
    have e1 : (n+1)*(n+1+1) = n*(n+1) + (2*n+2) := by ring
    rw [e1, pow_add q (n*(n+1)) (2*n+2), pow_succ (1:ℝ) n]
    ring
  have hbase : 0 ≤ 1^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0 _)) hP.le
  have hle : 1 * q^(2*n+2) ≤ 1 - q * q^n := by
    have hqq : q * q^n = q^(n+1) := by ring
    rw [hqq]; linarith [hkey]
  unfold sR
  rw [Finset.prod_range_succ, div_le_div_iff₀ (mul_pos hP hfac) hP, hstep]
  calc 1^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (1 * q^(2*n+2))
      ≤ 1^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (1 - q * q^n) :=
        mul_le_mul_of_nonneg_left hle hbase
    _ = _ := by ring

/-- `∑_{n<6} (-1)^n tR 1 x n = P5 x / (x;x)_5` for `0 ≤ x < 1`. -/
theorem S6_eq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ n ∈ Finset.range 6, (-1:ℝ)^n * tR 1 x n = P5 x / ∏ k ∈ Finset.range 5, (1 - x*x^k) := by
  have hxk_lt : ∀ k : ℕ, 1 ≤ k → x^k < 1 := fun k hk => pow_lt_one₀ hx0 hx1 (by omega)
  have h1 : (1 - x) ≠ 0 := by have := hxk_lt 1 (le_refl 1); linarith
  have h2 : (1 - x^2) ≠ 0 := by have := hxk_lt 2 (by norm_num); linarith
  have h3 : (1 - x^3) ≠ 0 := by have := hxk_lt 3 (by norm_num); linarith
  have h4 : (1 - x^4) ≠ 0 := by have := hxk_lt 4 (by norm_num); linarith
  have h5 : (1 - x^5) ≠ 0 := by have := hxk_lt 5 (by norm_num); linarith
  have hden : (∏ k ∈ Finset.range 5, (1 - x * x^k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hk' : k < 5 := Finset.mem_range.mp hk
    have hxk : x * x^k < 1 := by
      rw [← pow_succ']; exact pow_lt_one₀ hx0 hx1 (by omega)
    linarith
  rw [eq_div_iff hden]
  unfold tR P5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.zero_pow, zero_pow, pow_zero, one_pow, one_mul, mul_one,
    zero_add]
  field_simp [h1, h2, h3, h4, h5]
  ring

/-- Positivity of `rrNumR 1` on `(0, x_lo]`. -/
theorem rrNumR_pos_on (x : ℝ) (hx0 : 0 < x) (hxle : x ≤ 576148/10^6) :
    0 < rrNumR 1 x := by
  have hx1 : x < 1 := by norm_num at hxle ⊢; linarith
  have hxq : x ≤ 3/5 := by norm_num at hxle ⊢; linarith
  have hanti := tR_anti' x hx0.le hxq
  have hsum := tR_summable' 1 x hx0.le hx1
  have h : (1 - ∑ i ∈ Finset.range 5, (-1:ℝ)^i * tR 1 x (i+1)) ≤ rrNumR 1 x :=
    (ch6_rr_alternating_num 1 x hanti hsum 2).1
  have ht0 : tR 1 x 0 = 1 := by unfold tR; norm_num
  have hsum6 : (1 - ∑ i ∈ Finset.range 5, (-1:ℝ)^i * tR 1 x (i+1))
      = ∑ n ∈ Finset.range 6, (-1:ℝ)^n * tR 1 x n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, ht0]
    ring
  have hS6 : 0 < ∑ n ∈ Finset.range 6, (-1:ℝ)^n * tR 1 x n := by
    rw [S6_eq x hx0.le hx1]
    have hdenpos : 0 < ∏ k ∈ Finset.range 5, (1 - x * x^k) := by
      apply Finset.prod_pos
      intro k hk
      have hk' : k < 5 := Finset.mem_range.mp hk
      have hxk : x * x^k < 1 := by
        rw [← pow_succ']; exact pow_lt_one₀ hx0.le hx1 (by omega)
      linarith
    apply div_pos
    · have := P5_ge_xlo x hx0 hxle
      linarith [P5_xlo_pos]
    · exact hdenpos
  linarith

/-- Negativity of `rrNumR 1` at `x_hi`. -/
theorem rrNumR_neg_at : rrNumR 1 (576149/10^6) < 0 := by
  set x : ℝ := 576149/10^6 with hxdef
  have hx0 : (0:ℝ) < x := by rw [hxdef]; norm_num
  have hx1 : x < 1 := by rw [hxdef]; norm_num
  have hxq : x ≤ 3/5 := by rw [hxdef]; norm_num
  have hanti := tR_anti' x hx0.le hxq
  have hsum := tR_summable' 1 x hx0.le hx1
  have h : rrNumR 1 x ≤ 1 - ∑ i ∈ Finset.range 6, (-1:ℝ)^i * tR 1 x (i+1) :=
    (ch6_rr_alternating_num 1 x hanti hsum 3).2
  have ht0 : tR 1 x 0 = 1 := by unfold tR; norm_num
  have hsum6 : (1 - ∑ i ∈ Finset.range 6, (-1:ℝ)^i * tR 1 x (i+1))
      = (∑ n ∈ Finset.range 6, (-1:ℝ)^n * tR 1 x n) + tR 1 x 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, ht0]
    ring
  have hS6 : ∑ n ∈ Finset.range 6, (-1:ℝ)^n * tR 1 x n
      = P5 x / ∏ k ∈ Finset.range 5, (1 - x*x^k) := S6_eq x hx0.le hx1
  have hx6 : 0 < 1 - x^6 := by
    have := pow_lt_one₀ hx0.le hx1 (by norm_num : (6:ℕ) ≠ 0); linarith
  have hx6le : x^6 ≤ (3/5)^6 := pow_le_pow_left₀ hx0.le hxq 6
  have hx36 : x^36 ≤ (3/5)^36 := pow_le_pow_left₀ hx0.le hxq 36
  have hP5 : P5 x ≤ -8/10^8 := by rw [hxdef]; exact P5_xhi_neg
  have hnum : P5 x + x^36 / (1 - x^6) < 0 := by
    have hx36' : x^36 / (1 - x^6) ≤ (3/5)^36 / (1 - (3/5)^6) := by
      rw [div_le_div_iff₀ hx6 (by norm_num : (0:ℝ) < 1 - (3/5)^6)]
      nlinarith [hx36, hx6le]
    have hval : (3/5:ℝ)^36 / (1 - (3/5:ℝ)^6) < 2/10^8 := by
      have hpow : (3/5:ℝ)^36 ≤ 11/10^9 := by norm_num
      have hden : (9/10:ℝ) ≤ 1 - (3/5:ℝ)^6 := by norm_num
      have hle : (3/5:ℝ)^36 / (1 - (3/5:ℝ)^6) ≤ (11/10^9:ℝ)/(9/10) :=
        div_le_div₀ (by norm_num : (0:ℝ) ≤ 11/10^9) hpow (by norm_num : (0:ℝ) < 9/10) hden
      have hlt : (11/10^9:ℝ)/(9/10) < 2/10^8 := by norm_num
      linarith
    linarith [hP5, hx36', hval]
  have hdenpos : 0 < ∏ k ∈ Finset.range 5, (1 - x * x^k) := by
    apply Finset.prod_pos
    intro k hk
    have hk' : k < 5 := Finset.mem_range.mp hk
    have hxk : x * x^k < 1 := by
      rw [← pow_succ']; exact pow_lt_one₀ hx0.le hx1 (by omega)
    linarith
  have hprod6 : ∏ k ∈ Finset.range 6, (1 - x * x^k)
      = (∏ k ∈ Finset.range 5, (1 - x * x^k)) * (1 - x^6) := by
    rw [Finset.prod_range_succ]
    ring
  have ht6 : tR 1 x 6 = x^36 / ∏ k ∈ Finset.range 6, (1 - x * x^k) := by
    unfold tR
    norm_num
  have hmain : (∑ n ∈ Finset.range 6, (-1:ℝ)^n * tR 1 x n) + tR 1 x 6 < 0 := by
    rw [hS6, ht6, hprod6]
    have heq : P5 x / ∏ k ∈ Finset.range 5, (1 - x * x^k)
        + x^36 / ((∏ k ∈ Finset.range 5, (1 - x * x^k)) * (1 - x^6))
        = (P5 x + x^36 / (1 - x^6)) / ∏ k ∈ Finset.range 5, (1 - x * x^k) := by
      rw [add_div, div_div, mul_comm (1 - x^6)]
    rw [heq]
    exact div_neg_of_neg_of_pos (by linarith) hdenpos
  linarith

/-- Nonvanishing of `rrDenR 1` on `[x_lo, x_hi]`. -/
theorem rrDenR_ne_on (x : ℝ) (hx0 : 0 < x) (hxle : x ≤ 576149/10^6) :
    rrDenR 1 x ≠ 0 := by
  have hx1 : x < 1 := by norm_num at hxle ⊢; linarith
  have hxq : x ≤ 3/5 := by norm_num at hxle ⊢; linarith
  have hanti := sR_anti' x hx0.le hxq
  have hsum := sR_summable' 1 x hx0.le hx1
  have h := ch6_rr_alternating_den 1 x hanti hsum
  have hs1 : sR 1 x 1 = x^2 / (1 - x) := by
    unfold sR
    simp only [one_pow, one_mul, Finset.prod_range_one, pow_one, mul_one]
    ring
  have hbound : 1 - 9/10 ≤ 1 - sR 1 x 1 := by
    rw [hs1]
    have hden : 0 < 1 - x := by linarith
    have hx2 : x^2 ≤ (3/5)^2 := pow_le_pow_left₀ hx0.le hxq 2
    have hdiv : x^2 / (1 - x) ≤ 9/10 := by
      rw [div_le_iff₀ hden]
      nlinarith [hx2, hxq]
    linarith
  have : 0 < rrDenR 1 x := by linarith
  exact ne_of_gt this

/-- For `-1 < x ≤ 0`, every term of the numerator series is nonnegative and the
`n = 0` term is `1`, so `rrNumR 1 x ≥ 1`. -/
theorem rrNumR_ge_one_of_nonpos (x : ℝ) (hx0 : -1 < x) (hxle : x ≤ 0) :
    1 ≤ rrNumR 1 x := by
  have hq : ‖(x:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hxle]
    linarith
  have hsumC := ch6_summable_num 1 x hq
  have hsum : Summable (fun n : ℕ => (-1:ℝ)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)) := by
    have hcast : Summable (fun n : ℕ =>
        (((-1:ℝ)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k) : ℝ) : ℂ)) := by
      refine hsumC.congr (fun n => ?_)
      rw [qPoch_eq_finite, RNotes.finiteQPoch_eq_prod_range]
      push_cast
      ring
    exact Complex.summable_ofReal.mp hcast
  have hxabs : |x| < 1 := abs_lt.mpr ⟨hx0, by linarith⟩
  have hxk_lt : ∀ k : ℕ, x * x^k < 1 := by
    intro k
    rw [← pow_succ']
    have hlt : |x^(k+1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg x) hxabs (by omega)
    have h2 := (abs_lt.mp hlt).2
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ (-1:ℝ)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k) := by
    intro n
    have h1 : (-1:ℝ)^n * x^(n^2) = (-x)^(n^2) := by
      rw [show (-1:ℝ)^n = (-1:ℝ)^(n^2) by
        apply neg_one_pow_congr
        exact (Nat.even_pow' (by norm_num : (2:ℕ) ≠ 0)).symm]
      rw [← mul_pow]
      simp
    have hden : 0 < ∏ k ∈ Finset.range n, (1 - x * x^k) := by
      apply Finset.prod_pos
      intro k hk
      linarith [hxk_lt k]
    rw [h1]
    exact div_nonneg (pow_nonneg (by linarith) _) hden.le
  rw [rrNumR]
  have h := hsum.sum_le_tsum ({0} : Finset ℕ) (by
    intro n hn
    exact hnonneg n)
  have hsum0 : (∑ n ∈ ({0} : Finset ℕ),
      (-1:ℝ)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)) = 1 := by
    rw [Finset.sum_singleton]
    norm_num
  simpa [hsum0] using h

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open scoped BigOperators Topology
/-- Main theorem: the least real zero is within `10⁻⁶` of `576148/10⁶`. -/
theorem solution :
    ∃ r : ℝ, ch6LeastZero 1 r ∧
      (∀ x : ℝ, -1 < x → x < r →
        ch6RRNum 1 x ≠ 0 ∨ ch6RRDen 1 x = 0) ∧
      |r - (576148 / 1000000 : ℝ)| < (1 / 1000000 : ℝ) := by
  have hxlo0 : (0:ℝ) < 576148/10^6 := by norm_num
  have hlohi : (576148/10^6 : ℝ) < 576149/10^6 := by norm_num
  have hhi1 : (576149/10^6 : ℝ) < 1 := by norm_num
  have hpos : ∀ x, 0 < x → x ≤ 576148/10^6 → 0 < rrNumR 1 x := rrNumR_pos_on
  have hneg : rrNumR 1 (576149/10^6) < 0 := rrNumR_neg_at
  have hden : ∀ x ∈ Set.Icc (576148/10^6) (576149/10^6), rrDenR 1 x ≠ 0 := by
    intro x hx
    exact rrDenR_ne_on x (lt_of_lt_of_le hxlo0 hx.1) hx.2
  have hcont : ContinuousOn (rrNumR 1) (Set.Icc (576148/10^6) (576149/10^6)) := by
    have h := continuousOn_rrNumR 1 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h.mono (by intro x hx; exact ⟨by linarith [hxlo0, hx.1], hx.2.trans (by norm_num)⟩)
  obtain ⟨r, hlo, hhi, hleast, _⟩ := ch6_leastZero_of_bracket 1 (576148/10^6) (576149/10^6)
    hxlo0 hlohi hhi1 hpos hneg hden hcont
  refine ⟨r, hleast, ?_, ?_⟩
  · intro x hx hxr
    by_cases hxle : x ≤ 0
    · left
      have hge : 1 ≤ rrNumR 1 x := rrNumR_ge_one_of_nonpos x hx hxle
      rw [ch6RRNum_eq_rrNumR]
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hge))
    · have hx0 : 0 < x := lt_of_not_ge hxle
      by_cases hxlo : x ≤ 576148/10^6
      · left
        have := rrNumR_pos_on x hx0 hxlo
        rw [ch6RRNum_eq_rrNumR]
        exact_mod_cast ne_of_gt this
      · exact hleast.2.2.2.2.2.2.2 x hx0 hxr
  · rw [abs_lt]
    constructor <;> linarith
