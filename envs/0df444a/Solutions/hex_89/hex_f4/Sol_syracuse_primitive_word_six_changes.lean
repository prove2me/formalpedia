-- Prove2me | solution 1 for syracuse_primitive_word_six_changes
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T03:23:09.948005+00:00
-- url     : https://prove2.me/submissions/76699640-d4ce-4774-b648-2362e85c59bd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation
import Theorems.hex_fc.hex_e8.Thm_SubspaceTheorem_p_adic_subspace_theorem

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Balance and the mechanical rotation

A maximum of the centered prefix walk gives a rotation whose prefixes lie
below the mean. If equal-length factors differ by at most one, conservation
of their sums identifies these prefixes with the lower mechanical word.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The sum of a window read in the periodic extension of the word. -/
private def windowSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w.getD ((i + j) % w.length) 0

/-- The sum of a list agrees with the sum over its valid positions. -/
private theorem sum_indexed_letters (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- A window no longer than a period is the corresponding rotated prefix. -/
private theorem windowSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : windowSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [sum_indexed_letters, hlen]
  unfold windowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [List.getElem_rotate, Nat.add_comm j i, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Every full-period window has the original letter sum. -/
private theorem windowSum_full {w : List ℕ} (hp : 0 < w.length) (i : ℕ) :
    windowSum w i w.length = w.sum := by
  rw [windowSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
  exact (List.rotate_perm w i).sum_eq

/-- Each letter contributes once at each offset when all starting cuts are summed. -/
private theorem sum_window_starts {w : List ℕ} (hp : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, windowSum w i k) = k * w.sum := by
  unfold windowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range k, w.sum := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [windowSum, Nat.add_comm j] using windowSum_full hp j
    _ = _ := by simp

/-- At a maximum of the centered prefix walk every following prefix lies below the mean. -/
private theorem exists_start_le_mean {w : List ℕ} (hp : 0 < w.length) :
    ∃ i < w.length, ∀ k ≤ w.length, windowSum w i k * w.length ≤ k * w.sum := by
  let center (i : ℕ) : ℤ := (w.length : ℤ) * (windowSum w 0 i : ℤ) - (i : ℤ) * w.sum
  have hsplit (i k : ℕ) : windowSum w 0 (i + k) = windowSum w 0 i + windowSum w i k := by
    simp only [windowSum, Nat.zero_add, Finset.sum_range_add]
  have hcenter (i k : ℕ) : center (i + k) =
      center i + (w.length : ℤ) * (windowSum w i k : ℤ) - (k : ℤ) * w.sum := by
    dsimp only [center]
    rw [hsplit]
    push_cast
    ring
  have hperiod (i : ℕ) : center (i + w.length) = center i := by
    rw [hcenter, windowSum_full hp]
    ring
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range w.length) center hne
  have hil := Finset.mem_range.mp hi
  refine ⟨i, hil, ?_⟩
  intro k hk
  have hend : center (i + k) ≤ center i := by
    by_cases hlt : i + k < w.length
    · exact hmax _ (Finset.mem_range.mpr hlt)
    · rw [show i + k = (i + k - w.length) + w.length by omega, hperiod]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hbound : (windowSum w i k : ℤ) * (w.length : ℤ) ≤ (k : ℤ) * w.sum := by
    linarith only [hcenter i k, hend]
  exact_mod_cast hbound

/-- A word whose prefixes are the lower mechanical quotients has no edited letters. -/
private theorem edits_eq_zero_of_prefix (v : List ℕ)
    (hprefix : ∀ k ≤ v.length, (v.take k).sum = k * v.sum / v.length) : edits v = 0 := by
  unfold edits
  rw [Finset.card_filter]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hstep := List.sum_take_succ v j hj'
  rw [hprefix (j + 1) (Nat.succ_le_of_lt hj'), hprefix j hj'.le] at hstep
  apply if_neg
  apply not_not_intro
  rw [List.getD_eq_getElem v 0 hj']
  omega

/-- If every rotation has many mechanical edits, some two equal-length factors differ by at least two. -/
theorem unbalanced_of_edits (w : List ℕ) (hp : 0 < w.length)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 * (edits (w.rotate d)) ^ 2) :
    ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum := by
  by_contra hbalanced
  obtain ⟨i, hi, hlow⟩ := exists_start_le_mean hp
  have hprefix (k : ℕ) (hk : k ≤ w.length) : windowSum w i k = k * w.sum / w.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [windowSum]
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [windowSum_full hp, Nat.mul_div_cancel_left _ hp]
    have hle : windowSum w i k ≤ k * w.sum / w.length :=
      (Nat.le_div_iff_mul_le hp).mpr (hlow k hk)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hall (j : ℕ) (hj : j ∈ Finset.range w.length) : windowSum w j k ≤ k * w.sum / w.length := by
      by_contra! hbig
      have hgap : windowSum w i k + 2 ≤ windowSum w j k := by omega
      rw [windowSum_eq_take hp i hk, windowSum_eq_take hp j hk] at hgap
      exact hbalanced ⟨i, j, k, hi, Finset.mem_range.mp hj, hkpos, hklt, hgap⟩
    have hstrict := Finset.sum_lt_sum hall ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [sum_window_starts hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    change k * w.sum < w.length * (k * w.sum / w.length) at hstrict
    rw [mul_comm w.length] at hstrict
    exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) hstrict
  have hz : edits (w.rotate i) = 0 := by
    apply edits_eq_zero_of_prefix
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, (List.rotate_perm w i).sum_eq, ← windowSum_eq_take hp i hk]
    exact hprefix k hk
  have h := hedits i
  rw [hz] at h
  omega

/-- At a maximum of the centered walk, every prefix of the rotation is below its mean. -/
theorem centered_prefix {w : List ℕ} (hp : 0 < w.length) :
    ∃ a < w.length, ∀ k ≤ w.length,
      w.length * ((w.rotate a).take k).sum ≤ k * w.sum := by
  obtain ⟨a, ha, h⟩ := exists_start_le_mean hp
  refine ⟨a, ha, fun k hk => ?_⟩
  rw [Nat.mul_comm, ← windowSum_eq_take hp a hk]
  exact h k hk

end SyracuseFactors

/-!
# Cyclic differences of words

The number of disagreements and the sum of positive letter differences are
independent of the starting cut and symmetric under reversal of the lag.
The positive differences control the gain of every shifted prefix within a lap.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The letter at a periodically extended index, with default zero for the empty word. -/
def letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- Whether the letters at an index and its translate by the lag differ. -/
def differs (w : List ℕ) (t i : ℕ) : Bool := decide (letter w i ≠ letter w (i+t))

/-- The number of disagreements between the word and its translate by the lag. -/
def distance (w : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => differs w t i)).card

/-- The sum over one lap of the positive differences from shifting by the lag. -/
def mass (w : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, (letter w (i+t) - letter w i)

private theorem letter_period (w : List ℕ) (i : ℕ) :
    letter w (i + w.length) = letter w i := by
  simp only [letter, Nat.add_mod_right]

private theorem sum_period (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The disagreement count over a lap is independent of its starting cut. -/
theorem distance_translate (w : List ℕ) (t a : ℕ) :
    ((Finset.range w.length).filter (fun i => differs w t (a+i))).card = distance w t := by
  unfold distance
  simp only [Finset.card_filter]
  refine sum_period w.length a (fun i => if differs w t i then 1 else 0) ?_
  intro i
  have h : differs w t (i + w.length) = differs w t i := by
    unfold differs
    rw [Nat.add_right_comm i w.length t, letter_period, letter_period]
  exact congrArg (fun b : Bool => if b then 1 else 0) h

/-- The positive difference sum over a lap is independent of its starting cut. -/
theorem mass_translate (w : List ℕ) (t a : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w (a+i+t) - letter w (a+i))) = mass w t := by
  unfold mass
  refine sum_period w.length a (fun i => letter w (i + t) - letter w i) ?_
  intro i
  simp only [Nat.add_right_comm i w.length t, letter_period]

/-- Complementary lags have the same disagreement count. -/
theorem distance_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    distance w (w.length-t) = distance w t := by
  have hdiff (i : ℕ) : differs w (w.length - t) (t + i) = differs w t i := by
    have hend : t + i + (w.length - t) = i + w.length := by omega
    unfold differs
    rw [hend, letter_period, Nat.add_comm t i]
    by_cases h : letter w i = letter w (i + t)
    · rw [h]
    · simp only [decide_eq_true h, decide_eq_true (Ne.symm h)]
  calc
    _ = ((Finset.range w.length).filter (fun i => differs w (w.length - t) (t + i))).card :=
      (distance_translate w (w.length - t) t).symm
    _ = _ := by simp only [hdiff, distance]

private theorem reverse_mass_eq (w : List ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t))) = mass w t := by
  have hsum : (∑ i ∈ Finset.range w.length, letter w (i + t)) =
      ∑ i ∈ Finset.range w.length, letter w i := by
    simpa only [Nat.add_comm t] using sum_period w.length t (letter w) (letter_period w)
  have hbalance : (∑ i ∈ Finset.range w.length,
      (letter w (i + t) + (letter w i - letter w (i + t)))) =
      ∑ i ∈ Finset.range w.length, (letter w i + (letter w (i + t) - letter w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hbalance
  exact Nat.add_left_cancel hbalance

/-- Complementary lags have the same positive difference sum. -/
theorem mass_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    mass w (w.length-t) = mass w t := by
  calc
    _ = ∑ i ∈ Finset.range w.length, (letter w (t + i + (w.length - t)) - letter w (t + i)) :=
      (mass_translate w (w.length - t) t).symm
    _ = ∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hend : t + i + (w.length - t) = i + w.length := by omega
      rw [hend, letter_period, Nat.add_comm t i]
    _ = _ := reverse_mass_eq w t

/-- Every disagreement contributes at least one to the sum of absolute differences. -/
theorem twice_mass (w : List ℕ) (t : ℕ) : distance w t ≤ 2 * mass w t := by
  calc
    distance w t ≤ ∑ i ∈ Finset.range w.length,
        ((letter w (i + t) - letter w i) + (letter w i - letter w (i + t))) := by
      unfold distance
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : letter w i = letter w (i + t)
      · simp [differs, h]
      · simp only [differs, decide_eq_true_eq, if_pos h]
        omega
    _ = 2 * mass w t := by
      rw [Finset.sum_add_distrib, reverse_mass_eq, ← mass, two_mul]

private theorem list_sum_eq_index_sum (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem sum_rotate_take {w : List ℕ} (hp : 0 < w.length) (a : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : ((w.rotate a).take k).sum = ∑ i ∈ Finset.range k, letter w (a + i) := by
  have hlen : ((w.rotate a).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ((w.rotate a).take k).length := by rw [hlen]; exact Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ 0 hi', List.getElem_take]
  simp only [letter, List.getElem_rotate, Nat.add_comm i a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]

/-- Shifting a prefix of length at most one lap increases its sum by at most the positive mass. -/
theorem shifted_prefix (w : List ℕ) (a t k : ℕ) (hk : k ≤ w.length) :
    ((w.rotate (a+t)).take k).sum ≤ ((w.rotate a).take k).sum + mass w t := by
  by_cases hp : 0 < w.length
  · rw [sum_rotate_take hp (a + t) hk, sum_rotate_take hp a hk]
    calc
      _ ≤ ∑ i ∈ Finset.range k,
          (letter w (a + i) + (letter w (a + i + t) - letter w (a + i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.add_right_comm a t i]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← mass_translate w t a]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => Nat.zero_le _)
  · have hk0 : k = 0 := by omega
    subst k
    simp

end SyracuseLag

/-!
# Binary scale at a low cut of the affine word

The scale is logarithmic in the period. At small periods the two sharper
approximations avoid paying the general logarithm bound.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The number of bits charged for the period and the normalized power gap. -/
def origin_bits (p : ℕ) : ℕ :=
  let q := Nat.log 2 p
  if p < 2^23 then q + 25 else if p < 2^39 then q + 43 else 177 + 76*q

/-- A linear function of the binary logarithm stays below the stated fraction of the period. -/
private lemma wide_bits (q : ℕ) (hq : 39 ≤ q) :
    100 * (177 + 76*q) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- The base charge is small as soon as the period reaches the first candidate. -/
theorem origin_small (p : ℕ) (hp : 190537 ≤ p) : 100 * origin_bits p ≤ p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    have hq := Nat.log_lt_of_lt_pow hp0 h
    omega
  · split
    · rename_i h
      have hq := Nat.log_lt_of_lt_pow hp0 h
      omega
    · rename_i h
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt h)
      exact (wide_bits _ hq).trans (Nat.pow_log_le_self _ hp0)

/-- At all scales the base charge alone exceeds two. -/
theorem origin_three (p : ℕ) : 3 ≤ origin_bits p := by
  unfold origin_bits
  dsimp only
  split_ifs <;> omega

/-- The power ratio and the period together fit into the base charge. -/
theorem power_cap (H p : ℕ) (hp : 0 < p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    ∃ T : ℕ, 2 ^ H ≤ T * (2 ^ H - 3 ^ p) ∧ p * T < 2 ^ origin_bits p := by
  obtain ⟨h₁, h₂, h₃⟩ := SyracuseFactors.dyadic_gap H p hp hg hsep
  let q := Nat.log 2 p
  have hq : p < 2 ^ (q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    refine ⟨2^24, h₁ h, ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^24)
    rw [← pow_add] at hh
    exact hh
  · split
    · rename_i h
      refine ⟨2^42, h₂ h, ?_⟩
      have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^42)
      rw [← pow_add] at hh
      exact hh
    · refine ⟨2^101 * p^75, h₃, ?_⟩
      calc
        p * (2^101 * p^75) = 2^101 * p^76 := by
          rw [show (76:ℕ) = 75+1 by rfl, pow_succ p 75]
          rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm p]
        _ < 2^101 * (2^(q+1))^76 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hq (by decide : (76:ℕ) ≠ 0)) (by positivity)
        _ = 2^(177+76*q) := by
          rw [← pow_mul, ← pow_add, show 101+(q+1)*76 = 177+76*q by omega]

end SyracuseLag

/-!
# A common origin for all rotation comparisons

At a maximizing cut for the centered prefix sums the affine constant is
small. Each translated cut pays at most the positive mass of the shift.
The estimate works with the numerator and the reduced denominator added.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (excess)

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma signed_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- Absorb the additive denominator using the strict estimate on the multiplier. -/
private lemma lifted_bound {g K X p H T M E : ℕ} (hg : 0 < g)
    (hD : g * K = 2^H - 3^p) (hX : 3 * (g * X) ≤ p * 2^(H+E))
    (hT : 2^H ≤ T * (2^H - 3^p)) (hM : p * T < 2^M) :
    X + K ≤ 2 ^ (Nat.clog 2 K + M + E) := by
  have h : X ≤ K * (p*T) * 2^E := by
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      g * X ≤ p * 2^(H+E) :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hX
      _ = p * (2^H * 2^E) := by rw [pow_add]
      _ ≤ p * (T * (2^H - 3^p) * 2^E) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hT)
      _ = g * (K * (p*T) * 2^E) := by rw [← hD]; ac_rfl
  have hk : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide : 1 < 2) K
  calc
    X + K ≤ K * (p*T) * 2^E + K * 2^E :=
      Nat.add_le_add h (Nat.le_mul_of_pos_right _ (by positivity))
    _ = K * (p*T+1) * 2^E := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    _ ≤ (2 ^ Nat.clog 2 K * 2^M) * 2^E := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hM)
    _ = 2^(Nat.clog 2 K + M + E) := by rw [pow_add, pow_add]

/-- At one cut all the shifted numerators obey their positive-mass bounds. -/
theorem exists_origin (w : List ℕ) (hp : 0 < w.length) (hg : 3^w.length < 2^w.sum)
    (g K : ℕ) (X : ℕ → ℕ) (hg₀ : 0 < g) (hD : g * K = 2^w.sum - 3^w.length)
    (hX : ∀ i, g * X i = syracuseAffineConstant (w.rotate i)) :
    ∃ a : ℕ, X a + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length) ∧
      ∀ t : ℕ, X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
  obtain ⟨a, _, ha⟩ := SyracuseFactors.centered_prefix hp
  obtain ⟨T, hT, hM⟩ := power_cap w.sum w.length hp hg (signed_separation hp hg)
  have ht (t : ℕ) : X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
    apply lifted_bound hg₀ hD _ hT hM
    rw [hX]
    have hsum := (List.rotate_perm w (a+t)).sum_eq
    have hrot : 3^(w.rotate (a+t)).length < 2^(w.rotate (a+t)).sum := by
      rwa [List.length_rotate, hsum]
    have hcap := SyracuseFactors.affine_cap _ (mass w t) hrot (by
      intro k hk
      rw [List.length_rotate] at hk
      rw [List.length_rotate, hsum]
      have h := Nat.mul_le_mul_left w.length (shifted_prefix w a t k hk.le)
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add_right (ha k hk.le) _))
    rwa [List.length_rotate, hsum] at hcap
  refine ⟨a, ?_, ht⟩
  simpa [mass] using ht 0

end SyracuseLag

/-!
# Growth of a consecutive block of Syracuse runs

The logarithmic height is measured at each run entry. An exit contributes
at least one additional division by two. Keeping this loss gives a bound
on the sum of lengths from any starting entry.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- At each cut, `a` counts odd steps and `b` counts additional divisions by two. -/
def Linked (n a b q : ℕ → ℕ) : Prop :=
  ∀ i, 2310000 ≤ n i ∧ 0 < a i ∧ 0 < b i ∧ 0 < q i ∧
    n i + 1 = 2 ^ a i * q i ∧ 2 ^ b i * n (i+1) + 1 = 3 ^ a i * q i

/-- Logarithmic height with the additive shift from the run equation. -/
noncomputable def height (x : ℕ) : ℝ := Real.log ((x : ℝ) + 1) / Real.log 2

/-- Odd steps covered by a block starting at the specified run index. -/
noncomputable def rows (a : ℕ → ℕ) (i t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, (a (i+j) : ℝ)

/-- Sum of the first `t` powers of the upper approximation 317/200 to log₂ 3. -/
noncomputable def geom : ℕ → ℝ
  | 0 => 0
  | t+1 => 1 + 317/200 * geom t

/-- Concatenation of blocks adds their odd lengths. -/
lemma rows_add (a : ℕ → ℕ) (i s t : ℕ) :
    rows a i (s+t) = rows a i s + rows a (i+s) t := by
  unfold rows
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- Every prefix is bounded by the entire block. -/
lemma rows_mono (a : ℕ → ℕ) (i : ℕ) : Monotone (rows a i) := by
  intro u v huv
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono huv)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- A cyclic sum hypothesis gives the real length of the block at every cut. -/
lemma rows_period {a : ℕ → ℕ} {p h : ℕ}
    (hsum : ∀ i, (∑ j ∈ Finset.range h, a (i+j)) = p) (i : ℕ) :
    rows a i h = p := by
  unfold rows
  exact_mod_cast hsum i

/-- The geometric sum is nonnegative. -/
lemma geom_nonneg (t : ℕ) : 0 ≤ geom t := by
  induction t with
  | zero => rw [geom]
  | succ t ih => rw [geom]; positivity

/-- Increasing the number of runs increases the geometric sum. -/
lemma geom_mono : Monotone geom := by
  apply monotone_nat_of_le_succ
  intro t
  rw [geom]
  linarith only [geom_nonneg t]

/-- Express the geometric bound in terms of a single rational power. -/
lemma geom_formula (h : ℕ) : 117/200 * geom h = (317/200 : ℝ)^h - 1 := by
  induction h with
  | zero => norm_num [geom]
  | succ h ih =>
    rw [geom, pow_succ]
    linarith only [ih]

/-- The log threshold includes equality at a power of two. -/
lemma height_le_iff (x k : ℕ) : height x ≤ k ↔ x+1 ≤ 2^k := by
  unfold height
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)), ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)]
  norm_cast

/-- A run's exponent cannot exceed the shifted logarithmic height at entry. -/
lemma length_le_height {a q x : ℕ} (hq : 0 < q) (h : x+1 = 2^a * q) :
    (a : ℝ) ≤ height x := by
  have hd : (2:ℕ)^a ≤ x+1 := by rw [h]; exact Nat.le_mul_of_pos_right _ hq
  have hreal : (2:ℝ)^a ≤ (x:ℝ)+1 := by exact_mod_cast hd
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hlog

/-- An exit above the baseline loses at least 19/20 of a bit. -/
lemma exit_loss {z b : ℕ} (hz : 2310000 ≤ z) (hb : 0 < b) :
    Real.log ((z:ℝ)+1) + 19/20 * Real.log 2 ≤ Real.log ((2:ℝ)^b * z + 1) := by
  have htwo : (2:ℝ) ≤ 2^b := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ b by omega)
  have hz' : (2310000:ℝ) ≤ z := by exact_mod_cast hz
  have hratio : 2 * ((z:ℝ)+1) / (2^b * z + 1) ≤ 101/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hz', mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg (α := ℝ) z)]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 2 * ((z:ℝ)+1) / (2^b * z + 1) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith only [log_two_bounds.1, hlog, hratio]

/-- Taking logs of the exact run equations bounds the height change in terms of odd steps. -/
lemma height_step {x y a b q : ℕ} (hy : 2310000 ≤ y) (hb : 0 < b) (hq : 0 < q)
    (hx : x+1 = 2^a * q) (he : 2^b * y + 1 = 3^a * q) :
    height y ≤ height x + 117/200 * a - 19/20 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ : (x:ℝ)+1 = 2^a*(q:ℝ) := by exact_mod_cast hx
  have h₂ : (2:ℝ)^b*y+1 = 3^a*(q:ℝ) := by exact_mod_cast he
  have h := exit_loss hy hb
  rw [h₂, Real.log_mul (by positivity) hq'.ne', Real.log_pow] at h
  have hbase : Real.log 3 ≤ 317/200 * Real.log 2 := by
    linarith only [log_two_bounds.1, log_three_bounds.2]
  unfold height
  rw [h₁, Real.log_mul (by positivity) hq'.ne', Real.log_pow]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) a)]

namespace Linked

variable {n a b q : ℕ → ℕ}

/-- Each run is short relative to the bits of its initial entry. -/
lemma length_le (r : Linked n a b q) (i : ℕ) : (a i : ℝ) ≤ height (n i) :=
  length_le_height (r i).2.2.2.1 (r i).2.2.2.2.1

/-- The gain depends on the number of odd steps, with a uniform loss at the exit. -/
lemma step (r : Linked n a b q) (i : ℕ) :
    height (n (i+1)) ≤ height (n i) + 117/200 * a i - 19/20 :=
  height_step (r (i+1)).1 (r i).2.2.1 (r i).2.2.2.1 (r i).2.2.2.2.1 (r i).2.2.2.2.2

/-- Geometric capacity for any consecutive block, including one that wraps around a word. -/
theorem block (r : Linked n a b q) (i t : ℕ) :
    rows a i t ≤ geom t * height (n i) := by
  induction t generalizing i with
  | zero => simp [rows, geom]
  | succ t ih =>
    rw [Nat.add_comm t 1, rows_add, show rows a i 1 = a i by simp [rows],
      Nat.add_comm 1 t, geom]
    have hstep : height (n (i+1)) ≤ 317/200 * height (n i) := by
      linarith only [r.step i, r.length_le i]
    linarith only [r.length_le i, ih (i+1), mul_le_mul_of_nonneg_left hstep (geom_nonneg t)]

end Linked

end SyracuseCapacity

/-!
# Prime valuations of a paired state difference

At every cut the distance between distinct odd states is a positive even
integer. A matched row divides its distance by a power of two and multiplies
it by three, giving exact changes in the two prime valuations.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The dyadic and ternary valuations of the paired distances bound a common
divisor of the distance and follow exact transport when the row offsets agree. -/
theorem valuation_tracks_add (K : ℕ) (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * y (i+1) = 3*y i + K) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) := by
  let z (i : ℕ) := Nat.dist (x i) (y i)
  let u (i : ℕ) := (z i).factorization 2
  let v (i : ℕ) := (z i).factorization 3
  have hz (i : ℕ) : 0 < z i := Nat.dist_pos_of_ne (hneq i)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (Nat.prime_two.dvd_iff_one_le_factorization (hz i).ne').mp
    apply Nat.dvd_of_mod_eq_zero
    change Nat.dist (x i) (y i) % 2 = 0
    obtain ⟨hxo, hyo⟩ := hodd i
    rcases le_total (x i) (y i) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  · intro i
    dsimp only [v, z]
    rw [hx, hy]
  · intro i
    have hc : Nat.Coprime (2 ^ u i) (3 ^ v i) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hd : 2 ^ u i * 3 ^ v i ∣ z i :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (z i) 2) (Nat.ordProj_dvd (z i) 3)
    refine (Nat.le_of_dvd (hz i) hd).trans ?_
    change Nat.dist (x i) (y i) ≤ max (x i) (y i)
    rw [Nat.dist_eq_max_sub_min]
    exact Nat.sub_le _ _
  · intro i hi
    obtain ⟨e, he, hxe, hye⟩ := hrow i hi
    have htransport : 2 ^ e * z (i+1) = 3 * z i := by
      dsimp only [z]
      rw [← Nat.dist_mul_left, hxe, hye, Nat.dist_add_add_right, Nat.dist_mul_left]
    have hfac := congrArg Nat.factorization htransport
    have hpow : (2 : ℕ) ^ e ≠ 0 := by positivity
    rw [Nat.factorization_mul hpow (hz (i+1)).ne',
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (hz i).ne',
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization] at hfac
    have hu : e + u (i+1) = u i := by
      simpa only [u, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    have hv : v (i+1) = 1 + v i := by
      simpa only [v, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    exact ⟨by omega, hv.trans (Nat.add_comm 1 _)⟩

/-- The paired valuation bounds for matched Syracuse rows with unit offset. -/
theorem valuation_tracks (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + 1 ∧ 2^e * y (i+1) = 3*y i + 1) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :=
  valuation_tracks_add 1 p x y bad hx hy hodd hneq hrow

end SyracuseLag

/-!
# Paired height estimates with a common offset

Raising to the 200th power keeps every exponent integral. A second bound
uses the size of the ternary part of the very same nonzero difference.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- Compare exponents by strict monotonicity of the dyadic powers. -/
private lemma compare_exponents {m n : ℕ} (h : 2^m ≤ (2:ℕ)^n) : m ≤ n := by
  by_contra! hmn
  exact (not_lt_of_ge h) (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hmn)

/-- Each row increases the lifted height by at most 117/200 bits. -/
private lemma powered_step (x y : ℕ) (h : 2*y ≤ 3*x) :
    y^200 ≤ x^200 * 2^117 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^200)
  calc
    2^200 * y^200 = (2*y)^200 := (mul_pow _ _ _).symm
    _ ≤ (3*x)^200 := Nat.pow_le_pow_left h _
    _ = 3^200 * x^200 := mul_pow _ _ _
    _ ≤ (2^200 * 2^117) * x^200 := Nat.mul_le_mul_right (x^200)
      (by decide : (3:ℕ)^200 ≤ 2^200 * 2^117)
    _ = 2^200 * (x^200 * 2^117) := by rw [Nat.mul_assoc, Nat.mul_comm (2^117)]

/-- The growth bound can start at any cut with an integral powered intercept. -/
private lemma powered_walk (X : ℕ → ℕ) (K : ℕ)
    (hstep : ∀ i, 2 * (X (i+1) + K) ≤ 3 * (X i + K))
    (a S : ℕ) (ha : (X a + K)^200 ≤ 2^S) (i : ℕ) :
    (X (a+i) + K)^200 ≤ 2^(S + 117*i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [← Nat.add_assoc]
    refine (powered_step _ _ (hstep (a+i))).trans ?_
    rw [Nat.mul_succ, ← Nat.add_assoc S, pow_add _ (S + 117*i)]
    exact Nat.mul_le_mul_right _ ih

/-- Powers of the larger state can be bounded from separate estimates on both states. -/
private lemma maximum_cap {x y K m n L : ℕ}
    (hx : (x+K)^200 ≤ 2^m) (hy : (y+K)^200 ≤ 2^n) (hm : m ≤ L) (hn : n ≤ L) :
    (max x y)^200 ≤ 2^L := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact (Nat.pow_le_pow_left (Nat.le_add_right y K) _).trans
      (hy.trans (Nat.pow_le_pow_right (by decide) hn))
  · rw [max_eq_left h]
    exact (Nat.pow_le_pow_left (Nat.le_add_right x K) _).trans
      (hx.trans (Nat.pow_le_pow_right (by decide) hm))

/-- Bound the sum of the valuations of a single difference. -/
private lemma both_primes {u v z S : ℕ} (h : 2^u * 3^v ≤ z) (hz : z^200 ≤ 2^S) :
    200 * (u+v) ≤ S := by
  have hd : (2:ℕ)^(u+v) ≤ z := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).trans h
  apply compare_exponents
  rw [Nat.mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left hd _).trans hz

/-- The ternary valuation is charged against the actual time on the larger track. -/
private lemma ternary_charge {u v z B j : ℕ} (hB : 3 ≤ B) (hu : 1 ≤ u)
    (h : 2^u * 3^v ≤ z) (hz : z^200 ≤ 2^(200*B+117*j)) :
    100 * (v+1) ≤ 100*B + 37*j := by
  have h₀ : 2 * 3^v ≤ z := by
    have ht : (2:ℕ)^1 ≤ 2^u := Nat.pow_le_pow_right (by decide) hu
    rw [pow_one] at ht
    exact (Nat.mul_le_mul_right _ ht).trans h
  have h₁ : (2:ℕ)^950 ≤ 3^(200*3) := by
    rw [show (950:ℕ) = 19*50 by rfl, show (200:ℕ)*3 = 12*50 by rfl, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h₂ (m n : ℕ) (hh : (2:ℕ)^n ≤ 3^(200*m)) :
      200*m + n*v ≤ (200*B+117*j)*m := by
    apply compare_exponents
    calc
      (2:ℕ)^(200*m + n*v) = 2^(200*m) * (2^n)^v := by rw [pow_add, pow_mul 2 n]
      _ ≤ 2^(200*m) * (3^(200*m))^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh v)
      _ = (2 * 3^v)^(200*m) := by
        rw [← pow_mul, Nat.mul_comm (200*m) v, pow_mul 3 v, mul_pow]
      _ ≤ z^(200*m) := Nat.pow_le_pow_left h₀ _
      _ = (z^200)^m := pow_mul _ _ _
      _ ≤ (2^(200*B+117*j))^m := Nat.pow_le_pow_left hz _
      _ = 2^((200*B+117*j)*m) := (pow_mul _ _ _).symm
  have hh := h₂ 3 950 h₁
  omega

/-- Use the smaller of the lag and mass charges for the sum of valuations.
For the ternary estimate use periodicity to reduce the second time modulo the period. -/
theorem paired_estimates (X u v : ℕ → ℕ) (p t K B E : ℕ)
    (hB : 3 ≤ B) (hper : ∀ i, X (i+p) = X i) (ht : t < p)
    (hstep : ∀ i, 2*(X (i+1) + K) ≤ 3*(X i + K))
    (hx : X 0 + K ≤ 2^B) (hy : X t + K ≤ 2^(B+E))
    (hu : ∀ i, 1 ≤ u i) (hd : ∀ i, 2^(u i) * 3^(v i) ≤ max (X i) (X (i+t))) :
    (∀ i, 200 * (u i + v i) ≤ 200*B + min (117*t) (200*E) + 117*i) ∧
    (∀ i, i < p → 100 * (v i+1) ≤ 100*B + 37*max i ((i+t)%p)) := by
  have h₀ : (X 0 + K)^200 ≤ 2^(200*B) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hx _
  have hbase (i : ℕ) : (X i + K)^200 ≤ 2^(200*B+117*i) := by
    simpa only [Nat.zero_add] using powered_walk X K hstep 0 _ h₀ i
  constructor
  · have hshift : (X t + K)^200 ≤ 2^(200*B + min (117*t) (200*E)) := by
      rcases le_total (117*t) (200*E) with h | h
      · rw [min_eq_left h]
        exact hbase t
      · rw [min_eq_right h, ← Nat.mul_add, Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hy _
    intro i
    have hs := powered_walk X K hstep t _ hshift i
    rw [Nat.add_comm t i] at hs
    exact both_primes (hd i) (maximum_cap (hbase i) hs (by omega) le_rfl)
  · intro i hi
    have hwrap : X (i+t) = X ((i+t)%p) := by
      by_cases h : i+t < p
      · rw [Nat.mod_eq_of_lt h]
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+t), Nat.mod_eq_of_lt (by omega : i+t-p < p)]
      exact (congrArg X (Nat.sub_add_cancel (by omega : p ≤ i+t)).symm).trans (hper _)
    have hy' := hbase ((i+t)%p)
    rw [← hwrap] at hy'
    exact ternary_charge hB (hu i) (hd i) (maximum_cap (hbase i) hy' (by omega) (by omega))

end SyracuseLag

/-!
# Two valuations across a circular comparison

The initial power of three measures a contribution from matches before
the chosen starting cut. Including it in both estimates lets periodicity
remove the contribution exactly on completing the lap.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (geom)

/-- A charge for a prefix and a charge just before its last disagreement. -/
private theorem prefix_bounds (S : ℕ) (bad : ℕ → Bool) (u v : ℕ → ℕ)
    (hu : ∀ i, 1 ≤ u i)
    (hcap : ∀ i, 200 * (u i + v i) ≤ S + 117 * i)
    (hstep : ∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1)
    (i : ℕ) :
    let r := ((Finset.range i).filter (fun j => bad j)).card
    200 * ((i : ℝ) + u i + v 0) ≤ S * geom (r+1) ∧
    200 * ((i : ℝ) + v 0) ≤ S * geom r + 200 * (v i : ℝ) := by
  dsimp only
  induction i with
  | zero =>
    have h : 200 * ((u 0 : ℝ) + v 0) ≤ S := by
      exact_mod_cast (by simpa using hcap 0 : 200 * (u 0 + v 0) ≤ S)
    simpa [geom] using h
  | succ i ih =>
    let r := ((Finset.range i).filter (fun j => bad j)).card
    change 200 * ((i : ℝ) + u i + v 0) ≤ S * geom (r+1) ∧
      200 * ((i : ℝ) + v 0) ≤ S * geom r + 200 * (v i : ℝ) at ih
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hb : bad i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_succ]
      obtain ⟨he, hv⟩ := hstep i hb
      have he' : (u (i+1) : ℝ) + 1 ≤ u i := by exact_mod_cast he
      have hv' : (v (i+1) : ℝ) = v i + (1:ℝ) := by exact_mod_cast hv
      change 200 * ((i : ℝ) + 1 + u (i+1) + v 0) ≤ S * geom (r+1) ∧
        200 * ((i : ℝ) + 1 + v 0) ≤ S * geom r + 200 * (v (i+1) : ℝ)
      constructor
      · linarith only [ih.1, he']
      · linarith only [ih.2, hv']
    | true =>
      have hi : i ∉ (Finset.range i).filter (fun j => bad j) := by simp
      rw [if_pos rfl, Finset.card_insert_of_notMem hi, Nat.cast_succ]
      have hu' : (1:ℝ) ≤ u i := by exact_mod_cast hu i
      have h : 200 * (u (i+1) : ℝ) ≤ S + 117 * ((i:ℝ)+1) := by
        have h' : 200 * u (i+1) ≤ S + 117 * (i+1) :=
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (hcap _)
        exact_mod_cast h'
      have hv : (0:ℝ) ≤ v 0 := by positivity
      have hv' : (0:ℝ) ≤ v (i+1) := by positivity
      change 200 * ((i : ℝ) + 1 + u (i+1) + v 0) ≤ S * geom (r+1+1) ∧
        200 * ((i : ℝ) + 1 + v 0) ≤ S * geom (r+1) + 200 * (v (i+1) : ℝ)
      constructor
      · rw [geom]
        linarith only [ih.1, hu', h, hv]
      · linarith only [ih.1, hu', hv']

/-- The number of mismatches bounds the length of an entire lap, including its seam. -/
theorem cyclic_bound (p S : ℕ) (bad : ℕ → Bool) (u v : ℕ → ℕ)
    (hu : ∀ i, 1 ≤ u i) (hv : v p = v 0)
    (hcap : ∀ i, 200 * (u i + v i) ≤ S + 117 * i)
    (hstep : ∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :
    200 * (p : ℝ) ≤ S * geom ((Finset.range p).filter (fun j => bad j)).card := by
  have h := (prefix_bounds S bad u v hu hcap hstep p).2
  rw [hv] at h
  linarith only [h]

/-- The prefix bound keeps the unit contribution of the dyadic valuation at the endpoint. -/
theorem window_bound (N S d : ℕ) (bad : ℕ → Bool) (u v : ℕ → ℕ)
    (hu : ∀ i, 1 ≤ u i)
    (hcap : ∀ i, 200 * (u i + v i) ≤ S + 117 * i)
    (hstep : ∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1)
    (hd : ((Finset.range N).filter (fun j => bad j)).card ≤ d) :
    200 * ((N+1 : ℕ) : ℝ) ≤ S * geom (d+1) := by
  have h := (prefix_bounds S bad u v hu hcap hstep N).1
  have hv : (0:ℝ) ≤ v 0 := by positivity
  have hu' : (1:ℝ) ≤ u N := by exact_mod_cast hu N
  have hg := SyracuseCapacity.geom_mono (Nat.add_le_add_right hd 1)
  have hmul := mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ S)
  rw [Nat.cast_succ]
  linarith only [h, hmul, hu', hv]

end SyracuseLag

/-!
# Three-gap obstruction for periodic valuation tracks

Three marks suffice to partition a lap whenever there are at most three
disagreements. Two consecutive marks then give a joint bound on their gaps.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- Extend a support of size at most three to an increasing triple in the lap. -/
private lemma three_marks (p : ℕ) (bad : ℕ → Bool) (hp : 3 ≤ p)
    (hcard : ((Finset.range p).filter (fun i => bad i)).card ≤ 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < p ∧
      ∀ i < p, bad i = true → i = a ∨ i = b ∨ i = c := by
  obtain ⟨s, hcover, hs, hthree⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset _ _) hcard (by simpa only [Finset.card_range] using hp)
  let e := s.orderEmbOfFin hthree
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_, ?_⟩
  · exact Finset.mem_range.mp (hs (s.orderEmbOfFin_mem hthree 2))
  · intro i hi hbad
    have his : i ∈ s := hcover (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hbad⟩)
    have hir : i ∈ Set.range e := by
      change i ∈ Set.range (s.orderEmbOfFin hthree)
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hir
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Each matched row in an interval increases the terminal valuation by one. -/
private lemma valuation_on_matches (bad : ℕ → Bool) (v : ℕ → ℕ)
    (hstep : ∀ i, bad i = false → v (i+1) = v i + 1)
    (i n : ℕ) (hmatch : ∀ k < n, bad (i+k) = false) :
    v (i+n) = v i + n := by
  induction n with
  | zero => simp only [Nat.add_zero]
  | succ n ih =>
    have hprev := ih (fun k hk => hmatch k (Nat.lt_succ_of_lt hk))
    have hlast := hstep (i+n) (hmatch n (Nat.lt_succ_self n))
    calc
      v (i+(n+1)) = v (i+n) + 1 := by simpa only [Nat.add_assoc] using hlast
      _ = v i + (n+1) := by rw [hprev, Nat.add_assoc]

/-- The open interval between marks bounds their distance by the terminal valuation. -/
private lemma gap_le_valuation (bad : ℕ → Bool) (v : ℕ → ℕ)
    (hstep : ∀ i, bad i = false → v (i+1) = v i + 1)
    {i j : ℕ} (hij : i < j) (hmatch : ∀ k, i < k → k < j → bad k = false) :
    j-i ≤ v j + 1 := by
  have h := valuation_on_matches bad v hstep (i+1) (j-(i+1))
    (fun k hk => hmatch (i+1+k) (by omega) (by omega))
  rw [show i+1+(j-(i+1)) = j by omega] at h
  omega

/-- The coupled bound on two consecutive gaps makes three gaps too short for a lap. -/
private lemma three_gaps_impossible {p B x y z : ℕ} (hp : 0 < p)
    (hB : B ≤ 38*p) (hsum : x+y+z = p) (hxy : 100*x+37*y ≤ B)
    (hy : 100*y ≤ B) (hz : 100*z ≤ B) : False := by
  have hpair : 10000*(x+y) ≤ 163*B := by omega
  have hlap : 10000*p ≤ 263*B := by omega
  omega

/-- Periodic valuation growth and the paired time bound force four disagreements. -/
theorem four_disagreements (p t M : ℕ) (bad : ℕ → Bool) (v : ℕ → ℕ)
    (hp : 3 ≤ p) (ht : t < p) (hM : 100*M ≤ p)
    (hb : ∀ i, bad (i+p) = bad i) (hv : ∀ i, v (i+p) = v i)
    (hstep : ∀ i, bad i = false → v (i+1) = v i + 1)
    (hcap : ∀ i, i < p → 100 * (v i + 1) ≤ 100*M + 37*max i ((i+t)%p)) :
    4 ≤ ((Finset.range p).filter (fun i => bad i)).card := by
  by_contra hcard
  obtain ⟨a, b, c, hab, hbc, hcp, hmarks⟩ := three_marks p bad hp (by omega)
  have hp0 : 0 < p := by omega
  have hap : a < p := by omega
  have hbp : b < p := by omega
  have hmatch (i : ℕ) (hi : i < p) (ha : i ≠ a) (hb' : i ≠ b) (hc : i ≠ c) :
      bad i = false := by
    cases hbad : bad i with
    | false => rfl
    | true => exact ((hmarks i hi hbad).elim ha (fun h => h.elim hb' hc)).elim
  let aGap := a+p-c
  let bGap := b-a
  let cGap := c-b
  have haGap : aGap ≤ v a + 1 := by
    have hwrap := gap_le_valuation bad v hstep (i := c) (j := a+p) (by omega) (by
      intro i hci hia
      by_cases hi : i < p
      · exact hmatch i hi (by omega) (by omega) (by omega)
      · have hperiod := hb (i-p)
        rw [show i-p+p = i by omega] at hperiod
        rw [hperiod]
        exact hmatch (i-p) (by omega) (by omega) (by omega) (by omega))
    rwa [hv] at hwrap
  have hbGap : bGap ≤ v b + 1 := gap_le_valuation bad v hstep hab (by
    intro i hai hib
    exact hmatch i (by omega) (by omega) (by omega) (by omega))
  have hcGap : cGap ≤ v c + 1 := gap_le_valuation bad v hstep hbc (by
    intro i hbi hic
    exact hmatch i (by omega) (by omega) (by omega) (by omega))
  have hsum : aGap+bGap+cGap = p := by
    dsimp [aGap, bGap, cGap]
    omega
  let B := 100*M+37*p
  have hB : B ≤ 38*p := by
    dsimp [B]
    omega
  have htop (i : ℕ) (hi : i < p) : 100 * (v i + 1) ≤ B := by
    have hr : max i ((i+t)%p) ≤ p := max_le hi.le (Nat.mod_lt _ hp0).le
    exact (hcap i hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 37 hr) _)
  have hres (i : ℕ) (hi : i < p) :
      max i ((i+t)%p) = if i+t < p then i+t else i := by
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h, max_eq_right (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+t),
          Nat.mod_eq_of_lt (by omega : i+t-p < p), max_eq_left (by omega)]
  have haTop : 100*aGap ≤ B := (Nat.mul_le_mul_left 100 haGap).trans (htop a hap)
  have hbTop : 100*bGap ≤ B := (Nat.mul_le_mul_left 100 hbGap).trans (htop b hbp)
  have hcTop : 100*cGap ≤ B := (Nat.mul_le_mul_left 100 hcGap).trans (htop c hcp)
  by_cases hbt : b+t < p
  · have hat : a+t < p := by omega
    have haCap := (Nat.mul_le_mul_left 100 haGap).trans (hcap a hap)
    rw [hres a hap, if_pos hat] at haCap
    have habCap : 100*aGap+37*bGap ≤ B := by
      dsimp [B, bGap]
      omega
    exact three_gaps_impossible hp0 hB hsum habCap hbTop hcTop
  · have hbCap := (Nat.mul_le_mul_left 100 hbGap).trans (hcap b hbp)
    rw [hres b hbp, if_neg hbt] at hbCap
    have hbcCap : 100*bGap+37*cGap ≤ B := by
      dsimp [B, cGap]
      omega
    exact three_gaps_impossible hp0 hB (by omega) hbcCap hcTop haTop

end SyracuseLag

/-!
# Comparing a periodic orbit with a translate of itself

The same two prime valuations give the full-lap inequality and the
lower bound of four disagreements. The origin need not be the first
letter. The output counts are translated back to the given word.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (geom)

/-- Every periodically indexed letter of a positive nonempty word is positive. -/
private lemma positive_letter (w : List ℕ) (hp : 0 < w.length)
    (hpos : ∀ a ∈ w, 0 < a) (i : ℕ) : 0 < letter w i := by
  rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
  exact hpos _ (List.getElem_mem _)

/-- Track both valuations forward from a chosen cut at a given lag. -/
theorem compare_lag (w : List ℕ) (hpos : ∀ z ∈ w, 0 < z)
    (a t K B : ℕ) (X : ℕ → ℕ) (ht₀ : 0 < t) (ht : t < w.length) (hB : 3 ≤ B)
    (hper : ∀ i, X (i+w.length) = X i)
    (hodd : ∀ i, X i % 2 ≠ 0)
    (hrow : ∀ i, 2^(letter w i)*X (i+1) = 3*X i + K)
    (hdist : ∀ i, X i ≠ X (i+t))
    (hx : X a + K ≤ 2^B) (hy : X (a+t) + K ≤ 2^(B+mass w t)) :
    200 * (w.length : ℝ) ≤
      ((200*B + min (117*t) (200*mass w t) : ℕ) : ℝ) * geom (distance w t) ∧
    (100*B ≤ w.length → 4 ≤ distance w t) ∧
    (∀ N d : ℕ,
      ((Finset.range N).filter (fun i => differs w t (a+i))).card ≤ d →
      200 * ((N+1 : ℕ) : ℝ) ≤
        ((200*B + min (117*t) (200*mass w t) : ℕ) : ℝ) * geom (d+1)) := by
  let x := fun i => X (a+i)
  let bad := fun i => differs w t (a+i)
  have hp := ht₀.trans ht
  have he (i : ℕ) : 0 < letter w (a+i) := positive_letter w hp hpos _
  have hxper (i : ℕ) : x (i+w.length) = x i := by
    unfold x
    rw [← Nat.add_assoc, hper]
  have hxd (i : ℕ) : x i ≠ x (i+t) := by
    unfold x
    rw [← Nat.add_assoc]
    exact hdist _
  have hxrow (i : ℕ) : 2 ^ letter w (a+i) * x (i+1) = 3*x i + K := by
    unfold x
    rw [← Nat.add_assoc, hrow]
  have hpair (i : ℕ) (h : bad i = false) : ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * x (i+1+t) = 3*x (i+t) + K := by
    have heq : letter w (a+i) = letter w (a+i+t) := by
      simpa only [bad, differs, decide_eq_false_iff_not, not_not] using h
    refine ⟨_, he i, hxrow i, ?_⟩
    rw [heq, Nat.add_assoc a, show i+1+t = i+t+1 by omega, hxrow]
  have hyper (i : ℕ) : x (i+w.length+t) = x (i+t) := by
    rw [show i+w.length+t = i+t+w.length by omega, hxper]
  obtain ⟨u, v, hu, hv, hprod, hstep⟩ :=
    valuation_tracks_add K w.length x (fun i => x (i+t)) bad hxper hyper
      (fun i => ⟨hodd _, hodd _⟩) hxd hpair
  have hrise (i : ℕ) : 2 * (x (i+1) + K) ≤ 3 * (x i + K) := by
    have hh : (2:ℕ)^1 ≤ 2^letter w (a+i) := Nat.pow_le_pow_right (by decide) (he i)
    rw [pow_one] at hh
    have h := Nat.mul_le_mul_right (x (i+1)) hh
    rw [hxrow] at h
    omega
  obtain ⟨hjoint, hval⟩ := paired_estimates x u v w.length t K B (mass w t)
    hB hxper ht hrise (by simpa only [x, Nat.add_zero] using hx) hy hu hprod
  rw [← distance_translate w t a]
  refine ⟨?_, ?_, ?_⟩
  · exact cyclic_bound _ _ bad u v hu (by simpa only [Nat.zero_add] using hv 0) hjoint hstep
  · intro hb
    have hbper (i : ℕ) : bad (i+w.length) = bad i := by
      unfold bad differs letter
      rw [← Nat.add_assoc a i w.length, show a+i+w.length+t = a+i+t+w.length by omega,
        Nat.add_mod_right, Nat.add_mod_right]
    exact four_disagreements _ _ _ bad v (by omega) ht hb hbper hv
      (fun i h => (hstep i h).2) hval
  · intro N d hd
    exact window_bound N _ d bad u v hu hjoint hstep hd

end SyracuseLag

/-!
# Integer numerators for an affine orbit

The gcd of the initial affine constant and the power gap divides every
rotated constant. Dividing by that gcd gives odd integer states with a
common additive term equal to the reduced denominator.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The affine constant of two successive words is obtained by composing their rows. -/
private theorem append_affine_constant (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

/-- Moving the first letter to the end gives the exact row for the affine constants. -/
private theorem rotate_one_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hg : 3 ^ u.length < 2 ^ u.sum) :
    2 ^ u.head! * syracuseAffineConstant (u.rotate 1) =
      3 * syracuseAffineConstant u + (2 ^ u.sum - 3 ^ u.length) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hbalance :
        2 ^ a * syracuseAffineConstant ((a :: v).rotate 1) + 3 ^ (a :: v).length =
          3 * syracuseAffineConstant (a :: v) + 2 ^ (a :: v).sum := by
      simp only [List.rotate_cons_succ, List.rotate_zero, append_affine_constant,
        List.sum_cons, List.length_cons, syracuseAffineConstant,
        List.length_nil, pow_zero, mul_zero, add_zero]
      rw [pow_add, pow_succ]
      ring
    simp only [List.head!_cons]
    omega

/-- The letter at any cyclic cut is the head of its rotation. -/
private theorem head_cyclic_letter (w : List ℕ) (hp : 0 < w.length) (i : ℕ) :
    (w.rotate i).head! = letter w i := by
  have hi := Nat.mod_lt i hp
  rw [← List.rotate_mod w i, List.head!_eq_head?_getD, List.head?_rotate hi,
    List.getElem?_eq_getElem hi, letter, List.getD_eq_getElem w 0 hi]
  rfl

/-- The first affine term is odd and the later terms are even. -/
private theorem odd_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hpos : ∀ a ∈ u, 0 < a) : Odd (syracuseAffineConstant u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have ha := hpos a List.mem_cons_self
    change Odd (3 ^ v.length + 2 ^ a * syracuseAffineConstant v)
    exact ((by decide : Odd (3 : ℕ)).pow).add_even
      ((even_two.pow_of_ne_zero ha.ne').mul_right _)

/-- The positive power gap is odd. -/
private theorem odd_affine_gap (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : w.sum ≠ 0 := by
    intro h
    rw [h, pow_zero] at hg
    have hthree : 0 < (3 : ℕ) ^ w.length := by positivity
    omega
  rw [Nat.odd_sub' hg.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero hsum)

/-- An odd cofactor uniquely determines the exponent in a power-of-two factorization. -/
private theorem odd_cofactor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- The reduced numerators of a primitive affine word are distinct odd periodic
states with a common additive term in the exact rows. -/
theorem scaled_orbit (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let g := Nat.gcd D (syracuseAffineConstant w)
    let K := D / g
    ∃ X : ℕ → ℕ, 0 < g ∧ 0 < K ∧ g * K = D ∧
      (∀ i, g * X i = syracuseAffineConstant (w.rotate i)) ∧
      (∀ i, X (i+w.length) = X i) ∧
      (∀ i, X i % 2 ≠ 0) ∧
      (∀ i, 2 ^ (letter w i) * X (i+1) = 3 * X i + K) ∧
      (∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) := by
  intro D g K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hg
  have hp := List.length_pos_iff.mpr hw
  have hD : 0 < D := Nat.sub_pos_of_lt hg
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hfactorD : g * K = D := Nat.mul_div_cancel' hgd
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hfactorD
    omega
  have hgodd : Odd g :=
    (Nat.odd_mul.mp (show Odd (g * K) by rw [hfactorD]; exact odd_affine_gap w hg)).1
  have hconst (i : ℕ) :
      2 ^ letter w i * syracuseAffineConstant (w.rotate (i+1)) =
        3 * syracuseAffineConstant (w.rotate i) + D := by
    have hsum := (List.rotate_perm w i).sum_eq
    have hr := rotate_one_affine_constant (w.rotate i) (by simpa using hw)
      (by simpa only [List.length_rotate, hsum] using hg)
    simpa only [head_cyclic_letter w hp i, List.rotate_rotate, List.length_rotate, hsum] using hr
  have hdvd (i : ℕ) : g ∣ syracuseAffineConstant (w.rotate i) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using Nat.gcd_dvd_right D (syracuseAffineConstant w)
    | succ i ih =>
      have h := dvd_add (dvd_mul_of_dvd_right ih 3) hgd
      rw [← hconst i] at h
      exact (hgodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left h
  let X (i : ℕ) := syracuseAffineConstant (w.rotate i) / g
  have hfactor (i : ℕ) : g * X i = syracuseAffineConstant (w.rotate i) :=
    Nat.mul_div_cancel' (hdvd i)
  have hperiod (i : ℕ) : X (i+w.length) = X i := by
    unfold X
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  have hodd (i : ℕ) : X i % 2 ≠ 0 := by
    have h := odd_affine_constant (w.rotate i) (by simpa using hw)
      (fun a ha => hpos a (List.mem_rotate.mp ha))
    rw [← hfactor i] at h
    rw [Nat.odd_iff.mp (Nat.odd_mul.mp h).2]
    decide
  have hstep (i : ℕ) : 2 ^ letter w i * X (i+1) = 3 * X i + K := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = 2 ^ letter w i * (g * X (i+1)) := by ring
      _ = 3 * (g * X i) + g * K := by rw [hfactor, hfactor, hfactorD]; exact hconst i
      _ = _ := by ring
  have hnext {i j : ℕ} (he : X i = X j) :
      letter w i = letter w j ∧ X (i+1) = X (j+1) := by
    apply odd_cofactor_unique
      (fun h => hodd (i+1) (Nat.mod_eq_zero_of_dvd h))
      (fun h => hodd (j+1) (Nat.mod_eq_zero_of_dvd h))
    rw [hstep i, hstep j, he]
  refine ⟨X, hgpos, hKpos, hfactorD, hfactor, hperiod, hodd, hstep, ?_⟩
  intro i t ht hlt he
  have hstates (k : ℕ) : X (i+k) = X (i+t+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => simpa only [Nat.add_assoc] using (hnext ih).2
  have hrot : w.rotate i = w.rotate (i+t) := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro k _ _
    have h := (hnext (hstates k)).1
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k (i+t)] using h
  apply hprim t ht hlt
  apply List.rotate_injective i
  change (w.rotate t).rotate i = w.rotate i
  rw [List.rotate_rotate, Nat.add_comm t i]
  exact hrot.symm

end SyracuseLag

/-!
# An integer form of the growth bound

Multiplication by a common dyadic and decimal scale eliminates the
geometric sum from the exported inequality.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- Clear all denominators in the bound on the period. -/
theorem integer_form (p d S : ℕ) (h : 200 * (p : ℝ) ≤ (S : ℝ) * SyracuseCapacity.geom d) :
    117*p*200^d ≤ (317^d-200^d)*S := by
  have hgeom : 117 * SyracuseCapacity.geom d * (200:ℝ)^d =
      200 * ((317:ℝ)^d - (200:ℝ)^d) := by
    have hg := SyracuseCapacity.geom_formula d
    rw [div_pow] at hg
    have hm : (117/200 * SyracuseCapacity.geom d) * (200:ℝ)^d =
        ((317:ℝ)^d / 200^d - 1) * 200^d := congrArg (fun z : ℝ => z * 200^d) hg
    rw [sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hm
    linarith only [hm]
  have hd : (200:ℕ)^d ≤ 317^d := Nat.pow_le_pow_left (by decide) _
  have hfinal : 117 * (p : ℝ) * (200:ℝ)^d ≤ ((317:ℝ)^d - (200:ℝ)^d) * S := by
    have h₁ := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 117 * (200:ℝ)^d)
    have h₂ : 117 * SyracuseCapacity.geom d * (200:ℝ)^d * S =
        200 * ((317:ℝ)^d - 200^d) * S := congrArg (fun z : ℝ => z * S) hgeom
    linarith only [h₁, h₂]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
  exact_mod_cast hfinal

end SyracuseLag

/-!
# Numerical thresholds for integral words

At every candidate period the geometric estimate forces a positive difference
sum of at least nine, and a lag of at most 48 forces at least 17 disagreements.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The linear charge for large binary logarithms stays below the scaled period. -/
private theorem wide_threshold_charge (q : ℕ) (hq : 39 ≤ q) :
    2711 * (200 * (177 + 76 * q) + 5616) < 200 * 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    calc
      _ ≤ 2711 * ((200 * (177 + 76 * q) + 5616) * 2) :=
        Nat.mul_le_mul_left 2711 (by omega)
      _ = (2711 * (200 * (177 + 76 * q) + 5616)) * 2 := by rw [Nat.mul_assoc]
      _ < (200 * 2 ^ q) * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- The charge for 16 disagreements and a lag of 48 stays below every candidate period. -/
private theorem threshold_charge_lt_period (p : ℕ) (hp : 190537 ≤ p) :
    2711 * (200 * origin_bits p + 5616) < 200 * p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i hp23
    by_cases hp18 : p < 2 ^ 18
    · have hq := Nat.log_lt_of_lt_pow hp0 hp18
      omega
    · have hq := Nat.log_lt_of_lt_pow hp0 hp23
      omega
  · rename_i hp23
    split
    · rename_i hp39
      have hq := Nat.log_lt_of_lt_pow hp0 hp39
      omega
    · rename_i hp39
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt hp39)
      exact (wide_threshold_charge _ hq).trans_le
        (Nat.mul_le_mul_left 200 (Nat.pow_log_le_self _ hp0))

/-- The cyclic estimate forces at least nine units of positive difference, and at least
17 disagreements for lags of at most 48. -/
theorem integral_thresholds (p d E t : ℕ) (hp : 190537 ≤ p)
    (hm : d ≤ 2*E)
    (h : 200 * (p : ℝ) ≤
      ((200*origin_bits p + min (117*t) (200*E) : ℕ) : ℝ) * SyracuseCapacity.geom d) :
    9 ≤ E ∧ (t ≤ 48 → 17 ≤ d) := by
  have hgeom16 : SyracuseCapacity.geom 16 < 2711 := by
    have hformula := SyracuseCapacity.geom_formula 16
    norm_num at hformula
    linarith only [hformula]
  have hthreshold : (2711 : ℝ) * ((200 * origin_bits p + 5616 : ℕ) : ℝ) < 200 * (p : ℝ) := by
    exact_mod_cast threshold_charge_lt_period p hp
  have hexclude (hd : d ≤ 16) (hmin : min (117 * t) (200 * E) ≤ 5616) : False := by
    have hgeom := (SyracuseCapacity.geom_mono hd).trans hgeom16.le
    have hcoefficient : ((200 * origin_bits p + min (117 * t) (200 * E) : ℕ) : ℝ) ≤
        ((200 * origin_bits p + 5616 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hmin (200 * origin_bits p)
    have hupper : ((200 * origin_bits p + min (117 * t) (200 * E) : ℕ) : ℝ) *
        SyracuseCapacity.geom d ≤ ((200 * origin_bits p + 5616 : ℕ) : ℝ) * 2711 :=
      mul_le_mul hcoefficient hgeom (SyracuseCapacity.geom_nonneg d) (by positivity)
    rw [mul_comm _ (2711 : ℝ)] at hupper
    exact (not_lt_of_ge h) (hupper.trans_lt hthreshold)
  constructor
  · by_contra! he
    exact hexclude (by omega) ((min_le_right _ _).trans (by omega))
  · intro ht
    by_contra! hd
    exact hexclude (by omega) ((min_le_left _ _).trans (by omega))

end SyracuseLag

/-!
# The reduced denominator and cyclic self-comparisons

Compare at the shorter of a lag and its complement. Both distances and
positive masses agree for these two lags. The normalized numerator orbit
supplies all assumptions needed by the two valuation arguments.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (geom)

/-- The denominator charge vanishes in the integral case. -/
lemma denominator_one (D C : ℕ) (hD : 0 < D) (hd : D ∣ C) :
    Nat.clog 2 (D / Nat.gcd D C) = 0 := by
  have hg : Nat.gcd D C = D := Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
    (Nat.dvd_gcd (dvd_refl _) hd)
  rw [hg, Nat.div_self hD]
  decide

/-- Compare at the shorter lag using one common cut and the minimum of two height bounds. -/
theorem rotation_estimates (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) (t : ℕ) (ht₀ : 0 < t) (ht : t < w.length) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let B := Nat.clog 2 K + origin_bits w.length
    200 * (w.length : ℝ) ≤
      ((200*B + min (117*min t (w.length-t)) (200*mass w t) : ℕ) : ℝ) * geom (distance w t) ∧
    (100*B ≤ w.length → 4 ≤ distance w t) := by
  intro D K B
  let g := Nat.gcd D (syracuseAffineConstant w)
  obtain ⟨X, hg, _, hD, hX, hper, hodd, hrow, hdist⟩ :=
    scaled_orbit w hpositive hprimitive hgap
  obtain ⟨a, hx, hy⟩ := exists_origin w (ht₀.trans ht) hgap g K X hg hD hX
  have hb : 3 ≤ B := (origin_three _).trans (Nat.le_add_left _ _)
  let r := min t (w.length-t)
  have hr₀ : 0 < r := lt_min ht₀ (Nat.sub_pos_of_lt ht)
  have hr : r < w.length := lt_of_le_of_lt (min_le_left _ _) ht
  have hd : distance w r = distance w t := by
    rcases min_choice t (w.length-t) with h | h
    · rw [show r = t from h]
    · rw [show r = w.length-t from h, distance_complement _ _ ht.le]
  have hm : mass w r = mass w t := by
    rcases min_choice t (w.length-t) with h | h
    · rw [show r = t from h]
    · rw [show r = w.length-t from h, mass_complement _ _ ht.le]
  have result := compare_lag w hpositive a r K B X hr₀ hr hb hper hodd hrow
    (fun i => hdist i r hr₀ hr) hx (hy r)
  rw [hd, hm] at result
  exact ⟨result.1, result.2.1⟩

/-- Return a natural inequality, the absolute threshold and its integral specialization. -/
theorem denominator_estimates (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) (t : ℕ) (ht₀ : 0 < t) (ht : t < w.length) :
    let p := w.length
    let D := 2 ^ w.sum - 3 ^ p
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let B := Nat.clog 2 K + origin_bits p
    let d := distance w t
    let E := mass w t
    let r := min t (p-t)
    117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
    (100*B ≤ p → 4 ≤ d) ∧
    (D ∣ syracuseAffineConstant w → 190537 ≤ p →
      4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) := by
  intro p D K B d E r
  obtain ⟨h, hf⟩ := rotation_estimates w hpositive hprimitive hgap t ht₀ ht
  refine ⟨integer_form _ _ _ h, hf, ?_⟩
  intro hdiv hp
  have hz := denominator_one _ _ (Nat.sub_pos_of_lt hgap) hdiv
  rw [hz, Nat.zero_add] at h hf
  exact ⟨hf (origin_small _ hp), integral_thresholds p d E r hp (twice_mass w t) h⟩

/-- The Boolean counter counts exactly the unequal periodically indexed letters. -/
theorem distance_letters (w : List ℕ) (t : ℕ) : distance w t =
    ((Finset.range w.length).filter (fun i =>
      w.getD (i % w.length) 0 ≠ w.getD ((i+t) % w.length) 0)).card := by
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold differs letter
  apply and_congr_right
  intro _
  simp

end SyracuseLag

/-- Every primitive positive word with positive power gap obeys a simultaneous
lower bound on its reduced denominator, lag distances and positive shift masses. -/
theorem SyracuseLag.cyclic_denominator (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) :
    ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let D := 2 ^ w.sum - 3 ^ p
      let K := D / Nat.gcd D (syracuseAffineConstant w)
      let q := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (100*B ≤ p → 4 ≤ d) ∧
      (D ∣ syracuseAffineConstant w → 190537 ≤ p →
        4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) := by
  intro t ht₀ ht
  have h := SyracuseLag.denominator_estimates w hpositive hprimitive hgap t ht₀ ht
  dsimp only at h
  rw [SyracuseLag.distance_letters] at h
  exact h

/-!
# A lap of the reduced numerator orbit

The reference cut is any cut with the common small height bound.
Only periodically indexed positive exponents and integer rows enter
the finite estimates.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Exact positive rows over a single lap, extended periodically. -/
structure Cycle where
  /-- The period of the word. -/
  p : ℕ
  /-- Positive additive term in the rows. -/
  K : ℕ
  /-- A height bound in bits for the reference cut. -/
  B : ℕ
  /-- Periodic letters. -/
  e : ℕ → ℕ
  /-- Periodic numerators. -/
  X : ℕ → ℕ
  /-- Nonempty lap. -/
  hp : 0 < p
  /-- Positive denominator. -/
  hK : 0 < K
  /-- All exponents are positive. -/
  he : ∀ i, 0 < e i
  /-- Positive numerators. -/
  hx : ∀ i, 0 < X i
  /-- All numerators have the same odd parity. -/
  hodd : ∀ i, X i % 2 ≠ 0
  /-- Periodicity of the exponents. -/
  ep : ∀ i, e (i+p) = e i
  /-- Periodicity of the numerators. -/
  xp : ∀ i, X (i+p) = X i
  /-- Low reference cut. -/
  hlow : X 0 + K ≤ 2^B
  /-- Exact one-row relation. -/
  row : ∀ i, 2^e i * X (i+1) = 3 * X i + K
  /-- Distinctness of numerators at a proper lag. -/
  hneq : ∀ i t, 0 < t → t < p → X i ≠ X (i+t)

namespace Cycle

/-- Changed sources over one lap. -/
def changes (C : Cycle) (t : ℕ) : Finset ℕ :=
  (Finset.range C.p).filter fun i => C.e i ≠ C.e (i+t)

/-- Number of changed letters under a translation. -/
def d (C : Cycle) (t : ℕ) : ℕ := (C.changes t).card

/-- Letter sum of the specified cyclic interval. -/
def clock (C : Cycle) (a L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, C.e (a+i)

/-- Order of a translation of the positions. -/
def order (C : Cycle) (t : ℕ) : ℕ := C.p / Nat.gcd t C.p

end Cycle
end SyracuseRotation

/-!
# Capped clock transport

Counts over a full lap are invariant under a shift of the starting cut.
Capping the letters bounds the loss under each block translation.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A periodic summand has the same sum over a lap starting at any cut. -/
private theorem periodic_sum (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The number of changed letters over a lap is independent of the starting cut. -/
theorem shifted_count (C : Cycle) (t a : ℕ) :
    ((Finset.range C.p).filter (fun i => C.e (a+i) ≠ C.e (a+i+t))).card = C.d t := by
  unfold d changes
  simp only [Finset.card_filter]
  refine periodic_sum C.p a (fun i => if C.e i ≠ C.e (i + t) then 1 else 0) ?_
  intro i
  simp only [Nat.add_right_comm i C.p t, C.ep]

/-- The sum on a block after capping each letter by the same bound. -/
private def cappedClock (C : Cycle) (a L M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, min (C.e (a + i)) M

/-- One block translation loses at most the cap times the lap disagreement count. -/
private theorem capped_step (C : Cycle) (a L M : ℕ) (hl : L ≤ C.p) :
    cappedClock C a L M ≤ cappedClock C (a + L) L M + C.d L * M := by
  let cost (i : ℕ) := if C.e (a + i) ≠ C.e (a + i + L) then M else 0
  have hcost : (∑ i ∈ Finset.range C.p, cost i) = C.d L * M := by
    change (∑ i ∈ Finset.range C.p,
      if C.e (a + i) ≠ C.e (a + i + L) then M else 0) = C.d L * M
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, shifted_count, Nat.cast_id]
  calc
    cappedClock C a L M ≤ ∑ i ∈ Finset.range L,
        (min (C.e (a + L + i)) M + cost i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.add_right_comm a L i]
      by_cases h : C.e (a + i) = C.e (a + i + L)
      · simp [cost, h]
      · simp only [cost, if_pos h]
        exact (min_le_right _ _).trans (Nat.le_add_left _ _)
    _ = cappedClock C (a + L) L M + ∑ i ∈ Finset.range L, cost i := by
      rw [Finset.sum_add_distrib, cappedClock]
    _ ≤ cappedClock C (a + L) L M + C.d L * M := by
      rw [← hcost]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hl) (fun _ _ _ => Nat.zero_le _)) _

/-- Capping permits transport from the terminal block to any of the first blocks. -/
theorem capped_transport (C : Cycle) (L N M : ℕ) (hl : L ≤ C.p)
    (hm : ∀ i < L, C.e (C.p-L+i) ≤ M) (j : ℕ) (hj : j < N) :
    C.clock (C.p-L) L ≤ C.clock (j*L) L + N * C.d L * M := by
  have hperiod (a : ℕ) : cappedClock C (a + C.p) L M = cappedClock C a L M := by
    simp only [cappedClock, Nat.add_right_comm a C.p, C.ep]
  have href : C.clock (C.p - L) L = cappedClock C (C.p - L) L M := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (min_eq_left (hm i (Finset.mem_range.mp hi))).symm
  have hiter (k : ℕ) :
      cappedClock C (C.p - L) L M ≤
        cappedClock C (C.p - L + k * L) L M + k * (C.d L * M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := capped_step C (C.p - L + k * L) L M hl
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.succ_mul]
      omega
  have hcut : C.p - L + (j + 1) * L = j * L + C.p := by
    rw [Nat.succ_mul]
    omega
  have hc : cappedClock C (j * L) L M ≤ C.clock (j * L) L :=
    Finset.sum_le_sum (fun i _ => min_le_left (C.e (j * L + i)) M)
  have hcoef : (j + 1) * (C.d L * M) ≤ N * (C.d L * M) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  have h := hiter (j + 1)
  rw [hcut, hperiod, ← href] at h
  exact h.trans (by simpa only [Nat.mul_assoc] using Nat.add_le_add hc hcoef)

end SyracuseRotation.Cycle

/-!
# Cyclic translations

Periodic indices descend to residues. Disagreement counts satisfy the
triangle inequality, and consecutive translates are distinct up to the
order of the lag.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Reduction modulo the period preserves any periodically extended value. -/
private theorem periodic_mod (f : ℕ → ℕ) (p : ℕ)
    (hp : ∀ i, f (i + p) = f i) (i : ℕ) : f (i % p) = f i := by
  have h (q : ℕ) : f (i % p + q * p) = f (i % p) := by
    induction q with
    | zero => simp
    | succ q ih => simp only [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  have hq := h (i / p)
  rw [Nat.mul_comm (i / p), Nat.mod_add_div] at hq
  exact hq.symm

/-- Reducing a cut modulo the period preserves its letter. -/
theorem letter_mod (C : Cycle) (i : ℕ) : C.e (i % C.p) = C.e i :=
  periodic_mod C.e C.p C.ep i

/-- Reducing a cut modulo the period preserves its state. -/
theorem state_mod (C : Cycle) (i : ℕ) : C.X (i % C.p) = C.X i :=
  periodic_mod C.X C.p C.xp i

/-- Disagreements across a composite shift are covered by the two shift counts. -/
theorem distance_sum (C : Cycle) (t u : ℕ) : C.d (t+u) ≤ C.d t + C.d u := by
  let B := (Finset.range C.p).filter (fun i => C.e (t + i) ≠ C.e (t + i + u))
  have hB : B.card = C.d u := shifted_count C u t
  have hs : C.changes (t + u) ⊆ C.changes t ∪ B := by
    intro i hi
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hi
    by_cases h : C.e i = C.e (i + t)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [Nat.add_comm t i]
      intro he
      apply hn
      rw [← Nat.add_assoc, h, he]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  rw [← hB]
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- A lag and its reduction modulo the period have the same disagreements. -/
private theorem distance_mod (C : Cycle) (t : ℕ) : C.d (t % C.p) = C.d t := by
  have h (i : ℕ) : C.e (i + t % C.p) = C.e (i + t) := by
    rw [← C.letter_mod (i + t % C.p), ← C.letter_mod (i + t)]
    rw [Nat.add_mod i (t % C.p), Nat.mod_mod, ← Nat.add_mod]
  simp only [d, changes, h]

/-- Repeated translation costs at most the number of steps times the lag count. -/
theorem distance_mul (C : Cycle) (t k : ℕ) : C.d ((k*t)%C.p) ≤ k*C.d t := by
  rw [distance_mod]
  induction k with
  | zero => simp [d, changes]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (distance_sum C (k*t) t).trans (Nat.add_le_add_right ih _)

/-- Reversing a cyclic translation preserves the number of disagreements. -/
theorem distance_reverse (C : Cycle) (t : ℕ) (ht : t ≤ C.p) : C.d (C.p-t) = C.d t := by
  rw [← shifted_count C (C.p - t) t]
  have h (i : ℕ) : t + i + (C.p - t) = i + C.p := by omega
  congr 1
  ext i
  simp only [changes, Finset.mem_filter, h, C.ep, Nat.add_comm t i, ne_comm]

/-- Any step count returning to the starting residue is divisible by the order. -/
private theorem order_dvd (C : Cycle) (t k : ℕ) (hk : C.p ∣ k * t) : C.order t ∣ k := by
  let g := Nat.gcd t C.p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right t C.hp
  have ht : t / g * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_left t C.p)
  have hp : C.p / g * g = C.p := Nat.div_mul_cancel (Nat.gcd_dvd_right t C.p)
  have hcop : Nat.Coprime (C.p / g) (t / g) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨c, hc⟩ := hk
  have hh : C.p / g * c = t / g * k := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = (C.p / g * g) * c := by ac_rfl
      _ = (t / g * g) * k := by rw [hp, ht, ← hc, Nat.mul_comm]
      _ = _ := by ac_rfl
  exact hcop.dvd_of_dvd_mul_left ⟨c, hh.symm⟩

/-- A positive number of steps below the order gives a nonzero residue. -/
theorem short_multiple (C : Cycle) (t k : ℕ) (hk : 0 < k) (hko : k < C.order t) :
    0 < (k*t)%C.p := by
  by_contra! h
  have hz : (k*t)%C.p = 0 := Nat.eq_zero_of_le_zero h
  exact (not_le_of_gt hko) (Nat.le_of_dvd hk (order_dvd C t k (Nat.dvd_of_mod_eq_zero hz)))

/-- Translates from the same cut at step counts below the order are distinct. -/
theorem translation_inj (C : Cycle) (t z i j : ℕ) (hi : i < C.order t) (hj : j < C.order t)
    (he : (z+i*t)%C.p = (z+j*t)%C.p) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi he.symm (by omega)).symm
  by_contra hn
  have hshift : j*t = i*t+(j-i)*t := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hij]
  have hmod : Nat.ModEq C.p (0+(z+i*t)) ((j-i)*t+(z+i*t)) := by
    rw [Nat.zero_add, show (j-i)*t+(z+i*t) = z+j*t by rw [hshift]; omega]
    exact he
  have hz := (Nat.ModEq.add_right_cancel' (z+i*t) hmod).symm
  change ((j-i)*t)%C.p = 0%C.p at hz
  rw [Nat.zero_mod] at hz
  exact (short_multiple C t (j-i) (by omega) (by omega)).ne' hz

end SyracuseRotation.Cycle

/-!
# Finite comparisons to which the limiting obstruction applies

The two numerical premises below follow from the cyclic estimate,
using a coarse upper bound for its finite geometric series.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- A comparison at a minimum cut with a prescribed disagreement budget. -/
def Cycle.feasible (C : Cycle) (t d : ℕ) : Prop :=
  (∀ j, C.X 0 ≤ C.X j) ∧
  (0 < t ∧ t < C.p) ∧
  C.d t ≤ d ∧
  (∀ s, 0 < s → s < C.p → C.p ≤ 2^(C.d s) * (C.B + min s (C.p-s))) ∧
  (∀ M, (∀ z < C.p, C.e z ≤ M) → C.p ≤ 32 * (C.B + 5*M))

end SyracuseRotation

/-!
# Realizing a comparison lap at the minimum of a primitive word

All bounds needed for the limiting argument come from the same
reduced numerator orbit. The translation counts and the total
positive variation are invariant under the chosen cut.
-/

set_option autoImplicit false

namespace SyracuseRotation

open SyracuseLag SyracuseCapacity

/-- A convenient integer majorant for the geometric sum in the lag estimate. -/
private theorem coarse_geom (d : ℕ) : geom d + 1 ≤ (2 : ℝ)^d := by
  induction d with
  | zero => norm_num [geom]
  | succ d ih =>
    rw [geom, pow_succ]
    linarith only [ih, geom_nonneg d]

/-- Clear the geometric sum against either upper bound on the cost per change. -/
private theorem coarse_lag (p d B r E T : ℕ)
    (h : 200*(p : ℝ) ≤ ((200*B + min (117*r) (200*E) : ℕ) : ℝ) * geom d)
    (ht : min (117*r) (200*E) ≤ 200*T) : p ≤ 2^d*(B+T) := by
  have hmul : 200*(p : ℝ) ≤ (200*((B : ℝ)+T)) * (2 : ℝ)^d := by
    refine h.trans (mul_le_mul ?_ ?_ (geom_nonneg d) (by positivity))
    · push_cast
      have hh : ((min (117*r) (200*E) : ℕ) : ℝ) ≤ 200*(T : ℝ) := by exact_mod_cast ht
      push_cast at hh
      linarith only [hh]
    · linarith only [coarse_geom d]
  have hp : (p : ℝ) ≤ 2^d*((B : ℝ)+T) := by linarith only [hmul]
  exact_mod_cast hp

/-- The variation of the word is bounded by the disagreement count times a letter cap. -/
private theorem mass_bound (w : List ℕ) (a t M : ℕ)
    (hm : ∀ j, letter w (a+j) ≤ M) : mass w t ≤ distance w t*M := by
  rw [← mass_translate w t a, ← distance_translate w t a]
  let s := (Finset.range w.length).filter (fun i => differs w t (a+i))
  have hsum : s.card*M = ∑ i ∈ Finset.range w.length,
      if differs w t (a+i) then M else 0 := by
    rw [← Finset.sum_filter]
    simp only [s, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  unfold differs
  by_cases h : letter w (a+i) = letter w (a+i+t)
  · simp [h]
  · simp only [decide_eq_true_eq, if_pos h]
    exact (Nat.sub_le _ _).trans (by rw [Nat.add_assoc]; exact hm _)

/-- A primitive word yields a single minimum lap, with the prescribed budget and all counts. -/
theorem minimum_lap (w : List ℕ) (hp : 0 < w.length)
    (hpos : ∀ e ∈ w, 0 < e)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2^w.sum - 3^w.length
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    ∃ C : Cycle, C.p = w.length ∧ C.K = K ∧ C.B = Nat.clog 2 K + origin_bits w.length ∧
      (∀ t, C.d t = distance w t) ∧
      (∀ t d, 0 < t → t < w.length → distance w t ≤ d → d ≤ 5 → C.feasible t d) := by
  classical
  intro D K
  let g := Nat.gcd D (syracuseAffineConstant w)
  let B := Nat.clog 2 K + origin_bits w.length
  obtain ⟨X, hg₀, hK, hgK, hx, hxper, hodd, hrow, hneq⟩ :=
    scaled_orbit w hpos hprim hg
  obtain ⟨a₀, h₀, _⟩ := exists_origin w hp hg g K X hg₀ hgK hx
  have hex : ∃ m, ∃ a, X a = m := ⟨X a₀, a₀, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  have hmin (i : ℕ) : X a ≤ X i := ha.le.trans (Nat.find_min' hex ⟨i, rfl⟩)
  let C : Cycle := {
    p := w.length
    K := K
    B := B
    e := fun i => letter w (a+i)
    X := fun i => X (a+i)
    hp := hp
    hK := hK
    he := fun i => by
      rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
      exact hpos _ (List.getElem_mem _)
    hx := fun i => by have h := hodd (a+i); omega
    hodd := fun i => hodd (a+i)
    ep := fun i => by simp only [letter, ← Nat.add_assoc, Nat.add_mod_right]
    xp := fun i => by rw [← Nat.add_assoc, hxper]
    hlow := by rw [Nat.add_zero]; exact (Nat.add_le_add_right (hmin a₀) _).trans h₀
    row := fun i => by rw [← Nat.add_assoc, hrow]
    hneq := fun i t ht hl => by rw [← Nat.add_assoc]; exact hneq _ t ht hl
  }
  have hcount (t : ℕ) : C.d t = distance w t := by
    rw [← distance_translate w t a]
    simp only [Cycle.d, Cycle.changes, C, differs, decide_eq_true_eq, Nat.add_assoc]
  refine ⟨C, rfl, rfl, rfl, hcount, ?_⟩
  intro t d ht hl hc hd
  refine ⟨fun i => ?_, ⟨ht, hl⟩, (hcount t).le.trans hc, ?_, ?_⟩
  · simpa only [C, Nat.add_zero] using hmin (a+i)
  · intro s hs hlt
    rw [hcount]
    exact coarse_lag _ _ _ _ _ _ (rotation_estimates w hpos hprim hg s hs hlt).1
      ((min_le_left _ _).trans (Nat.mul_le_mul_right _ (by decide : 117 ≤ 200)))
  · intro M hM
    have hmass : mass w t ≤ 5*M := by
      apply (mass_bound w a t M (fun i => ?_)).trans (Nat.mul_le_mul_right M (hc.trans hd))
      have h' := hM (i%C.p) (Nat.mod_lt _ C.hp)
      rw [C.letter_mod] at h'
      exact h'
    have h := coarse_lag _ _ _ _ _ (5*M) (rotation_estimates w hpos hprim hg t ht hl).1
      ((min_le_right _ _).trans (Nat.mul_le_mul_left _ hmass))
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hc.trans hd)))

end SyracuseRotation

/-!
# Absorbing a logarithmic period charge

A uniform linear lower bound on the combined bit budget implies an
exponential denominator bound beyond a uniform period threshold.
-/

set_option autoImplicit false

namespace SyracuseRotation

open SyracuseLag

/-- The binary exponential dominates the square from four on. -/
private theorem square_le_binary (n : ℕ) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_right n hn, hn]

/-- Any fixed multiple of the period charge and one extra bit fits in a long lap. -/
theorem charge_sublinear (m : ℕ) :
    ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, p₀ ≤ p → m*(origin_bits p+1) ≤ p := by
  let z := 4 + 254*m
  refine ⟨2^z, by positivity, ?_⟩
  intro p hp
  let q := Nat.log 2 p
  have hq : z ≤ q := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  have h₄ : 4 ≤ q := (Nat.le_add_right _ _).trans hq
  have hx : 254*m ≤ q := (Nat.le_add_left _ _).trans hq
  have hb : origin_bits p+1 ≤ 254*q := by
    unfold origin_bits
    dsimp only
    change 4 ≤ Nat.log 2 p at h₄
    unfold q
    split_ifs <;> omega
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by positivity) hp).ne'
  calc
    m*(origin_bits p+1) ≤ m*(254*q) := Nat.mul_le_mul_left _ hb
    _ = 254*m*q := by ring
    _ ≤ q*q := Nat.mul_le_mul_right _ hx
    _ ≤ 2^q := square_le_binary q h₄
    _ ≤ p := Nat.pow_log_le_self _ hp0

/-- Recover an exponential lower bound for the denominator from a combined bit charge. -/
theorem charge_power (R : ℕ) (hR : 0 < R) :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ p K : ℕ, p₀ ≤ p → 0 < K →
      p < R*(Nat.clog 2 K + origin_bits p) → 2^p < K^m := by
  obtain ⟨p₀, h₀, hp⟩ := charge_sublinear (2*R)
  refine ⟨2*R, p₀, by positivity, h₀, ?_⟩
  intro p K h₁ hk hl
  have hc : Nat.clog 2 K ≤ Nat.log 2 K + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  have hr := hl.trans_le (Nat.mul_le_mul_left R (Nat.add_le_add_right hc (origin_bits p)))
  have h : p < Nat.log 2 K * (2*R) := by
    nlinarith only [hr, hp p h₁]
  calc
    2^p < (2 : ℕ)^(Nat.log 2 K * (2*R)) :=
      Nat.pow_lt_pow_right (by decide) h
    _ = (2^Nat.log 2 K)^(2*R) := pow_mul _ _ _
    _ ≤ K^(2*R) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ hk.ne') _

end SyracuseRotation

/-!
# Two labels at a return scale

These conditions keep the first mark, the range of a possible second
mark and the implications of reusing a label on adjacent scales.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- A rational upper bound for the binary logarithm of three. -/
noncomputable def rate : ℝ := 317 / 200

/-- Restrictions on a scale ratio and its least positive marked coordinate. -/
def admissible (r x : ℝ) : Prop :=
  1 < r ∧ r+1 ≤ rate^3 ∧ 0 < x ∧ x+1 ≤ rate ∧
    (rate^2 < r+1 → r+1 ≤ rate^2 * (1+x))

/-- Necessary links from the first mark to the next scale, and back. -/
def transition (r x s y : ℝ) : Prop :=
  (rate^2 < s+1 → 1+y ≤ s*x) ∧
    (rate^2 < r+1 → ∃ u : ℝ, ∃ h : ℕ,
      (u = x ∨ (r+1 ≤ rate * (u+1) ∧ u+1 ≤ rate^2)) ∧
      u*s = 1+y+(h : ℝ)*s)

/-- Two labels with at most one position each and the growth bound on every gap. -/
def covered (r : ℝ) (A : Fin 2 → ℝ → Prop) : Prop :=
  1 < r ∧
    (∀ i x, A i x → 0 < x ∧ x < r) ∧
    (∀ i x y, A i x → A i y → x = y) ∧
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ r →
      (∀ i z, A i z → u < z → z < v → False) → v+1 ≤ rate * (u+1)

/-- This mark occurs and is at most every other mark. -/
def leastMark (A : Fin 2 → ℝ → Prop) (x : ℝ) : Prop :=
  (∃ i, A i x) ∧ ∀ i y, A i y → x ≤ y

end SyracuseRotation

/-!
# Data of successive returns of a rotation

The early convergents may be omitted. The positive error is the unit
of length and the ratio records the size of the preceding error.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- No nonzero multiple of this phase is an integer. -/
def aperiodic (α : ℝ) : Prop :=
  ∀ m l : ℤ, m ≠ 0 → (m : ℝ)*α ≠ l

/-- Consecutive signed convergents, indexed after the initial exceptional terms. -/
structure Returns (α : ℝ) where
  /-- Denominator. -/
  q : ℕ → ℤ
  /-- Numerator. -/
  p : ℕ → ℤ
  /-- Alternating sign. -/
  s : ℕ → ℤ
  /-- Absolute error. -/
  e : ℕ → ℝ
  /-- Ratio of previous to current error. -/
  r : ℕ → ℝ
  /-- Partial quotient. -/
  k : ℕ → ℕ
  /-- Positive denominators. -/
  hq : ∀ n, 0 < q n
  /-- Positive partial quotients. -/
  hk : ∀ n, 1 ≤ k n
  /-- The remaining term in the denominator recursion is positive. -/
  hQ : ∀ n, (k n : ℤ)*q n < q (n+1)
  /-- Allowed signs. -/
  hs : ∀ n, s n = 1 ∨ s n = -1
  /-- Errors alternate in sign. -/
  hflip : ∀ n, s (n+1) = -s n
  /-- Unimodularity. -/
  hdet : ∀ n, q n*p (n+1)-q (n+1)*p n = 1 ∨ q n*p (n+1)-q (n+1)*p n = -1
  /-- A signed integer approximation. -/
  heq : ∀ n, (q n : ℝ)*α-p n = (s n : ℝ)*e n
  /-- Positive errors. -/
  he : ∀ n, 0 < e n
  /-- The previous error exceeds the current one. -/
  hr : ∀ n, 1 < r n
  /-- Euclidean recursion for consecutive errors. -/
  hfold : ∀ n, r n * e n = (k n : ℝ)*e n + e (n+1)
  /-- The previous error at the next scale. -/
  hnext : ∀ n, r (n+1) * e (n+1) = e n
  /-- Smaller multiples cannot return inside the previous error. -/
  hbest : ∀ n (m l : ℤ), 0 < m → m < q n → r n * e n ≤ |(m : ℝ)*α-l|
  /-- The limiting width vanishes. -/
  hzero : Filter.Tendsto e Filter.atTop (nhds 0)
  /-- The denominators diverge. -/
  hinf : Filter.Tendsto q Filter.atTop Filter.atTop

/-- Signed comparison indices. The right endpoint is excluded for either sign. -/
def inBlock {α : ℝ} (T : Returns α) (n : ℕ) (j : ℤ) : Prop :=
  (T.s n = 1 ∧ 0 ≤ j ∧ j < T.q n) ∨
  (T.s n = -1 ∧ -T.q n ≤ j ∧ j < 0)

/-- A phase contributes an interior candidate at this rescaled position. -/
def visible {α : ℝ} (T : Returns α) (n : ℕ) (β x : ℝ) : Prop :=
  0 < x ∧ x < T.r n ∧ ∃ j l : ℤ, inBlock T n j ∧
    x * T.e n = β - (j : ℝ)*α - l

end SyracuseRotation

/-!
# Signed errors in a unimodular basis

A basis with opposite signed errors controls shorter returns and
restricts the coefficient of a comparison between consecutive scales.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- A pair with determinant `1` or `-1` generates every integer pair. -/
private theorem return_basis (q p Q P m l : ℤ)
    (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1) :
    ∃ A C : ℤ, m = A*q+C*Q ∧ l = A*p+C*P := by
  have hsquare : (q*P-Q*p)^2 = 1 := by
    rcases hdet with h | h <;> rw [h] <;> norm_num
  refine ⟨(q*P-Q*p)*(m*P-Q*l), (q*P-Q*p)*(q*l-m*p), ?_, ?_⟩
  · calc
      m = m*(q*P-Q*p)^2 := by rw [hsquare, mul_one]
      _ = _ := by ring
  · calc
      l = l*(q*P-Q*p)^2 := by rw [hsquare, mul_one]
      _ = _ := by ring

/-- The signed error is linear in the two integer basis coefficients. -/
private theorem return_error_coordinates (q p Q P σ m l : ℤ) (α θ φ : ℝ)
    (hs : σ = 1 ∨ σ = -1) (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1)
    (he : (q : ℝ)*α-p = (σ : ℝ)*θ) (hf : (Q : ℝ)*α-P = -(σ : ℝ)*φ) :
    ∃ A C : ℤ, m = A*q+C*Q ∧
      (σ : ℝ)*((m : ℝ)*α-l) = (A : ℝ)*θ-(C : ℝ)*φ := by
  obtain ⟨A, C, hm, hl⟩ := return_basis q p Q P m l hdet
  have hsquare : (σ : ℝ)^2 = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have herror : (m : ℝ)*α-l = (A : ℝ)*((q : ℝ)*α-p)+(C : ℝ)*((Q : ℝ)*α-P) := by
    rw [hm, hl]
    push_cast
    ring
  refine ⟨A, C, hm, ?_⟩
  rw [herror, he, hf]
  calc
    _ = (σ : ℝ)^2 * ((A : ℝ)*θ-(C : ℝ)*φ) := by ring
    _ = _ := by rw [hsquare, one_mul]

/-- A positive denominator with a nonpositive right coefficient has a positive left one. -/
private theorem return_left_positive {q Q m A C : ℤ} (hq : 0 < q) (hQ : 0 < Q)
    (hm : 0 < m) (hcoord : m = A*q+C*Q) (hC : C ≤ 0) : 1 ≤ A := by
  by_contra! hA
  have hqa := mul_nonpos_of_nonpos_of_nonneg (show A ≤ 0 by omega) hq.le
  have hQc := mul_nonpos_of_nonpos_of_nonneg hC hQ.le
  omega

/-- A positive denominator below `Q` has absolute error at least that of `q`. -/
theorem separation (q p Q P σ : ℤ) (α θ φ : ℝ)
    (hq : 0 < q) (hQ : q < Q) (hs : σ = 1 ∨ σ = -1)
    (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1)
    (hθ : 0 < θ) (hφ : 0 < φ)
    (he : (q : ℝ)*α-p = (σ : ℝ)*θ) (hf : (Q : ℝ)*α-P = -(σ : ℝ)*φ)
    (m l : ℤ) (hm : 0 < m) (hlt : m < Q) : θ ≤ |(m : ℝ)*α-l| := by
  obtain ⟨A, C, hcoord, herror⟩ := return_error_coordinates q p Q P σ m l α θ φ hs hdet he hf
  have habs : |(σ : ℝ)*((m : ℝ)*α-l)| = |(m : ℝ)*α-l| := by
    rcases hs with h | h
    · rw [h, Int.cast_one, one_mul]
    · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, abs_neg]
  rw [← habs, herror]
  have hQpos := hq.trans hQ
  by_cases hC : C ≤ 0
  · have hA := return_left_positive hq hQpos hm hcoord hC
    have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hC' : (C : ℝ) ≤ 0 := by exact_mod_cast hC
    have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
    have hright := mul_nonpos_of_nonpos_of_nonneg hC' hφ.le
    exact (show θ ≤ (A : ℝ)*θ-(C : ℝ)*φ by linarith only [hleft, hright]).trans (le_abs_self _)
  · have hC1 : 1 ≤ C := by omega
    have hA : A ≤ -1 := by
      by_contra! h
      have hleft := mul_nonneg (show 0 ≤ A by omega) hq.le
      have hright := mul_le_mul_of_nonneg_right hC1 hQpos.le
      rw [one_mul] at hright
      omega
    have hA' : (A : ℝ) ≤ -1 := by exact_mod_cast hA
    have hC' : (0 : ℝ) ≤ C := by exact_mod_cast (show 0 ≤ C by omega)
    have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
    have hright := mul_nonneg hC' hφ.le
    exact (show θ ≤ -((A : ℝ)*θ-(C : ℝ)*φ) by linarith only [hleft, hright]).trans (neg_le_abs _)

/-- An error in the open transition interval uses the right coefficient one. -/
theorem link_error (q p Q P σ : ℤ) (k : ℕ) (α θ φ : ℝ)
    (hq : 0 < q) (hk : 1 ≤ k) (hQ : (k : ℤ)*q < Q)
    (hs : σ = 1 ∨ σ = -1) (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1)
    (hθ : 0 < θ) (hφ : 0 < φ)
    (he : (q : ℝ)*α-p = (σ : ℝ)*θ) (hf : (Q : ℝ)*α-P = -(σ : ℝ)*φ)
    (m l : ℤ) (hm : 0 < m) (hlt : m < q+Q)
    (hlo : -((k : ℝ)*θ+φ) < (σ : ℝ)*((m : ℝ)*α-l))
    (hhi : (σ : ℝ)*((m : ℝ)*α-l) < θ) :
    ∃ h : ℕ, h < k ∧ (σ : ℝ)*((m : ℝ)*α-l) = -φ-(h : ℝ)*θ := by
  obtain ⟨A, C, hcoord, herror⟩ := return_error_coordinates q p Q P σ m l α θ φ hs hdet he hf
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hqk : q ≤ (k : ℤ)*q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hq.le
  have hQpos := (hq.trans_le hqk).trans hQ
  rw [herror] at hlo hhi
  have hC1 : C = 1 := by
    by_contra hn
    by_cases hC : C ≤ 0
    · have hA := return_left_positive hq hQpos hm hcoord hC
      have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
      have hC' : (C : ℝ) ≤ 0 := by exact_mod_cast hC
      have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
      have hright := mul_nonpos_of_nonpos_of_nonneg hC' hφ.le
      linarith only [hhi, hleft, hright]
    · have hC2 : 2 ≤ C := by omega
      have hA : A ≤ -(k : ℤ) := by
        by_contra! h
        have h1 : 1-(k : ℤ) ≤ A := by omega
        have hleft := mul_le_mul_of_nonneg_right h1 hq.le
        rw [sub_mul, one_mul] at hleft
        have hright := mul_le_mul_of_nonneg_right hC2 hQpos.le
        omega
      have hA' : (A : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hA
      have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC2
      have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
      have hright := mul_le_mul_of_nonneg_right hC' hφ.le
      linarith only [hlo, hleft, hright, hφ]
  subst C
  simp only [one_mul] at hcoord
  simp only [Int.cast_one, one_mul] at herror hlo
  have hA : A ≤ 0 := by
    by_contra! hn
    have hleft := mul_le_mul_of_nonneg_right (show 1 ≤ A by omega) hq.le
    rw [one_mul] at hleft
    omega
  let h := (-A).toNat
  have hcast : (h : ℤ) = -A := Int.toNat_of_nonneg (neg_nonneg.mpr hA)
  have hcast' : (h : ℝ) = -(A : ℝ) := by exact_mod_cast hcast
  have hh : (h : ℝ) < k := by
    by_contra! hn
    have hleft := mul_le_mul_of_nonneg_right hn hθ.le
    rw [hcast', neg_mul] at hleft
    linarith only [hlo, hleft]
  refine ⟨h, by exact_mod_cast hh, ?_⟩
  rw [herror, hcast']
  ring

end SyracuseRotation

/-!
# Least marks at consecutive scales

The two available labels control the first gap and the terminal gap.
When one mark cannot cover a scale, both labels must be present.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Two distinct labels exhaust the two-element label set. -/
private theorem two_label_cases (i j k : Fin 2) (hne : i ≠ j) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Distinct marked coordinates exhaust all mark positions and use both labels. -/
private theorem two_mark_positions {r x y : ℝ} {A : Fin 2 → ℝ → Prop}
    (ha : covered r A) (hx : ∃ i, A i x) (hy : ∃ i, A i y) (hxy : x < y) :
    (∀ k z, A k z → z = x ∨ z = y) ∧ ∀ k, ∃ z, A k z := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hne : i ≠ j := by
    intro h
    subst j
    exact (ne_of_lt hxy) (ha.2.2.1 i x y hi hj)
  constructor
  · intro k z hz
    rcases two_label_cases i j k hne with hk | hk
    · subst k
      exact Or.inl (ha.2.2.1 i z x hz hi)
    · subst k
      exact Or.inr (ha.2.2.1 j z y hz hj)
  · intro k
    rcases two_label_cases i j k hne with hk | hk
    · subst k
      exact ⟨x, hi⟩
    · subst k
      exact ⟨y, hj⟩

/-- Every covered scale has a least mark. -/
private theorem least_mark_exists {r : ℝ} {A : Fin 2 → ℝ → Prop}
    (ha : covered r A) : ∃ x, leastMark A x := by
  obtain ⟨i, z, hz⟩ : ∃ i z, A i z := by
    by_contra! hnone
    have h := ha.2.2.2 0 r le_rfl (by linarith only [ha.1]) le_rfl
      (fun j y hy _ _ => hnone j y hy)
    norm_num [rate] at h
    linarith only [ha.1, h]
  by_cases h : ∃ j y, A j y ∧ y < z
  · obtain ⟨j, y, hy, hyz⟩ := h
    have hpositions := (two_mark_positions ha ⟨j, hy⟩ ⟨i, hz⟩ hyz).1
    refine ⟨y, ⟨j, hy⟩, ?_⟩
    intro k u hu
    rcases hpositions k u hu with rfl | rfl
    · exact le_rfl
    · exact hyz.le
  · refine ⟨z, ⟨i, hz⟩, ?_⟩
    intro j y hy
    exact le_of_not_gt (fun hlt => h ⟨j, y, hy, hlt⟩)

/-- The gap from zero bounds the least marked coordinate. -/
private theorem first_gap_bound {r x : ℝ} {A : Fin 2 → ℝ → Prop}
    (ha : covered r A) (hx : leastMark A x) : x+1 ≤ rate := by
  obtain ⟨i, hi⟩ := hx.1
  obtain ⟨hpos, hlt⟩ := ha.2.1 i x hi
  have h := ha.2.2.2 0 x le_rfl hpos hlt.le (fun j z hz _ hzx =>
    (not_lt_of_ge (hx.2 j z hz)) hzx)
  simpa only [zero_add, mul_one] using h

/-- Two distinct marks bound both the gap between them and the terminal gap. -/
private theorem last_two_gaps {r x y : ℝ} {A : Fin 2 → ℝ → Prop}
    (ha : covered r A) (hx : ∃ i, A i x) (hy : ∃ i, A i y) (hxy : x < y) :
    y+1 ≤ rate * (x+1) ∧ r+1 ≤ rate * (y+1) := by
  have hpositions := (two_mark_positions ha hx hy hxy).1
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨hxpos, _⟩ := ha.2.1 i x hi
  obtain ⟨hypos, hyr⟩ := ha.2.1 j y hj
  constructor
  · apply ha.2.2.2 x y hxpos.le hxy hyr.le
    intro k z hz hxz hzy
    rcases hpositions k z hz with h | h
    · exact (not_lt_of_ge h.le) hxz
    · exact (not_lt_of_ge h.ge) hzy
  · apply ha.2.2.2 y r hypos.le hyr le_rfl
    intro k z hz hyz _
    rcases hpositions k z hz with h | h
    · exact (not_lt_of_ge (h.le.trans hxy.le)) hyz
    · exact (not_lt_of_ge h.le) hyz

/-- The gaps after the least mark bound the scale and force two labels at large scales. -/
private theorem tail_mark_bounds {r x : ℝ} {A : Fin 2 → ℝ → Prop}
    (ha : covered r A) (hx : leastMark A x) :
    r+1 ≤ rate^2 * (1+x) ∧ (rate^2 < r+1 → ∀ i, ∃ u, A i u) := by
  have hrate : 0 ≤ rate := by norm_num [rate]
  by_cases htwo : ∃ i y, A i y ∧ x < y
  · obtain ⟨i, y, hy, hxy⟩ := htwo
    obtain ⟨hgap, hlast⟩ := last_two_gaps ha hx.1 ⟨i, hy⟩ hxy
    refine ⟨?_, fun _ => (two_mark_positions ha hx.1 ⟨i, hy⟩ hxy).2⟩
    calc
      r+1 ≤ rate * (y+1) := hlast
      _ ≤ rate * (rate * (x+1)) := mul_le_mul_of_nonneg_left hgap hrate
      _ = rate^2 * (1+x) := by ring
  · obtain ⟨i, hi⟩ := hx.1
    obtain ⟨hpos, hlt⟩ := ha.2.1 i x hi
    have hlast := ha.2.2.2 x r hpos.le hlt le_rfl
      (fun j z hz hxz _ => htwo ⟨j, z, hz, hxz⟩)
    have hscale : rate ≤ rate^2 := by norm_num [rate]
    constructor
    · calc
        r+1 ≤ rate * (x+1) := hlast
        _ ≤ rate^2 * (x+1) := mul_le_mul_of_nonneg_right hscale (by positivity)
        _ = rate^2 * (1+x) := by rw [add_comm x]
    · intro hr
      have hgap := first_gap_bound ha hx
      have hup : r+1 ≤ rate^2 := hlast.trans (by
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hgap hrate)
      exact ((not_le_of_gt hr) hup).elim

/-- The least mark of a covered scale satisfies the bounds needed for the descent. -/
theorem first_mark (r : ℝ) (A : Fin 2 → ℝ → Prop) (ha : covered r A) :
    ∃ x, leastMark A x ∧ admissible r x := by
  obtain ⟨x, hx⟩ := least_mark_exists ha
  obtain ⟨i, hi⟩ := hx.1
  have hpos := (ha.2.1 i x hi).1
  have hgap := first_gap_bound ha hx
  have htail := (tail_mark_bounds ha hx).1
  refine ⟨x, hx, ha.1, ?_, hpos, hgap, fun _ => htail⟩
  calc
    r+1 ≤ rate^2 * (1+x) := htail
    _ ≤ rate^2 * rate := mul_le_mul_of_nonneg_left
      (by simpa only [add_comm x] using hgap) (sq_nonneg _)
    _ = rate^3 := by ring

/-- The shared-label rule forces the transition bounds on consecutive least marks. -/
theorem mark_step (r x s y : ℝ) (A B : Fin 2 → ℝ → Prop)
    (ha : covered r A) (hb : covered s B)
    (hx : leastMark A x) (hy : leastMark B y)
    (hrule : ∀ i u v, A i u → B i v → ∃ h : ℕ, u*s = 1+v+(h : ℝ)*s) :
    transition r x s y := by
  constructor
  · intro hs
    obtain ⟨i, hxi⟩ := hx.1
    obtain ⟨v, hvi⟩ := (tail_mark_bounds hb hy).2 hs i
    obtain ⟨h, he⟩ := hrule i x v hxi hvi
    have hmin := hy.2 i v hvi
    have hh : 0 ≤ (h : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hb.1])
    linarith only [he, hmin, hh]
  · intro hr
    obtain ⟨i, hyi⟩ := hy.1
    obtain ⟨u, hui⟩ := (tail_mark_bounds ha hx).2 hr i
    obtain ⟨h, he⟩ := hrule i u y hui hyi
    refine ⟨u, h, ?_, he⟩
    rcases eq_or_lt_of_le (hx.2 i u hui) with hxu | hxu
    · exact Or.inl hxu.symm
    · obtain ⟨hgap, hlast⟩ := last_two_gaps ha hx.1 ⟨i, hui⟩ hxu
      refine Or.inr ⟨hlast, hgap.trans ?_⟩
      simpa only [pow_two] using mul_le_mul_of_nonneg_left
        (first_gap_bound ha hx) (by norm_num [rate] : 0 ≤ rate)

end SyracuseRotation

/-!
# The finite descent of the first mark

A coefficient one is incompatible with the preceding scale. The
remaining coefficients give a fixed decrease of the first mark.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- The first gap bounds the first mark by the excess of the growth rate over one. -/
private theorem first_height {r x : ℝ} (h : admissible r x) : x ≤ 117 / 200 := by
  have hx := h.2.2.2.1
  norm_num [rate] at hx
  linarith only [hx]

/-- At a scale with ratio below seven fourths, the incoming link rules out a large ratio. -/
private theorem small_successor {r x s y : ℝ} (hr : admissible r x)
    (hs : admissible s y) (ht : transition r x s y) (hhi : s < 7/4) :
    s+1 ≤ rate^2 := by
  by_contra! hlarge
  have hy := hs.2.2.2.2 hlarge
  have hlink := ht.1 hlarge
  have hspos : 0 ≤ s := by linarith only [hs.1]
  have hx := mul_le_mul_of_nonneg_left (first_height hr) hspos
  have h := hy.trans (mul_le_mul_of_nonneg_left (hlink.trans hx) (sq_nonneg rate))
  norm_num [rate] at h
  linarith only [h, hhi]

/-- The second mark of a scale with coefficient two cannot supply a first mark
at a small successor, and its first mark cannot survive either. -/
private theorem two_before_one_impossible {r x s y : ℝ} (hr : admissible r x)
    (hs : admissible s y) (ht : transition r x s y)
    (hlo : 4/3 < s) (hhi : s < 7/4) (hsmall : s+1 ≤ rate^2)
    (hrec : r = 2+1/s) : False := by
  have hspos : 0 < s := by linarith only [hlo]
  have hfrac : (4/7 : ℝ) < 1/s := by
    apply (lt_div_iff₀ hspos).mpr
    linarith only [hhi]
  have hlarge : rate^2 < r+1 := by
    norm_num [rate]
    linarith only [hrec, hfrac]
  obtain ⟨u, h, hlabel, hlink⟩ := ht.2 hlarge
  have hy := hs.2.2.1
  rcases hlabel with hux | ⟨hulow, huhigh⟩
  · subst u
    have hslim : s ≤ rate^2-1 := by linarith only [hsmall]
    have hx : x*s ≤ (117/200)*(rate^2-1) :=
      (mul_le_mul_of_nonneg_right (first_height hr) hspos.le).trans
        (mul_le_mul_of_nonneg_left hslim (by norm_num))
    have hh : 0 ≤ (h : ℝ)*s := mul_nonneg (Nat.cast_nonneg h) hspos.le
    norm_num [rate] at hx
    linarith only [hx, hh, hlink, hy]
  · have hult : u < 1+1/s := by
      norm_num [rate] at huhigh
      linarith only [huhigh, hfrac]
    have humul := mul_lt_mul_of_pos_right hult hspos
    rw [add_mul, one_mul, div_mul_cancel₀ _ hspos.ne'] at humul
    have hzero : h = 0 := by
      by_contra hne
      have hone : (1 : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      have hmul : s ≤ (h : ℝ)*s := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hone hspos.le
      linarith only [humul, hmul, hlink, hy]
    rw [hzero, Nat.cast_zero, zero_mul, add_zero] at hlink
    have hcap : u*s ≤ rate := by linarith only [hlink, hs.2.2.2.1]
    have hpower : 3*s+1 ≤ rate*(u*s+s) := by
      calc
        _ = (r+1)*s := by
          rw [hrec, show (2 : ℝ)+1/s+1 = 3+1/s by ring, add_mul,
            div_mul_cancel₀ _ hspos.ne']
        _ ≤ (rate*(u+1))*s := mul_le_mul_of_nonneg_right hulow hspos.le
        _ = _ := by ring
    have hsum : u*s+s ≤ rate+s := by linarith only [hcap]
    have h := hpower.trans (mul_le_mul_of_nonneg_left hsum (by norm_num [rate]))
    norm_num [rate] at h
    linarith only [h, hlo]

/-- Admissible scales with the transition rules and the continued-fraction
ratio recurrence cannot form an infinite chain. -/
theorem no_chain (R X : ℕ → ℝ) (k : ℕ → ℕ)
    (hscale : ∀ n, admissible (R n) (X n))
    (hstep : ∀ n, transition (R n) (X n) (R (n+1)) (X (n+1)))
    (hk : ∀ n, 1 ≤ k n)
    (hrec : ∀ n, R n = (k n : ℝ) + 1 / R (n+1)) : False := by
  have hpos (n : ℕ) : 0 < R n := lt_trans zero_lt_one (hscale n).1
  have hinv (n : ℕ) : 0 < 1/R n := one_div_pos.mpr (hpos n)
  have hupper (n : ℕ) : R n < 3 := by
    have h := (hscale n).2.1
    norm_num [rate] at h
    linarith only [h]
  have hkupper (n : ℕ) : k n ≤ 2 := by
    have h : (k n : ℝ) < 3 := by
      linarith only [hrec n, hinv (n+1), hupper n]
    exact Nat.le_of_lt_succ (by exact_mod_cast h : k n < 3)
  have hlower (n : ℕ) : 4/3 < R n := by
    have h : (1/3 : ℝ) < 1/R (n+1) := by
      apply (lt_div_iff₀ (hpos (n+1))).mpr
      linarith only [hupper (n+1)]
    have hkn : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk n
    linarith only [hrec n, hkn, h]
  have hone_upper (n : ℕ) (hd : k n = 1) : R n < 7/4 := by
    have h : 1/R (n+1) < (3/4 : ℝ) := by
      apply (div_lt_iff₀ (hpos (n+1))).mpr
      linarith only [hlower (n+1)]
    have he := hrec n
    rw [hd, Nat.cast_one] at he
    linarith only [he, h]
  have hone_small (n : ℕ) (hd : k (n+1) = 1) : R (n+1)+1 ≤ rate^2 :=
    small_successor (hscale n) (hscale (n+1)) (hstep n) (hone_upper (n+1) hd)
  have htwo_late (n : ℕ) : k (n+2) = 2 := by
    by_contra hntwo
    have hnext : k (n+2) = 1 := by
      have hl := hk (n+2)
      have hu := hkupper (n+2)
      omega
    have hshi := hone_upper (n+2) hnext
    have hnot_one : k (n+1) ≠ 1 := by
      intro hprev
      have hsmall := hone_small n hprev
      have h := hrec (n+1)
      rw [hprev, Nat.cast_one] at h
      change R (n+1) = 1+1/R (n+2) at h
      have hfrac : (4/7 : ℝ) < 1/R (n+2) := by
        apply (lt_div_iff₀ (hpos (n+2))).mpr
        linarith only [hshi]
      norm_num [rate] at hsmall
      linarith only [hsmall, h, hfrac]
    have hprev : k (n+1) = 2 := by
      have hl := hk (n+1)
      have hu := hkupper (n+1)
      omega
    have h := hrec (n+1)
    rw [hprev, Nat.cast_ofNat] at h
    exact two_before_one_impossible (hscale (n+1)) (hscale (n+2)) (hstep (n+1))
      (hlower (n+2)) hshi (hone_small (n+1) hnext) h
  have htwo (n : ℕ) (hn : 2 ≤ n) : k n = 2 := by
    have he : n-2+2 = n := Nat.sub_add_cancel hn
    simpa only [he] using htwo_late (n-2)
  have hlarge (n : ℕ) (hn : 2 ≤ n) : 2 < R n := by
    have h := hrec n
    rw [htwo n hn, Nat.cast_ofNat] at h
    linarith only [h, hinv (n+1)]
  have hdec (n : ℕ) (hn : 2 ≤ n) : X (n+1)+49/400 ≤ X n := by
    have hnext := hlarge (n+1) (by omega)
    have htrigger : rate^2 < R (n+1)+1 := by
      norm_num [rate]
      linarith only [hnext]
    have hlink := (hstep n).1 htrigger
    have hfrac : 1/R (n+2) < (1/2 : ℝ) := by
      apply (div_lt_iff₀ (hpos (n+2))).mpr
      linarith only [hlarge (n+2) (by omega)]
    have hcap : R (n+1) < 5/2 := by
      have h := hrec (n+1)
      rw [htwo (n+1) (by omega), Nat.cast_ofNat] at h
      change R (n+1) = 2+1/R (n+2) at h
      linarith only [h, hfrac]
    have hmul := mul_le_mul_of_nonneg_right hcap.le (hscale n).2.2.1.le
    linarith only [hlink, hmul, first_height (hscale n)]
  linarith only [first_height (hscale 2), (hscale 7).2.2.1,
    hdec 2 (by decide), hdec 3 (by decide), hdec 4 (by decide),
    hdec 5 (by decide), hdec 6 (by decide)]

end SyracuseRotation

/-!
# Interior marks at successive returns

Best approximation makes each phase label unique inside the return arc.
Comparing the two signed index intervals at consecutive returns gives
the transition rule for a label that occurs on both scales.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Two indices in the same signed block differ by less than its width. -/
private theorem index_difference_lt {α : ℝ} (T : Returns α) (n : ℕ) {j k : ℤ}
    (hj : inBlock T n j) (hk : inBlock T n k) : k-j < T.q n := by
  rcases hj with ⟨hs, hlo, hhi⟩ | ⟨hs, hlo, hhi⟩ <;>
    rcases hk with ⟨ht, hlow, hhigh⟩ | ⟨ht, hlow, hhigh⟩ <;> omega

/-- Differing indices in one block cannot both place the same phase inside the arc. -/
private theorem no_ordered_indices {α : ℝ} (T : Returns α) (n : ℕ) {β x y : ℝ}
    {j k l m : ℤ} (hj : inBlock T n j) (hk : inBlock T n k) (hjk : j < k)
    (hxlo : 0 < x) (hxhi : x < T.r n) (hylo : 0 < y) (hyhi : y < T.r n)
    (hx : x*T.e n = β-(j : ℝ)*α-l) (hy : y*T.e n = β-(k : ℝ)*α-m) :
    False := by
  have hbest := T.hbest n (k-j) (l-m) (by omega) (index_difference_lt T n hj hk)
  have herror : ((k-j : ℤ) : ℝ)*α-((l-m : ℤ) : ℝ) = x*T.e n-y*T.e n := by
    push_cast
    linarith only [hx, hy]
  rw [herror] at hbest
  have hxpos := mul_pos hxlo (T.he n)
  have hypos := mul_pos hylo (T.he n)
  have hxbound := mul_lt_mul_of_pos_right hxhi (T.he n)
  have hybound := mul_lt_mul_of_pos_right hyhi (T.he n)
  have hlt : |x*T.e n-y*T.e n| < T.r n*T.e n :=
    abs_lt.mpr ⟨by linarith only [hxpos, hybound], by linarith only [hypos, hxbound]⟩
  exact (not_lt_of_ge hbest) hlt

/-- A phase label has at most one interior mark when the arc has width at most one. -/
theorem unique_mark {α : ℝ} (T : Returns α) (n : ℕ) (β x y : ℝ)
    (hx : visible T n β x) (hy : visible T n β y) (hsmall : T.r n * T.e n ≤ 1) : x = y := by
  obtain ⟨hxlo, hxhi, j, l, hj, hxe⟩ := hx
  obtain ⟨hylo, hyhi, k, m, hk, hye⟩ := hy
  have hjk : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · exact (no_ordered_indices T n hj hk h hxlo hxhi hylo hyhi hxe hye).elim
    · exact h
    · exact (no_ordered_indices T n hk hj h hylo hyhi hxlo hxhi hye hxe).elim
  subst k
  have hxpos := mul_pos hxlo (T.he n)
  have hypos := mul_pos hylo (T.he n)
  have hxbound := mul_lt_mul_of_pos_right hxhi (T.he n)
  have hybound := mul_lt_mul_of_pos_right hyhi (T.he n)
  have hlo : (-1 : ℝ) < ((m-l : ℤ) : ℝ) := by
    push_cast
    linarith only [hxe, hye, hxpos, hybound, hsmall]
  have hhi : ((m-l : ℤ) : ℝ) < 1 := by
    push_cast
    linarith only [hxe, hye, hypos, hxbound, hsmall]
  have hlo' : (-1 : ℤ) < m-l := by exact_mod_cast hlo
  have hhi' : m-l < 1 := by exact_mod_cast hhi
  have hlm : l = m := by omega
  subst m
  exact mul_right_cancel₀ (T.he n).ne' (hxe.trans hye.symm)

/-- The signed difference of two consecutive-block indices lies in the basis range. -/
private theorem successive_index_range {α : ℝ} (T : Returns α) (n : ℕ) {j k : ℤ}
    (hj : inBlock T n j) (hk : inBlock T (n+1) k) :
    0 < T.s n*(j-k) ∧ T.s n*(j-k) < T.q n+T.q (n+1) := by
  have hf := T.hflip n
  rcases hj with ⟨hs, hlo, hhi⟩ | ⟨hs, hlo, hhi⟩ <;>
    rcases hk with ⟨ht, hlow, hhigh⟩ | ⟨ht, hlow, hhigh⟩
  · omega
  · rw [hs, one_mul]
    omega
  · rw [hs, neg_one_mul]
    omega
  · omega

/-- A label visible at consecutive returns satisfies the integer transition rule. -/
theorem adjacent_mark {α : ℝ} (T : Returns α) (n : ℕ) (β x y : ℝ)
    (hx : visible T n β x) (hy : visible T (n+1) β y) :
    ∃ h : ℕ, x*T.r (n+1) = 1+y+(h : ℝ)*T.r (n+1) := by
  obtain ⟨hxlo, hxhi, j, l, hj, hxe⟩ := hx
  obtain ⟨hylo, hyhi, k, l', hk, hye⟩ := hy
  let m := T.s n*(j-k)
  let v := T.s n*(l'-l)
  have hm : 0 < m ∧ m < T.q n+T.q (n+1) := successive_index_range T n hj hk
  have hsign : (T.s n : ℝ)^2 = 1 := by
    rcases T.hs n with h | h <;> rw [h] <;> norm_num
  have herror : (T.s n : ℝ)*((m : ℝ)*α-v) = y*T.e (n+1)-x*T.e n := by
    dsimp only [m, v]
    push_cast
    calc
      _ = (T.s n : ℝ)^2 * (((j : ℝ)-(k : ℝ))*α-((l' : ℝ)-(l : ℝ))) := by ring
      _ = _ := by rw [hsign, one_mul]; linarith only [hxe, hye]
  have hxpos := mul_pos hxlo (T.he n)
  have hypos := mul_pos hylo (T.he (n+1))
  have hxbound := mul_lt_mul_of_pos_right hxhi (T.he n)
  have hybound := mul_lt_mul_of_pos_right hyhi (T.he (n+1))
  have hlo : -((T.k n : ℝ)*T.e n+T.e (n+1)) < (T.s n : ℝ)*((m : ℝ)*α-v) := by
    rw [herror]
    linarith only [hxbound, hypos, T.hfold n]
  have hhi : (T.s n : ℝ)*((m : ℝ)*α-v) < T.e n := by
    rw [herror]
    linarith only [hybound, hxpos, T.hnext n]
  have hnext : (T.q (n+1) : ℝ)*α-T.p (n+1) = -(T.s n : ℝ)*T.e (n+1) := by
    rw [T.heq (n+1), T.hflip n, Int.cast_neg]
  obtain ⟨h, _, he⟩ := link_error (T.q n) (T.p n) (T.q (n+1)) (T.p (n+1)) (T.s n)
    (T.k n) α (T.e n) (T.e (n+1)) (T.hq n) (T.hk n) (T.hQ n) (T.hs n)
    (T.hdet n) (T.he n) (T.he (n+1)) (T.heq n) hnext m v hm.1 hm.2 hlo hhi
  rw [herror] at he
  refine ⟨h, mul_right_cancel₀ (T.he (n+1)).ne' ?_⟩
  rw [mul_assoc, T.hnext n, add_mul, add_mul, mul_assoc, T.hnext n, one_mul]
  linarith only [he]

end SyracuseRotation

/-!
# The late return arcs exclude anchored phases

Short coefficients are excluded by best approximation. The remaining
coefficients reduce to finitely many fixed multiples of the phase.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- The arc width at the next scale is the error at the current scale. -/
theorem width_zero {α : ℝ} (T : Returns α) :
    Filter.Tendsto (fun n => T.r n * T.e n) Filter.atTop (nhds 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [T.hnext] using T.hzero

/-- A positive real number that is a negated integer is at least one. -/
theorem anchor_integer_gap (l : ℤ) (hl : 0 < -(l : ℝ)) : 1 ≤ -(l : ℝ) := by
  have hneg : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith only [hl])
  exact_mod_cast (show 1 ≤ -l by omega)

/-- Each fixed multiple of an aperiodic phase has a lower bound on its
positive differences from integers. -/
theorem anchor_distance {α : ℝ} (hi : aperiodic α) (d : ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℤ, 0 < (d : ℝ)*α-l → ε ≤ (d : ℝ)*α-l := by
  by_cases hd : d = 0
  · subst d
    refine ⟨1, zero_lt_one, ?_⟩
    intro l hl
    simpa only [Int.cast_zero, zero_mul, zero_sub] using
      anchor_integer_gap l (by simpa only [Int.cast_zero, zero_mul, zero_sub] using hl)
  · let u := (d : ℝ)*α
    let f := ⌊u⌋
    have hlt : (f : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (hi d f hd).symm
    refine ⟨u-f, sub_pos.mpr hlt, ?_⟩
    intro l hl
    have hf : l ≤ f := Int.le_floor.mpr (sub_pos.mp hl).le
    have hf' : (l : ℝ) ≤ f := by exact_mod_cast hf
    exact sub_le_sub_left hf' u

/-- Best approximation excludes both signs of a short integer coefficient. -/
theorem anchor_short_error {α : ℝ} (T : Returns α) (n : ℕ) (m l : ℤ)
    (hm : |m| < T.q n) (hlo : 0 < (m : ℝ)*α-l)
    (hhi : (m : ℝ)*α-l < T.r n * T.e n) (hwidth : T.r n * T.e n < 1) : False := by
  rcases lt_trichotomy m 0 with hn | hz | hp
  · have h := T.hbest n (-m) (-l) (by omega) (by
      rw [abs_of_neg hn] at hm
      exact hm)
    have heq : ((-m : ℤ) : ℝ)*α-((-l : ℤ) : ℝ) = -((m : ℝ)*α-l) := by
      push_cast
      ring
    rw [heq, abs_neg, abs_of_pos hlo] at h
    exact (not_le_of_gt hhi) h
  · rw [hz, Int.cast_zero, zero_mul, zero_sub] at hlo hhi
    have h := anchor_integer_gap l hlo
    linarith only [h, hhi, hwidth]
  · have h := T.hbest n m l hp ((le_abs_self m).trans_lt hm)
    rw [abs_of_pos hlo] at h
    exact (not_le_of_gt hhi) h

/-- An allowed index outside the short range has the opposite sign to
the convergent and differs from its denominator by a bounded offset. -/
theorem anchor_long_index {α : ℝ} (T : Returns α) (n : ℕ) (h j : ℤ)
    (hq : |h| < T.q n) (hj : inBlock T n j) (hm : ¬ |h-j| < T.q n) :
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ |h| ∧ h-j = -T.s n*(T.q n+c) := by
  have hh := abs_lt.mp hq
  rcases hj with ⟨hs, hjlo, hjhi⟩ | ⟨hs, hjlo, hjhi⟩
  · have hupper : h-j < T.q n := by omega
    have hneg : h-j ≤ -T.q n := by
      by_contra! hc
      exact hm (abs_lt.mpr ⟨hc, hupper⟩)
    have habs := neg_le_abs h
    refine ⟨-(h-j)-T.q n, by omega, by omega, ?_⟩
    rw [hs, neg_one_mul]
    omega
  · have hlower : -T.q n < h-j := by omega
    have hpos : T.q n ≤ h-j := by
      by_contra! hc
      exact hm (abs_lt.mpr ⟨hlower, hc⟩)
    have habs := le_abs_self h
    refine ⟨h-j-T.q n, by omega, by omega, ?_⟩
    rw [hs, neg_neg, one_mul]
    omega

/-- At all sufficiently late scales an anchored phase has no interior mark. -/
theorem no_anchor {α : ℝ} (T : Returns α) (hi : aperiodic α) (β : ℝ)
    (h l : ℤ) (hb : β = (h : ℝ)*α+l) :
    ∀ᶠ n in Filter.atTop, ∀ x, ¬ visible T n β x := by
  have hsmall : ∀ᶠ n in atTop, T.r n * T.e n < 1 :=
    (width_zero T).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have hq : ∀ᶠ n in atTop, |h| < T.q n :=
    (T.hinf.eventually (eventually_ge_atTop (|h|+1))).mono (fun n hn => by omega)
  have hsum : Tendsto (fun n => T.r n*T.e n+T.e n) atTop (nhds 0) := by
    simpa only [add_zero] using (width_zero T).add T.hzero
  have hsep : ∀ᶠ n in atTop, ∀ d ∈ Finset.Icc (-|h|) |h|,
      ∀ z : ℤ, 0 < (d : ℝ)*α-z → T.r n*T.e n+T.e n < (d : ℝ)*α-z := by
    rw [eventually_all_finset]
    intro d _
    obtain ⟨ε, hε, hgap⟩ := anchor_distance hi d
    exact (hsum.eventually (Iio_mem_nhds hε)).mono
      (fun _ hn z hz => hn.trans_le (hgap z hz))
  filter_upwards [hsmall, hq, hsep] with n hn hqn hsn
  intro x hx
  obtain ⟨hpos, hlt, j, z, hj, heq⟩ := hx
  let m := h-j
  let b := z-l
  have herror : (m : ℝ)*α-b = x*T.e n := by
    rw [hb] at heq
    dsimp only [m, b]
    push_cast
    linarith only [heq]
  have hlower : 0 < (m : ℝ)*α-b := herror ▸ mul_pos hpos (T.he n)
  have hupper : (m : ℝ)*α-b < T.r n*T.e n := by
    rw [herror]
    exact mul_lt_mul_of_pos_right hlt (T.he n)
  by_cases hm : |m| < T.q n
  · exact anchor_short_error T n m b hm hlower hupper hn
  · obtain ⟨c, hc, hcmax, hindex⟩ := anchor_long_index T n h j hqn hj hm
    let d := -T.s n*c
    have hdmem : d ∈ Finset.Icc (-|h|) |h| := by
      apply Finset.mem_Icc.mpr
      rcases T.hs n with hs | hs <;> simp [d, hs] <;> omega
    have hm' : m = -T.s n*T.q n+d := by
      rw [show m = h-j from rfl, hindex]
      unfold d
      ring
    have herr : ((-T.s n : ℤ) : ℝ)*((T.q n : ℝ)*α-(T.p n : ℝ)) = -T.e n := by
      rw [T.heq n]
      rcases T.hs n with hs | hs <;> rw [hs] <;> norm_num
    have htranslate :
        (d : ℝ)*α-((b+T.s n*T.p n : ℤ) : ℝ) = (m : ℝ)*α-b+T.e n := by
      calc
        _ = (m : ℝ)*α-b-((-T.s n : ℤ) : ℝ)*((T.q n : ℝ)*α-(T.p n : ℝ)) := by
          rw [hm']
          push_cast
          ring
        _ = _ := by rw [herr]; ring
    have hpositive : 0 < (d : ℝ)*α-((b+T.s n*T.p n : ℤ) : ℝ) := by
      rw [htranslate]
      exact add_pos hlower (T.he n)
    have hgap := hsn d hdmem (b+T.s n*T.p n) hpositive
    rw [htranslate] at hgap
    linarith only [hgap, hupper]

end SyracuseRotation

/-!
# The Euclidean expansion of an aperiodic phase

Each step keeps two integer approximations and their opposite signed
errors. Aperiodicity keeps the Euclidean remainder positive.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Two successive approximations before the initial terms are discarded. -/
private structure ExpansionPair (α : ℝ) where
  /-- The previous denominator. -/
  q : ℤ
  /-- The previous numerator. -/
  p : ℤ
  /-- The current denominator. -/
  Q : ℤ
  /-- The current numerator. -/
  P : ℤ
  /-- The sign of the previous error. -/
  sign : ℤ
  /-- The magnitude of the previous error. -/
  prev : ℝ
  /-- The magnitude of the current error. -/
  err : ℝ
  /-- The previous denominator can be zero at the entrance. -/
  hq : 0 ≤ q
  /-- The current denominator is positive. -/
  hQ : 0 < Q
  /-- The sign is a unit. -/
  hsign : sign = 1 ∨ sign = -1
  /-- The two integer columns have unit determinant. -/
  hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1
  /-- The error of the previous approximation. -/
  hprev : (q : ℝ)*α-p = (sign : ℝ)*prev
  /-- The current error has the opposite sign. -/
  herr : (Q : ℝ)*α-P = -(sign : ℝ)*err
  /-- The current error is positive. -/
  hpos : 0 < err
  /-- The Euclidean errors strictly decrease. -/
  hlt : err < prev

/-- Start with the integer columns `(0,1)` and `(1,0)`. -/
private def expansion_start {α : ℝ} (ha : 0 < α) (hb : α < 1) : ExpansionPair α where
  q := 0
  p := 1
  Q := 1
  P := 0
  sign := -1
  prev := 1
  err := α
  hq := by decide
  hQ := by decide
  hsign := Or.inr rfl
  hdet := by norm_num
  hprev := by norm_num
  herr := by norm_num
  hpos := ha
  hlt := hb

/-- The quotient of the two errors rounded down to a natural number. -/
private noncomputable def expansion_digit {α : ℝ} (S : ExpansionPair α) : ℕ :=
  ⌊S.prev / S.err⌋₊

/-- Each quotient is at least one because the previous error is larger. -/
private theorem expansion_digit_pos {α : ℝ} (S : ExpansionPair α) :
    1 ≤ expansion_digit S := by
  unfold expansion_digit
  apply Nat.le_floor
  exact (le_div_iff₀ S.hpos).mpr (by simpa only [Nat.cast_one, one_mul] using S.hlt.le)

/-- One Euclidean step updates the integer columns and subtracts the quotient times the error. -/
private noncomputable def expansion_next {α : ℝ} (S : ExpansionPair α)
    (hi : aperiodic α) : ExpansionPair α := by
  let k := expansion_digit S
  have hk : (0 : ℤ) < k := by exact_mod_cast (Nat.zero_lt_of_lt (expansion_digit_pos S))
  have hQ : 0 < (k : ℤ)*S.Q+S.q := add_pos_of_pos_of_nonneg (mul_pos hk S.hQ) S.hq
  have htotal : (((k : ℤ)*S.Q+S.q : ℤ) : ℝ)*α-↑((k : ℤ)*S.P+S.p) =
      (S.sign : ℝ)*(S.prev-(k : ℝ)*S.err) := by
    push_cast
    calc
      _ = (k : ℝ)*((S.Q : ℝ)*α-S.P)+((S.q : ℝ)*α-S.p) := by ring
      _ = _ := by rw [S.herr, S.hprev]; ring
  have hnonneg : 0 ≤ S.prev-(k : ℝ)*S.err := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ S.hpos).mp
    exact Nat.floor_le (div_nonneg (S.hpos.trans S.hlt).le S.hpos.le)
  have hremainder : 0 < S.prev-(k : ℝ)*S.err := by
    by_contra! h
    have hzero := le_antisymm h hnonneg
    exact hi _ ((k : ℤ)*S.P+S.p) hQ.ne' (sub_eq_zero.mp (by rw [htotal, hzero, mul_zero]))
  have hsmall : S.prev-(k : ℝ)*S.err < S.err := by
    have h : S.prev < ((k : ℝ)+1)*S.err := (div_lt_iff₀ S.hpos).mp (Nat.lt_floor_add_one _)
    linarith only [h]
  refine {
    q := S.Q
    p := S.P
    Q := (k : ℤ)*S.Q+S.q
    P := (k : ℤ)*S.P+S.p
    sign := -S.sign
    prev := S.err
    err := S.prev-(k : ℝ)*S.err
    hq := S.hQ.le
    hQ := hQ
    hsign := ?_
    hdet := ?_
    hprev := ?_
    herr := ?_
    hpos := hremainder
    hlt := hsmall }
  · rcases S.hsign with h | h <;> simp [h]
  · rw [show S.Q*((k : ℤ)*S.P+S.p)-((k : ℤ)*S.Q+S.q)*S.P = -(S.q*S.P-S.Q*S.p) by ring]
    rcases S.hdet with h | h <;> simp [h]
  · simpa only [Int.cast_neg] using S.herr
  · simpa only [Int.cast_neg, neg_neg] using htotal

/-- After the previous denominator becomes positive, the next denominator grows strictly. -/
private theorem expansion_next_order {α : ℝ} (S : ExpansionPair α) (hi : aperiodic α)
    (hq : 0 < S.q) : (expansion_next S hi).q < (expansion_next S hi).Q := by
  change S.Q < (expansion_digit S : ℤ)*S.Q+S.q
  have h : (1 : ℤ) ≤ expansion_digit S := by exact_mod_cast expansion_digit_pos S
  have hm := mul_le_mul_of_nonneg_right h S.hQ.le
  rw [one_mul] at hm
  omega

/-- A decreasing positive error sequence that halves in two steps tends to zero. -/
private theorem expansion_errors_zero (e : ℕ → ℝ) (hp : ∀ n, 0 < e n)
    (hd : ∀ n, e (n+1) ≤ e n) (hh : ∀ n, e (n+2) ≤ e n/2) :
    Filter.Tendsto e Filter.atTop (nhds 0) := by
  have hanti : Antitone e := antitone_nat_of_succ_le hd
  have hbound (n : ℕ) : e (2*n) ≤ e 0*(1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_succ]
      calc
        _ ≤ e (2*n)/2 := hh (2*n)
        _ ≤ (e 0*(1/2 : ℝ)^n)/2 := by linarith only [ih]
        _ = _ := by ring
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hlim : Filter.Tendsto (fun n : ℕ => e 0*(1/2 : ℝ)^n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hgeo.const_mul (e 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans (hp n))
  · intro a ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 a ha)
    exact Filter.eventually_atTop.mpr ⟨2*N, fun n hn =>
      (hanti hn).trans_lt ((hbound N).trans_lt (hN N le_rfl))⟩

/-- Discarding the initial exceptional terms gives signed return data at every scale. -/
theorem exists_returns (α : ℝ) (ha : 0 < α) (hb : α < 1) (hi : aperiodic α) :
    Nonempty (Returns α) := by
  let base := expansion_next (expansion_start ha hb) hi
  let S : ℕ → ExpansionPair α := Nat.rec (expansion_next base hi) (fun _ F => expansion_next F hi)
  let e (n : ℕ) := (S n).err
  have hprev (n : ℕ) : (S (n+1)).prev = e n := rfl
  have hnext (n : ℕ) : e (n+1) = (S n).prev-(expansion_digit (S n) : ℝ)*e n := rfl
  have hpos (n : ℕ) : 0 < e n := (S n).hpos
  have hdec (n : ℕ) : e (n+1) < e n := (S (n+1)).hlt
  have hq (n : ℕ) : 0 < (S n).q := by
    cases n with
    | zero => exact base.hQ
    | succ n => exact (S n).hQ
  have horder (n : ℕ) : (S n).q < (S n).Q := by
    cases n with
    | zero => exact expansion_next_order base hi (expansion_start ha hb).hQ
    | succ n => exact expansion_next_order (S n) hi (hq n)
  have hfold (n : ℕ) : (S n).prev = (expansion_digit (S n) : ℝ)*e n+e (n+1) := by
    rw [hnext]
    ring
  have hhalf (n : ℕ) : e (n+2) ≤ e n/2 := by
    have h := hfold (n+1)
    rw [hprev] at h
    have hk : (1 : ℝ) ≤ expansion_digit (S (n+1)) := by exact_mod_cast expansion_digit_pos (S (n+1))
    have hm := mul_le_mul_of_nonneg_right hk (hpos (n+1)).le
    rw [one_mul] at hm
    linarith only [h, hm, hdec (n+1)]
  have hden (n : ℕ) : (n : ℤ) ≤ (S n).Q := by
    induction n with
    | zero => exact (S 0).hQ.le
    | succ n ih =>
      have h : (S n).Q < (S (n+1)).Q := horder (n+1)
      omega
  refine ⟨{
    q := fun n => (S n).Q
    p := fun n => (S n).P
    s := fun n => -(S n).sign
    e := e
    r := fun n => (S n).prev / e n
    k := fun n => expansion_digit (S n)
    hq := fun n => (S n).hQ
    hk := fun n => expansion_digit_pos (S n)
    hQ := ?_
    hs := ?_
    hflip := fun _ => rfl
    hdet := fun n => (S (n+1)).hdet
    heq := ?_
    he := hpos
    hr := ?_
    hfold := ?_
    hnext := ?_
    hbest := ?_
    hzero := expansion_errors_zero e hpos (fun n => (hdec n).le) hhalf
    hinf := ?_ }⟩
  · intro n
    change (expansion_digit (S n) : ℤ)*(S n).Q < (expansion_digit (S n) : ℤ)*(S n).Q+(S n).q
    have h := hq n
    omega
  · intro n
    rcases (S n).hsign with h | h <;> simp [h]
  · intro n
    simpa only [Int.cast_neg] using (S n).herr
  · intro n
    exact (lt_div_iff₀ (hpos n)).mpr (by simpa only [one_mul] using (S n).hlt)
  · intro n
    rw [div_mul_cancel₀ _ (hpos n).ne']
    exact hfold n
  · intro n
    rw [div_mul_cancel₀ _ (hpos (n+1)).ne', hprev]
  · intro n m l hm hl
    rw [div_mul_cancel₀ _ (hpos n).ne']
    exact separation (S n).q (S n).p (S n).Q (S n).P (S n).sign α (S n).prev (e n)
      (hq n) (horder n) (S n).hsign (S n).hdet ((S n).hpos.trans (S n).hlt) (hpos n)
      (S n).hprev (S n).herr m l hm hl
  · apply Filter.tendsto_atTop.mpr
    intro z
    refine Filter.eventually_atTop.mpr ⟨z.toNat, fun n hn => ?_⟩
    have h : (z.toNat : ℤ) ≤ n := by exact_mod_cast hn
    have hz : z ≤ (z.toNat : ℤ) := by omega
    exact hz.trans (h.trans (hden n))

end SyracuseRotation

/-!
# Exclusion from two covered phases

Eventual coverage by two phases would supply least marks on a tail of the
return sequence. The adjacent mark rule and the return ratios then give the
chain excluded by the descent theorem.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Cancelling the positive error terms gives the recurrence of return ratios. -/
private theorem return_ratio_recurrence {α : ℝ} (T : Returns α) (n : ℕ) :
    T.r n = (T.k n : ℝ) + 1 / T.r (n + 1) := by
  have hr : T.r (n + 1) ≠ 0 := by linarith only [T.hr (n + 1)]
  have he : T.e n ≠ 0 := (T.he n).ne'
  have hratio : 1 / T.r (n + 1) * T.e n = T.e (n + 1) := by
    rw [← T.hnext n, ← mul_assoc, div_mul_cancel₀ _ hr, one_mul]
  apply mul_right_cancel₀ he
  rw [add_mul, hratio]
  exact T.hfold n

/-- Two phases cannot eventually satisfy the gap bound in every return block. -/
theorem two_phase_clash {α : ℝ} (T : Returns α) (β : Fin 2 → ℝ)
    (hg : ∀ᶠ n in Filter.atTop, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ T.r n →
      (∀ i z, visible T n (β i) z → u < z → z < v → False) →
      v + 1 ≤ rate * (u + 1)) : False := by
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp hg
  have hsmall : ∀ᶠ n in Filter.atTop, T.r n * T.e n < 1 :=
    (tendsto_order.mp (width_zero T)).2 1 (by norm_num)
  obtain ⟨Ns, hNs⟩ := Filter.eventually_atTop.mp hsmall
  let N := max Ng Ns
  let A (n : ℕ) (i : Fin 2) (x : ℝ) := visible T (N + n) (β i) x
  have hcover (n : ℕ) : covered (T.r (N + n)) (A n) := by
    have hgTail : Ng ≤ N + n := (le_max_left _ _).trans (Nat.le_add_right _ _)
    have hsTail : Ns ≤ N + n := (le_max_right _ _).trans (Nat.le_add_right _ _)
    refine ⟨T.hr _, ?_, ?_, hNg _ hgTail⟩
    · intro i x hx
      exact ⟨hx.1, hx.2.1⟩
    · intro i u v hu hv
      exact unique_mark T (N + n) (β i) u v hu hv (hNs _ hsTail).le
  have hmarks (n : ℕ) : ∃ x, leastMark (A n) x ∧ admissible (T.r (N + n)) x :=
    first_mark _ _ (hcover n)
  choose X hleast hadm using hmarks
  refine no_chain (fun n => T.r (N + n)) X (fun n => T.k (N + n)) hadm ?_
    (fun n => T.hk (N + n)) ?_
  · intro n
    apply mark_step _ _ _ _ (A n) (A (n + 1)) (hcover n) (hcover (n + 1))
      (hleast n) (hleast (n + 1))
    intro i u v hu hv
    exact adjacent_mark T (N + n) (β i) u v hu
      (by simpa only [A, Nat.add_assoc] using hv)
  · intro n
    simpa only [Nat.add_assoc] using return_ratio_recurrence T (N + n)

end SyracuseRotation

/-!
# Growth along positive affine rows

Clock products control the states across a block. The same row bounds
control how many positions in a lap can carry a large exponent.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A single row increases the state plus the denominator by at most a factor of two. -/
private theorem row_growth (C : Cycle) (i : ℕ) :
    C.X (i+1) + C.K ≤ 2 * (C.X i + C.K) := by
  have he : (2 : ℕ)^1 ≤ 2^C.e i := Nat.pow_le_pow_right (by decide) (C.he i)
  rw [pow_one] at he
  have h := Nat.mul_le_mul_right (C.X (i+1)) he
  rw [C.row] at h
  omega

/-- Growth over an arbitrary block of rows. -/
theorem state_growth (C : Cycle) (a i : ℕ) :
    C.X (a+i)+C.K ≤ 2^i * (C.X a+C.K) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      C.X (a+(i+1))+C.K ≤ 2 * (C.X (a+i)+C.K) := by
        rw [← Nat.add_assoc]
        exact row_growth C (a+i)
      _ ≤ 2 * (2^i * (C.X a+C.K)) := Nat.mul_le_mul_left _ ih
      _ = 2^(i+1) * (C.X a+C.K) := by rw [pow_succ]; ring

/-- A bit bound on the current height bounds the next letter. -/
theorem letter_cap (C : Cycle) (i b : ℕ) (hh : C.X i+C.K ≤ 2^b) : C.e i ≤ b+2 := by
  have hx : 1 ≤ C.X (i+1) := C.hx (i+1)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    (2 : ℕ)^C.e i ≤ 2^C.e i * C.X (i+1) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^C.e i) hx
    _ = 3 * C.X i + C.K := C.row i
    _ ≤ 4 * (C.X i + C.K) := by omega
    _ ≤ 4 * 2^b := Nat.mul_le_mul_left _ hh
    _ = 2^(b+2) := by rw [pow_add]; ring

/-- Peel off the first letter of a nonempty block. -/
private theorem clock_head (C : Cycle) (a L : ℕ) :
    C.clock a (L+1) = C.e a + C.clock (a+1) L := by
  simp only [clock, Finset.sum_range_succ', Nat.add_zero]
  rw [add_comm (C.e a)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

/-- Omitting all the additive terms gives a lower clock product. -/
theorem clock_lower (C : Cycle) (a L : ℕ) :
    3^L * C.X a ≤ 2^(C.clock a L) * C.X (a+L) := by
  induction L generalizing a with
  | zero => simp [clock]
  | succ L ih =>
    rw [clock_head, pow_add (2 : ℕ), show a+(L+1) = (a+1)+L by omega]
    calc
      3^(L+1) * C.X a = 3^L * (3 * C.X a) := by rw [pow_succ]; ring
      _ ≤ 3^L * (3 * C.X a + C.K) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^C.e a * (3^L * C.X (a+1)) := by rw [← C.row a]; ring
      _ ≤ 2^C.e a * (2^(C.clock (a+1) L) * C.X ((a+1)+L)) :=
        Nat.mul_le_mul_left _ (ih (a+1))
      _ = (2^C.e a * 2^(C.clock (a+1) L)) * C.X ((a+1)+L) := by ring

/-- A block's clock product bounds the accumulated additive terms. -/
theorem clock_upper (C : Cycle) (a L : ℕ) :
    2^(C.clock a L) * (C.X (a+L)+C.K) ≤
      3^L * C.X a + 2^(C.clock a L) * 3^L * C.K := by
  induction L generalizing a with
  | zero => simp [clock]
  | succ L ih =>
    rw [clock_head, pow_add (2 : ℕ), show a+(L+1) = (a+1)+L by omega]
    let U : ℕ := 2^C.e a * 2^(C.clock (a+1) L)
    have hU : 0 < U := by
      dsimp [U]
      positivity
    have hscale : 1 + U ≤ 3 * U := by omega
    calc
      U * (C.X ((a+1)+L)+C.K) =
          2^C.e a * (2^(C.clock (a+1) L) * (C.X ((a+1)+L)+C.K)) := by
        dsimp [U]
        ring
      _ ≤ 2^C.e a * (3^L * C.X (a+1) + 2^(C.clock (a+1) L) * 3^L * C.K) :=
        Nat.mul_le_mul_left _ (ih (a+1))
      _ = 3^(L+1) * C.X a + 3^L * (1 + U) * C.K := by
        rw [mul_add, ← mul_left_comm, C.row a, pow_succ]
        dsimp [U]
        ring
      _ ≤ 3^(L+1) * C.X a + 3^L * (3 * U) * C.K := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hscale)) _
      _ = 3^(L+1) * C.X a + U * 3^(L+1) * C.K := by
        rw [pow_succ]
        ring

/-- At a selected row, a power of the threshold can be charged to its height. -/
private theorem selected_row (C : Cycle) (i u : ℕ) (he : u ≤ C.e i) :
    2^u * (C.X (i+1)+C.K) ≤ 2^(C.B+2) * (C.X i+C.K) := by
  have hK : 1 + C.K ≤ 2^C.B :=
    (Nat.add_le_add_right (C.hx 0) C.K).trans C.hlow
  have hx : C.K * 1 ≤ C.K * C.X (i+1) := Nat.mul_le_mul_left C.K (C.hx (i+1))
  have hy : C.X (i+1) + C.K ≤ (1+C.K) * C.X (i+1) := by
    rw [add_mul, one_mul]
    simpa only [mul_one] using Nat.add_le_add_left hx (C.X (i+1))
  calc
    (2 : ℕ)^u * (C.X (i+1)+C.K) ≤ 2^C.e i * ((1+C.K)*C.X (i+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) hy
    _ = (1+C.K) * (3*C.X i+C.K) := by rw [mul_left_comm, C.row]
    _ ≤ 2^C.B * (4*(C.X i+C.K)) := Nat.mul_le_mul hK (by omega)
    _ = 2^(C.B+2) * (C.X i+C.K) := by rw [pow_add]; ring

/-- Prefix induction bounds the number of selected large letters in a full lap. -/
theorem multiplicity (C : Cycle) (s : Finset ℕ) (u : ℕ)
    (hs : ∀ i ∈ s, i < C.p) (he : ∀ i ∈ s, u ≤ C.e i) :
    s.card * u ≤ 2*C.p + s.card * C.B := by
  let m (k : ℕ) := ((Finset.range k).filter (fun i => i ∈ s)).card
  have hprefix : ∀ k : ℕ, 2^(u*m k) * (C.X k+C.K) ≤
      2^(k+(C.B+1)*m k) * (C.X 0+C.K) := by
    intro k
    induction k with
    | zero => simp [m]
    | succ k ih =>
      by_cases hk : k ∈ s
      · have hm : m (k+1) = m k+1 := by
          simp [m, Finset.range_add_one, Finset.filter_insert, hk]
        rw [hm, show u*(m k+1) = u*m k+u by ring, pow_add (2 : ℕ) (u*m k) u, mul_assoc]
        calc
          2^(u*m k) * (2^u * (C.X (k+1)+C.K)) ≤
              2^(u*m k) * (2^(C.B+2) * (C.X k+C.K)) :=
            Nat.mul_le_mul_left _ (selected_row C k u (he k hk))
          _ = 2^(C.B+2) * (2^(u*m k) * (C.X k+C.K)) := by ring
          _ ≤ 2^(C.B+2) * (2^(k+(C.B+1)*m k) * (C.X 0+C.K)) :=
            Nat.mul_le_mul_left _ ih
          _ = 2^(k+1+(C.B+1)*(m k+1)) * (C.X 0+C.K) := by
            rw [show k+1+(C.B+1)*(m k+1) = (C.B+2)+(k+(C.B+1)*m k) by ring, pow_add]
            ring
      · have hm : m (k+1) = m k := by
          simp [m, Finset.range_add_one, Finset.filter_insert, hk]
        rw [hm]
        calc
          2^(u*m k) * (C.X (k+1)+C.K) ≤ 2^(u*m k) * (2*(C.X k+C.K)) :=
            Nat.mul_le_mul_left _ (row_growth C k)
          _ = 2 * (2^(u*m k) * (C.X k+C.K)) := by ring
          _ ≤ 2 * (2^(k+(C.B+1)*m k) * (C.X 0+C.K)) := Nat.mul_le_mul_left _ ih
          _ = 2^(k+1+(C.B+1)*m k) * (C.X 0+C.K) := by
            rw [show k+1+(C.B+1)*m k = (k+(C.B+1)*m k)+1 by omega, pow_succ]
            ring
  have hfilter : (Finset.range C.p).filter (fun i => i ∈ s) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hs i hi, hi⟩⟩
  have hcard : s.card ≤ C.p := by
    rw [← Finset.card_range C.p, ← hfilter]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h := hprefix C.p
  have hperiod : C.X C.p = C.X 0 := by simpa only [zero_add] using C.xp 0
  have hm : m C.p = s.card := by simp only [m, hfilter]
  rw [hperiod, hm] at h
  have hX : 0 < C.X 0 + C.K := by have := C.hx 0; omega
  have hpow := le_of_mul_le_mul_right h hX
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  rw [mul_comm u, add_mul, one_mul, mul_comm C.B s.card] at hexp
  omega

end SyracuseRotation.Cycle

/-!
# Height bound from the terminal block

A cap on the letters before the reference cut controls the clocks of
all blocks used to traverse the lap. The block product estimates then
bound the height at every cut.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- The last block's clock and the reference height bound its power of three. -/
private theorem terminal_power (C : Cycle) (L : ℕ) (hl : L ≤ C.p) :
    3^L ≤ 2^(C.clock (C.p-L) L + C.B) := by
  have hx0 : C.X 0 ≤ 2^C.B := (Nat.le_add_right _ _).trans C.hlow
  have hperiod : C.X C.p = C.X 0 := by simpa only [zero_add] using C.xp 0
  calc
    3^L ≤ 3^L * C.X (C.p-L) := by
      have hx : 1 ≤ C.X (C.p-L) := C.hx (C.p-L)
      simpa only [mul_one] using Nat.mul_le_mul_left (3^L) hx
    _ ≤ 2^(C.clock (C.p-L) L) * C.X (C.p-L+L) := C.clock_lower (C.p-L) L
    _ ≤ 2^(C.clock (C.p-L) L + C.B) := by
      rw [Nat.sub_add_cancel hl, hperiod, pow_add]
      exact Nat.mul_le_mul_left _ hx0

/-- A lower bound on a block clock controls its height increase and additive error. -/
private theorem block_step (C : Cycle) (a L A : ℕ)
    (hclock : 3^L ≤ 2^(C.clock a L + A)) :
    C.X (a+L)+C.K ≤ 2^A * (C.X a+C.K) + 3^L * C.K := by
  let S := C.clock a L
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ)^S)
  calc
    2^S * (C.X (a+L)+C.K) ≤ 3^L * C.X a + 2^S * 3^L * C.K := C.clock_upper a L
    _ ≤ 2^(S+A) * (C.X a+C.K) + 2^S * 3^L * C.K :=
      Nat.add_le_add_right (Nat.mul_le_mul hclock (Nat.le_add_right _ _)) _
    _ = 2^S * (2^A * (C.X a+C.K) + 3^L * C.K) := by rw [pow_add]; ring

/-- Capping the letters in the terminal block bounds every letter in the lap. -/
theorem block_cap (C : Cycle) (L N M : ℕ) (hL : 0 < L) (hl : L ≤ C.p)
    (hn : C.p ≤ N*L) (hm : ∀ i < L, C.e (C.p-L+i) ≤ M) (i : ℕ) (hi : i < C.p) :
    C.e i ≤ C.B + 3*L + N*(C.B+N*C.d L*M+1)+2 := by
  let A := C.B + N * C.d L * M
  let H := C.B + 2 * L
  have hstep (j : ℕ) (hj : j < N) :
      C.X (j*L+L)+C.K ≤ 2^A * (C.X (j*L)+C.K) + 3^L * C.K := by
    apply block_step
    apply (terminal_power C L hl).trans
    apply Nat.pow_le_pow_right (by decide)
    have htransport := C.capped_transport L N M hl hm j hj
    dsimp only [A]
    omega
  have herr : 3^L * C.K ≤ 2^H := by
    have hK : C.K ≤ 2^C.B := (Nat.le_add_left _ _).trans C.hlow
    calc
      _ ≤ 4^L * 2^C.B := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) L) hK
      _ = 2^H := by
        rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
        congr 1
        dsimp only [H]
        omega
  have hblocks (j : ℕ) (hj : j ≤ N) : C.X (j*L)+C.K ≤ 2^(H+j*(A+1)) := by
    induction j with
    | zero =>
      simpa only [Nat.zero_mul, Nat.add_zero] using
        C.hlow.trans (Nat.pow_le_pow_right (by decide) (show C.B ≤ H by dsimp [H]; omega))
    | succ j ih =>
      have hj' : j < N := by omega
      let b := H + j * (A + 1)
      have hE : H ≤ A + b := by dsimp only [b]; omega
      have herr' : 3^L * C.K ≤ 2^(A+b) :=
        herr.trans (Nat.pow_le_pow_right (by decide) hE)
      calc
        _ = C.X (j*L+L)+C.K := by rw [Nat.succ_mul]
        _ ≤ 2^A * (C.X (j*L)+C.K) + 3^L * C.K := hstep j hj'
        _ ≤ 2^A * 2^b + 2^(A+b) := Nat.add_le_add (Nat.mul_le_mul_left _ (ih hj'.le)) herr'
        _ = 2^(H+(j+1)*(A+1)) := by
          have heq : H+(j+1)*(A+1) = A+b+1 := by dsimp only [b]; ring
          rw [heq, pow_succ', pow_add (2 : ℕ) A b, two_mul]
  let j := i / L
  let r := i % L
  have hj : j < N := (Nat.div_lt_iff_lt_mul hL).mpr (hi.trans_le hn)
  have hr : r < L := Nat.mod_lt i hL
  have hiEq : j*L+r = i := by
    simpa only [j, r, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div i L
  have hheight : C.X i+C.K ≤ 2^(r+(H+j*(A+1))) := by
    rw [← hiEq, pow_add]
    exact (C.state_growth (j*L) r).trans (Nat.mul_le_mul_left _ (hblocks j hj.le))
  have hletter := C.letter_cap i _ hheight
  have hcoef := Nat.mul_le_mul_right (A+1) hj.le
  change C.e i ≤ C.B + 3*L + N*(A+1)+2
  dsimp only [H] at hletter
  omega

end SyracuseRotation.Cycle

/-!
# Families of cyclic comparisons with a small initial height

A free ultrafilter fixes the limits of finitely many normalized quantities
at once. All inequalities in the individual laps are ordinary natural
number inequalities.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A single free ultrafilter used throughout the comparison. -/
noncomputable def tail : Ultrafilter ℕ := Ultrafilter.of atTop

/-- The filter of the chosen comparison sequence. -/
noncomputable abbrev along : Filter ℕ := tail

/-- Every ordinary tail condition holds along the comparison. -/
theorem along_le : along ≤ atTop := Ultrafilter.of_le _

/-- A finite disjunction valid along the comparison has a persistent witness. -/
theorem stable_choice {ι : Type} [Finite ι] (P : ℕ → ι → Prop)
    (h : ∀ᶠ n in along, ∃ i, P n i) : ∃ i, ∀ᶠ n in along, P n i := by
  by_contra hneg
  have hn : ∀ i, ∀ᶠ n in along, ¬ P n i :=
    fun i => Ultrafilter.eventually_not.mpr (fun hi => hneg ⟨i, hi⟩)
  obtain ⟨n, ⟨i, hi⟩, hh⟩ := (h.and (Filter.eventually_all.mpr hn)).exists
  exact hh i hi

/-- A bounded real sequence has a limit along the comparison. -/
theorem along_limit (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ᶠ n in along, a ≤ f n ∧ f n ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f along (nhds x) := by
  obtain ⟨x, hx, h⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    (tail.map f) hf
  exact ⟨x, hx, h⟩

/-- Integer differences persist on taking real limits. -/
theorem integer_limit {f : ℕ → ℝ} {x : ℝ} (ht : Tendsto f along (nhds x))
    (hf : ∀ᶠ i in along, ∃ l : ℤ, f i = l) : ∃ l : ℤ, x = l := by
  by_contra h
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h' => h ⟨_, h'.symm⟩)
  have hm := (tendsto_order.mp ht).1 (⌊x⌋ : ℝ) hl
  have hn := (tendsto_order.mp ht).2 _ (Int.lt_floor_add_one x)
  obtain ⟨i, ⟨l, he⟩, hlo, hhi⟩ := (hf.and (hm.and hn)).exists
  rw [he] at hlo hhi
  have h₁ : ⌊x⌋ < l := by exact_mod_cast hlo
  have h₂ : l < ⌊x⌋ + 1 := by exact_mod_cast hhi
  omega

/-- A natural number expressed in units of the period. -/
noncomputable def Cycle.frac (C : Cycle) (i : ℕ) : ℝ := (i : ℝ) / C.p

/-- Additivity in the numerator of a normalized quantity. -/
theorem Cycle.frac_add (C : Cycle) (i j : ℕ) :
    C.frac (i+j) = C.frac i + C.frac j := by
  simp only [frac, Nat.cast_add, add_div]

/-- Multiplication by a natural coefficient before normalization. -/
theorem Cycle.frac_mul (C : Cycle) (i j : ℕ) :
    C.frac (i*j) = (i : ℝ) * C.frac j := by
  simp only [frac, Nat.cast_mul, mul_div_assoc]

/-- A normalized quantity is nonnegative. -/
theorem Cycle.frac_nonneg (C : Cycle) (i : ℕ) : 0 ≤ C.frac i := by
  unfold frac
  positivity

/-- The entire period has normalized size one. -/
theorem Cycle.frac_period (C : Cycle) : C.frac C.p = 1 :=
  div_self (by exact_mod_cast C.hp.ne' : (C.p : ℝ) ≠ 0)

/-- Strict order is preserved by normalization. -/
theorem Cycle.frac_lt (C : Cycle) {i j : ℕ} : C.frac i < C.frac j ↔ i < j := by
  unfold frac
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast C.hp : (0 : ℝ) < C.p)]
  exact Nat.cast_lt

/-- Weak order is preserved by normalization. -/
theorem Cycle.frac_le (C : Cycle) {i j : ℕ} : C.frac i ≤ C.frac j ↔ i ≤ j :=
  le_iff_le_iff_lt_iff_lt.mpr C.frac_lt

/-- Finitely many changed sources and their limiting phases and letters. -/
structure Family (d : ℕ) where
  /-- The laps. -/
  C : ℕ → Cycle
  /-- The proper shifts. -/
  t : ℕ → ℕ
  /-- Positions of the changed sources in one lap. -/
  b : ℕ → Fin d → ℕ
  /-- Limiting shift. -/
  α : ℝ
  /-- Limiting source positions. -/
  β : Fin d → ℝ
  /-- Limiting exponents at these positions. -/
  w : Fin d → ℝ
  /-- At most five labels. -/
  hd : d ≤ 5
  /-- Periods diverge. -/
  hp : Tendsto (fun i => (C i).p) along atTop
  /-- The height budget divided by the period goes to zero. -/
  hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0)
  /-- Use the minimum as the initial state. -/
  hmin : ∀ i j, (C i).X 0 ≤ (C i).X j
  /-- Proper translation of each word. -/
  ht : ∀ i, 0 < t i ∧ t i < (C i).p
  /-- A uniform disagreement bound. -/
  hcount : ∀ i, (C i).d (t i) ≤ d
  /-- Labels cover all disagreements on one lap. -/
  hlist : ∀ i z, z < (C i).p → (C i).e z ≠ (C i).e (z+t i) → ∃ j, b i j = z
  /-- The labels are lap indices. -/
  hb : ∀ i j, b i j < (C i).p
  /-- Every fixed positive multiple is eventually a proper shift. -/
  horder : Tendsto (fun i => (C i).order (t i)) along atTop
  /-- The coarse cyclic lag estimate at all proper shifts. -/
  hlag : ∀ i s, 0 < s → s < (C i).p →
    (C i).p ≤ 2^((C i).d s) * ((C i).B + min s ((C i).p-s))
  /-- The positive-mass estimate at the chosen shift. -/
  hlarge : ∀ i M, (∀ z < (C i).p, (C i).e z ≤ M) →
    (C i).p ≤ 32 * ((C i).B + 5*M)
  /-- The shift phase converges. -/
  htend : Tendsto (fun i => (C i).frac (t i)) along (nhds α)
  /-- The changed positions converge. -/
  hpos : ∀ j, Tendsto (fun i => (C i).frac (b i j)) along (nhds (β j))
  /-- The normalized letters at the changed positions converge. -/
  hmass : ∀ j, Tendsto (fun i => (C i).frac ((C i).e (b i j))) along (nhds (w j))

/-- A point of the rotation orbit of the origin. -/
def anchored (α β : ℝ) : Prop := ∃ h l : ℤ, β = (h : ℝ)*α+l

end SyracuseRotation

/-!
# Irrationality of the limiting shift

Every fixed multiple is eventually proper. Its disagreement count
stays bounded, so a return arbitrarily close to an integer would
contradict the cyclic growth estimate.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Distance to the nearest endpoint of the period bounds the error
from every integer. -/
theorem Cycle.short_arc (C : Cycle) (i : ℕ) (l : ℤ) :
    C.frac (min (i%C.p) (C.p-i%C.p)) ≤ |C.frac i-l| := by
  let r := i % C.p
  let a := i / C.p
  have h : C.frac i = C.frac r + a := by
    have he : r + a*C.p = i := by
      dsimp only [r, a]
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hh := congrArg C.frac he
    rw [C.frac_add, C.frac_mul, C.frac_period, mul_one] at hh
    exact hh.symm
  by_cases ha : l ≤ (a : ℤ)
  · have h' : (l : ℝ) ≤ a := by exact_mod_cast ha
    apply le_trans (C.frac_le.mpr (min_le_left _ _))
    apply le_trans _ (le_abs_self _)
    rw [h]
    change C.frac r ≤ _
    linarith only [h']
  · have h' : (a : ℝ)+1 ≤ l := by exact_mod_cast (show (a : ℤ)+1 ≤ l by omega)
    apply le_trans (C.frac_le.mpr (min_le_right _ _))
    apply le_trans _ (neg_le_abs _)
    have he : C.frac (C.p-r)+C.frac r = 1 := by
      rw [← C.frac_add, Nat.sub_add_cancel (Nat.mod_lt i C.hp).le, C.frac_period]
    rw [h]
    change C.frac (C.p-r) ≤ _
    linarith only [he, h']

namespace Family

variable {d : ℕ}

/-- A fixed positive multiple cannot converge to an integer. -/
private theorem positive_aperiodic (f : Family d) (k : ℕ) (hk : 0 < k) (l : ℤ) :
    (k : ℝ) * f.α ≠ l := by
  intro he
  let A : ℕ := 2^(k*d)
  have ht : Tendsto (fun i => (A : ℝ) * ((f.C i).frac (f.C i).B +
      |(k : ℝ) * (f.C i).frac (f.t i) - (l : ℝ)|)) along (nhds 0) := by
    have ht := tendsto_const_nhds (x := (A : ℝ)) |>.mul
      (f.hB.add (((tendsto_const_nhds (x := (k : ℝ))).mul f.htend).sub
        (tendsto_const_nhds (x := (l : ℝ)))).abs)
    simpa only [he, sub_self, abs_zero, zero_add, mul_zero] using ht
  have hs := (tendsto_order.mp ht).2 1 zero_lt_one
  have ho := f.horder.eventually (eventually_gt_atTop k)
  obtain ⟨i, hsmall, horder⟩ := (hs.and ho).exists
  let C := f.C i
  let t := f.t i
  let s := (k*t)%C.p
  have hpos : 0 < s := C.short_multiple t k hk horder
  have hbound := f.hlag i s hpos (Nat.mod_lt _ C.hp)
  have hdist : C.d s ≤ k*d := (C.distance_mul t k).trans (Nat.mul_le_mul_left k (f.hcount i))
  have hr : C.p ≤ A*(C.B + min s (C.p-s)) :=
    hbound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hdist))
  have hc := C.frac_le.mpr hr
  rw [C.frac_period, C.frac_mul, C.frac_add] at hc
  have hmin := C.short_arc (k*t) l
  rw [C.frac_mul] at hmin
  apply (not_le_of_gt hsmall)
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hmin _) (by positivity))

/-- Every nonzero integer multiple of the limiting phase avoids the integers. -/
theorem irrational_shift (f : Family d) : aperiodic f.α := by
  intro m l hm he
  rcases lt_or_gt_of_ne hm with h | h
  · apply f.positive_aperiodic (-m).toNat (by omega) (-l)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -m), Int.cast_neg,
      Int.cast_neg, neg_mul, he]
  · apply f.positive_aperiodic m.toNat (by omega) l
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg h.le]

/-- The limit is in the open unit interval. -/
theorem interior (f : Family d) : 0 < f.α ∧ f.α < 1 := by
  have hlo : 0 ≤ f.α := ge_of_tendsto f.htend
    (Eventually.of_forall fun i => (f.C i).frac_nonneg _)
  have hhi : f.α ≤ 1 := le_of_tendsto f.htend (Eventually.of_forall fun i => by
    exact ((f.C i).frac_le.mpr (f.ht i).2.le).trans_eq (f.C i).frac_period)
  have ha := f.irrational_shift 1 0 one_ne_zero
  have hb := f.irrational_shift 1 1 one_ne_zero
  norm_num at ha hb
  exact ⟨lt_of_le_of_ne hlo (Ne.symm ha), lt_of_le_of_ne hhi hb⟩

end Family
end SyracuseRotation

/-!
# Locating disagreements along signed returns

A mismatch under a signed return is witnessed by an adjacent translated
pair along the walk for the original lag.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- The natural representative of a signed multiple of the lag. -/
def Cycle.lag (C : Cycle) (t q : ℕ) (s : ℤ) : ℕ :=
  if s = 1 then (q*t)%C.p else C.p - (q*t)%C.p

/-- The signed return count is bounded by the cost of all steps of the walk. -/
theorem Cycle.lag_count (C : Cycle) (t q : ℕ) (s : ℤ) :
    C.d (C.lag t q s) ≤ q*C.d t := by
  by_cases h : s = 1
  · rw [lag, if_pos h]
    exact C.distance_mul t q
  · rw [lag, if_neg h, C.distance_reverse _ (Nat.mod_lt _ C.hp).le]
    exact C.distance_mul t q

/-- Reducing a shift modulo the period preserves the translated letter. -/
private theorem Cycle.letter_shift_mod (C : Cycle) (a b : ℕ) :
    C.e (a+b%C.p) = C.e (a+b) := by
  rw [← C.letter_mod (a+b%C.p), ← C.letter_mod (a+b)]
  rw [Nat.add_mod a (b%C.p), Nat.mod_mod, ← Nat.add_mod]

/-- The normalized index differs from its normalized residue by the quotient. -/
private theorem Cycle.frac_mod (C : Cycle) (z : ℕ) :
    C.frac z = C.frac (z%C.p) + ((z/C.p : ℕ) : ℝ) := by
  calc
    C.frac z = C.frac (z%C.p+(z/C.p)*C.p) := by
      rw [Nat.mul_comm (z/C.p), Nat.mod_add_div]
    _ = _ := by rw [C.frac_add, C.frac_mul, C.frac_period, mul_one]

/-- Distinct endpoint values along a walk yield a mismatched step. -/
private theorem walk_step (g : ℕ → ℕ) (q : ℕ) (h : g 0 ≠ g q) :
    ∃ i < q, g i ≠ g (i+1) := by
  induction q with
  | zero => exact (h rfl).elim
  | succ q ih =>
    by_cases he : g q = g (q+1)
    · obtain ⟨i, hi, hm⟩ := ih (fun hq => h (hq.trans he))
      exact ⟨i, by omega, hm⟩
    · exact ⟨q, Nat.lt_succ_self q, he⟩

/-- A walk with unequal endpoints passes a labeled disagreement. -/
private theorem Family.lookup_path {d : ℕ} (f : Family d) (i a q : ℕ)
    (hm : (f.C i).e a ≠ (f.C i).e (a+q*f.t i)) :
    ∃ h < q, ∃ u : Fin d, ∃ l : ℕ,
      (f.C i).frac (a+h*f.t i) = (f.C i).frac (f.b i u) + (l : ℝ) := by
  let C := f.C i
  let t := f.t i
  obtain ⟨h, hh, he⟩ :=
    walk_step (fun h => C.e (a+h*t)) q (by simpa using hm)
  let z := a+h*t
  have hz : C.e z ≠ C.e (z+t) := by
    simpa only [z, Nat.succ_mul, ← Nat.add_assoc] using he
  have hmod : C.e (z%C.p) ≠ C.e (z%C.p+t) := by
    rw [C.letter_mod z, Nat.add_comm (z%C.p) t, C.letter_shift_mod t z, Nat.add_comm t z]
    exact hz
  obtain ⟨u, hu⟩ := f.hlist i (z%C.p) (Nat.mod_lt _ C.hp) hmod
  refine ⟨h, hh, u, z/C.p, ?_⟩
  change C.frac z = C.frac (f.b i u) + ((z/C.p : ℕ) : ℝ)
  rw [hu]
  exact C.frac_mod z

/-- Every signed return disagreement comes from a label in the signed index range. -/
theorem Family.lookup {d : ℕ} (f : Family d) (T : Returns f.α) (n i z : ℕ)
    (hm : (f.C i).e z ≠ (f.C i).e
      (z+(f.C i).lag (f.t i) (T.q n).toNat (T.s n))) :
    ∃ j : ℤ, inBlock T n j ∧ ∃ u : Fin d, ∃ l : ℤ,
      (f.C i).frac z = (f.C i).frac (f.b i u) - (j : ℝ)*(f.C i).frac (f.t i) - l := by
  let C := f.C i
  let t := f.t i
  let q := (T.q n).toNat
  have hq : (q : ℤ) = T.q n := Int.toNat_of_nonneg (T.hq n).le
  change C.e z ≠ C.e (z+C.lag t q (T.s n)) at hm
  rcases T.hs n with hs | hs
  · have hwalk : C.e z ≠ C.e (z+q*t) := by
      rwa [Cycle.lag, if_pos hs, C.letter_shift_mod] at hm
    obtain ⟨h, hh, u, l, he⟩ := f.lookup_path i z q hwalk
    refine ⟨(h : ℤ), Or.inl ⟨hs, by positivity, ?_⟩, u, -(l : ℤ), ?_⟩
    · rw [← hq]
      exact_mod_cast hh
    · rw [C.frac_add, C.frac_mul] at he
      push_cast
      linarith only [he]
  · let r := (q*t)%C.p
    let L := C.p-r
    let v := q*t/C.p
    have hr : r ≤ C.p := (Nat.mod_lt _ C.hp).le
    have hl : L+r = C.p := Nat.sub_add_cancel hr
    have heq : C.e (z+L+q*t) = C.e z := by
      rw [← C.letter_shift_mod (z+L) (q*t)]
      change C.e (z+L+r) = C.e z
      rw [Nat.add_assoc, hl, C.ep]
    have hm' : C.e z ≠ C.e (z+L) := by
      simpa only [Cycle.lag, hs, if_neg (by decide : (-1 : ℤ) ≠ 1)] using hm
    have hwalk : C.e (z+L) ≠ C.e (z+L+q*t) := by
      rw [heq]
      exact hm'.symm
    obtain ⟨h, hh, u, l, he⟩ := f.lookup_path i (z+L) q hwalk
    have hL : C.frac L + C.frac r = 1 := by
      rw [← C.frac_add, hl, C.frac_period]
    have hmod : (q : ℝ)*C.frac t = C.frac r + (v : ℝ) := by
      rw [← C.frac_mul]
      exact C.frac_mod (q*t)
    refine ⟨(h : ℤ)-(q : ℤ), Or.inr ⟨hs, ?_, ?_⟩, u,
      1 + (v : ℤ) - (l : ℤ), ?_⟩
    · rw [← hq]
      omega
    · exact sub_neg.mpr (by exact_mod_cast hh)
    · rw [C.frac_add, C.frac_add, C.frac_mul] at he
      simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast]
      linarith only [he, hL, hmod]

end SyracuseRotation

/-!
# Limits of the signed comparison lags

The signed multiple of the original shift has the positive convergent
error as its limiting phase. Working modulo an integer before passing to
the limit avoids any continuity assertion at a jump of the floor.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A periodic residue differs from the given normalized index by an integer. -/
theorem Cycle.residue_phase (C : Cycle) (a : ℕ) :
    C.frac a = C.frac (a%C.p) + (↑(a/C.p) : ℝ) := by
  have h : a%C.p+a/C.p*C.p = a := by
    rw [Nat.mul_comm (a/C.p), Nat.mod_add_div]
  have hh := congrArg C.frac h
  rw [C.frac_add, C.frac_mul, C.frac_period, mul_one] at hh
  exact hh.symm

/-- The sign convention for comparison lags gives the expected phase
up to an integer. -/
private theorem lag_phase (C : Cycle) (t q : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ l : ℤ, (s : ℝ) * ((q : ℝ)*C.frac t) - C.frac (C.lag t q s) = l := by
  have hm := C.residue_phase (q*t)
  rw [C.frac_mul] at hm
  rcases hs with rfl | rfl
  · refine ⟨↑(q*t/C.p), ?_⟩
    simp only [Int.cast_one, one_mul, Cycle.lag, if_true, Int.cast_natCast]
    linarith only [hm]
  · refine ⟨-↑(q*t/C.p)-1, ?_⟩
    have h : C.frac (C.p-(q*t)%C.p) + C.frac ((q*t)%C.p) = 1 := by
      rw [← C.frac_add, Nat.sub_add_cancel (Nat.mod_lt _ C.hp).le, C.frac_period]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_sub, neg_mul, one_mul,
      Cycle.lag, if_neg (by decide : (-1 : ℤ) ≠ 1), Int.cast_natCast]
    linarith only [hm, h]

namespace Family

variable {d : ℕ}

/-- Actual comparison lag for a fixed record in each of the rational laps. -/
def offset (f : Family d) (T : Returns f.α) (n i : ℕ) : ℕ :=
  (f.C i).lag (f.t i) (T.q n).toNat (T.s n)

/-- The normalized offset converges to the chosen positive record error. -/
theorem offset_limit (f : Family d) (T : Returns f.α) (n : ℕ) (hs : T.e n < 1) :
    Tendsto (fun i => (f.C i).frac (f.offset T n i)) along (nhds (T.e n)) := by
  have hbound (i : ℕ) : f.offset T n i ≤ (f.C i).p := by
    unfold offset Cycle.lag
    split
    · exact (Nat.mod_lt _ (f.C i).hp).le
    · exact Nat.sub_le _ _
  obtain ⟨x, ⟨hx, hx'⟩, hlim⟩ :=
    along_limit (fun i => (f.C i).frac (f.offset T n i)) 0 1
      (Eventually.of_forall fun i => ⟨(f.C i).frac_nonneg _,
        ((f.C i).frac_le.mpr (hbound i)).trans_eq (f.C i).frac_period⟩)
  have hm := (tendsto_const_nhds (x := (T.s n : ℝ))).mul
    ((tendsto_const_nhds (x := ((T.q n).toNat : ℝ))).mul f.htend)
  obtain ⟨l, hl⟩ := integer_limit (hm.sub hlim) (Eventually.of_forall fun i =>
    lag_phase (f.C i) (f.t i) (T.q n).toNat (T.s n) (T.hs n))
  have hq : ((T.q n).toNat : ℝ) = (T.q n : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (T.hq n).le]
  rw [hq] at hl
  have he : T.e n - x = (↑(l - T.s n * T.p n) : ℝ) := by
    push_cast
    have hsquare : (T.s n : ℝ)^2 = 1 := by
      rcases T.hs n with h | h <;> rw [h] <;> norm_num
    have heq : (T.s n : ℝ) * ((T.q n : ℝ)*f.α - T.p n) =
        (T.s n : ℝ) * ((T.s n : ℝ)*T.e n) :=
      congrArg (fun z : ℝ => (T.s n : ℝ)*z) (T.heq n)
    rw [← mul_assoc (T.s n : ℝ) (T.s n : ℝ), ← pow_two, hsquare, one_mul] at heq
    linarith only [heq, hl]
  have hlo : (-1 : ℤ) < l - T.s n * T.p n := by
    exact_mod_cast (show (-1 : ℝ) < (↑(l - T.s n * T.p n) : ℝ) by
      linarith only [he, T.he n, hx'])
  have hhi : l - T.s n * T.p n < (1 : ℤ) := by
    exact_mod_cast (show (↑(l - T.s n * T.p n) : ℝ) < 1 by
      linarith only [he, hs, hx])
  rw [show l - T.s n * T.p n = 0 by omega, Int.cast_zero] at he
  rwa [sub_eq_zero.mp he]

end Family
end SyracuseRotation

/-!
# Limiting sources of changed letters

At a fixed return, each changed letter arises from one of finitely
many label-index pairs. Passing to the chosen filter preserves the
pair and the integer lift. This also deals with candidate points at
the periodic cut.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Select a row in each lap where an eventual existence statement holds. -/
theorem select_rows (P : ℕ → ℕ → Prop) (h : ∀ᶠ i in along, ∃ z, P i z) :
    ∃ z : ℕ → ℕ, ∀ᶠ i in along, P i (z i) := by
  classical
  let z := fun i => if hi : ∃ j, P i j then Classical.choose hi else 0
  refine ⟨z, h.mono ?_⟩
  intro i hi
  simp only [z, dif_pos hi]
  exact Classical.choose_spec hi

/-- If the limit of an eventually integer sequence is finite, one
integer occurs throughout a set in the chosen filter. -/
theorem integer_tail {g : ℕ → ℝ} {x : ℝ} (hg : Tendsto g along (nhds x))
    (h : ∀ᶠ i in along, ∃ l : ℤ, g i = l) :
    ∃ l : ℤ, x = l ∧ ∀ᶠ i in along, g i = l := by
  obtain ⟨l, rfl⟩ := integer_limit hg h
  refine ⟨l, rfl, ?_⟩
  have hl := (tendsto_order.mp hg).1 ((l : ℝ)-1) (by linarith)
  have hu := (tendsto_order.mp hg).2 ((l : ℝ)+1) (by linarith)
  filter_upwards [h, hl, hu] with i hi hlo hhi
  obtain ⟨m, hm⟩ := hi
  rw [hm] at hlo hhi ⊢
  have h₁ : l-1 < m := by exact_mod_cast hlo
  have h₂ : m < l+1 := by exact_mod_cast hhi
  exact congrArg Int.cast (show m = l by omega)

namespace Family

variable {d : ℕ}

/-- The row at a given position has changed under the signed return lag. -/
def altered (f : Family d) (T : Returns f.α) (n i z : ℕ) : Prop :=
  (f.C i).e z ≠ (f.C i).e (z+f.offset T n i)

/-- Along the chosen filter a changed row has one persistent source
label, comparison index and integer lift. -/
theorem limit_source (f : Family d) (T : Returns f.α) (n : ℕ) (z : ℕ → ℕ) (x : ℝ)
    (hz : Tendsto (fun i => (f.C i).frac (z i)) along (nhds x))
    (hm : ∀ᶠ i in along, f.altered T n i (z i)) :
    ∃ u : Fin d, ∃ j l : ℤ, inBlock T n j ∧ x = f.β u - (j : ℝ)*f.α - l ∧
      ∀ᶠ i in along, (f.C i).frac (z i) =
        (f.C i).frac (f.b i u) - (j : ℝ)*(f.C i).frac (f.t i) - l := by
  let J := Finset.Icc (-T.q n) (T.q n)
  let E (i : ℕ) (u : Fin d) (j : ℤ) :=
    (f.C i).frac (f.b i u) - (j : ℝ)*(f.C i).frac (f.t i) - (f.C i).frac (z i)
  let P (i : ℕ) (w : Fin d × ↥J) := inBlock T n w.2 ∧ ∃ l : ℤ, E i w.1 w.2 = l
  have hw : ∀ᶠ i in along, ∃ w, P i w := by
    filter_upwards [hm] with i hi
    obtain ⟨j, hj, u, l, hl⟩ := f.lookup T n i (z i) hi
    have hj' : j ∈ J := by
      apply Finset.mem_Icc.mpr
      rcases hj with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
    refine ⟨⟨u, j, hj'⟩, hj, l, ?_⟩
    change E i u j = l
    unfold E
    linarith only [hl]
  obtain ⟨⟨u, j⟩, hpair⟩ := stable_choice P hw
  have ht : Tendsto (fun i => E i u j) along (nhds (f.β u - (j.val : ℝ)*f.α - x)) :=
    ((f.hpos u).sub ((tendsto_const_nhds (x := (j.val : ℝ))).mul f.htend)).sub hz
  obtain ⟨l, hl, he⟩ := integer_tail ht (hpair.mono (fun _ h => h.2))
  obtain ⟨_, hj, _⟩ := hpair.exists
  refine ⟨u, j, l, hj, ?_, ?_⟩
  · linarith only [hl]
  · filter_upwards [he] with i hi
    unfold E at hi
    linarith only [hi]

/-- An interval of rows that repeatedly contains a change has a
limiting candidate between the two endpoint limits. -/
theorem interval_source (f : Family d) (T : Returns f.α) (n : ℕ)
    (a b : ℕ → ℕ) (u v : ℝ)
    (ha : Tendsto (fun i => (f.C i).frac (a i)) along (nhds u))
    (hb : Tendsto (fun i => (f.C i).frac (b i)) along (nhds v))
    (hm : ∀ᶠ i in along, ∃ z, a i ≤ z ∧ z ≤ b i ∧ f.altered T n i z) :
    ∃ x : ℝ, u ≤ x ∧ x ≤ v ∧ ∃ r : Fin d, ∃ j l : ℤ, inBlock T n j ∧
      x = f.β r - (j : ℝ)*f.α - l := by
  obtain ⟨z, hz⟩ := select_rows _ hm
  have hle : ∀ᶠ i in along, (f.C i).frac (a i) ≤ (f.C i).frac (z i) ∧
      (f.C i).frac (z i) ≤ (f.C i).frac (b i) :=
    hz.mono fun i h => ⟨(f.C i).frac_le.mpr h.1, (f.C i).frac_le.mpr h.2.1⟩
  have hbound := (tendsto_order.mp hb).2 (v+1) (by linarith)
  obtain ⟨x, _, hx⟩ := along_limit (fun i => (f.C i).frac (z i)) 0 (v+1)
    ((hle.and hbound).mono fun i h =>
      ⟨(f.C i).frac_nonneg _, h.1.2.trans h.2.le⟩)
  obtain ⟨r, j, l, hj, he, _⟩ := f.limit_source T n z x hx (hz.mono fun _ h => h.2.2)
  exact ⟨x, le_of_tendsto_of_tendsto ha hx (hle.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hx hb (hle.mono fun _ h => h.2), r, j, l, hj, he⟩

end Family
end SyracuseRotation

/-!
# Large letters in predecessor blocks

For each fixed small normalized return, the terminal-block height bound
forces one of the letters before the reference cut to have positive
normalized size along the comparison.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A fixed natural numerator divided by the period tends to zero. -/
theorem Family.constant_frac {d : ℕ} (f : Family d) (m : ℕ) :
    Tendsto (fun i => (f.C i).frac m) along (nhds 0) :=
  (tendsto_natCast_atTop_atTop (R := ℝ).comp f.hp).const_div_atTop (m : ℝ)

/-- A small normalized lag with bounded differences has a large predecessor letter. -/
theorem Family.predecessor {d : ℕ} (f : Family d) (L : ℕ → ℕ) (D : ℕ)
    (θ : ℝ) (hθ : 0 < θ) (hs : θ < 1/1000)
    (hl : Tendsto (fun i => (f.C i).frac (L i)) along (nhds θ))
    (hd : ∀ᶠ i in along, (f.C i).d (L i) ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in along,
      ∃ z < (f.C i).p, (f.C i).p - L i ≤ z ∧ ε < (f.C i).frac ((f.C i).e z) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / θ)
  have hNθ : 1 < (N : ℝ) * (θ / 2) := by
    have h := (div_lt_iff₀ hθ).mp hN
    linarith only [h]
  let baseline (i : ℕ) : ℝ := (32 : ℝ) * ((f.C i).frac (f.C i).B + 5 *
      ((f.C i).frac (f.C i).B + 3 * (f.C i).frac (L i) + (N : ℝ) *
        ((f.C i).frac (f.C i).B + (f.C i).frac 1) + (f.C i).frac 2))
  have hbaseline : Tendsto baseline along (nhds ((480 : ℝ) * θ)) := by
    have h := (tendsto_const_nhds (x := (32 : ℝ))).mul
      (f.hB.add ((tendsto_const_nhds (x := (5 : ℝ))).mul
        (((f.hB.add ((tendsto_const_nhds (x := (3 : ℝ))).mul hl)).add
          ((tendsto_const_nhds (x := (N : ℝ))).mul (f.hB.add (f.constant_frac 1)))).add
          (f.constant_frac 2))))
    simpa only [baseline, zero_add, add_zero, mul_zero, ← mul_assoc,
      show (32 : ℝ) * 5 * 3 = 480 by norm_num] using h
  have hsmall := (tendsto_order.mp hbaseline).2 (1/2) (by linarith only [hs])
  have hlower := (tendsto_order.mp hl).1 (θ/2) (by linarith only [hθ])
  have hupper := (tendsto_order.mp hl).2 1 (by linarith only [hs])
  let coeff : ℝ := (160 : ℝ) * (N : ℝ) * (N : ℝ) * (D : ℝ)
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hplus : 0 < coeff+1 := by linarith only [hcoeff]
  let ε : ℝ := (1/2) / (coeff+1)
  have hε : 0 < ε := div_pos (by norm_num) hplus
  have hεcoeff : coeff * ε ≤ 1/2 := by
    have h : (coeff+1) * ε = 1/2 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (ne_of_gt hplus)
    calc
      coeff * ε ≤ (coeff+1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = 1/2 := h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hlower, hupper, hsmall, hd] with i hlo hhi hbase hD
  let C := f.C i
  have hLpos : 0 < L i := C.frac_lt.mp (by
    have h : 0 < C.frac (L i) := (show 0 < θ/2 by linarith only [hθ]).trans hlo
    simpa [Cycle.frac] using h)
  have hLlt : L i < C.p := C.frac_lt.mp (by
    rw [C.frac_period]
    exact hhi)
  have hNL : C.p ≤ N * L i := C.frac_le.mp (by
    rw [C.frac_period, C.frac_mul]
    exact hNθ.le.trans (mul_le_mul_of_nonneg_left hlo.le (Nat.cast_nonneg _)))
  obtain ⟨j, hj, hjMax⟩ := (Finset.range (L i)).exists_max_image
    (fun j => C.e (C.p - L i + j)) ⟨0, Finset.mem_range.mpr hLpos⟩
  let z := C.p - L i + j
  let M := C.e z
  have hz : z < C.p := by
    have hjlt := Finset.mem_range.mp hj
    dsimp only [z]
    omega
  refine ⟨z, hz, Nat.le_add_right _ _, ?_⟩
  change ε < C.frac M
  by_contra! hM
  have hterminal (k : ℕ) (hk : k < L i) : C.e (C.p - L i + k) ≤ M :=
    hjMax k (Finset.mem_range.mpr hk)
  have hlarge := f.hlarge i _ (C.block_cap (L i) N M hLpos hLlt.le hNL hterminal)
  change C.p ≤ _ at hlarge
  have hnorm := C.frac_le.mpr hlarge
  simp only [Cycle.frac_period, Cycle.frac_add, Cycle.frac_mul, Nat.cast_mul,
    Nat.cast_ofNat] at hnorm
  have hsum : 1 ≤ baseline i + (160 : ℝ) * (N : ℝ) * (N : ℝ) *
      (C.d (L i) : ℝ) * C.frac M := by
    dsimp only [baseline, C]
    dsimp only [C] at hnorm
    nlinarith only [hnorm]
  have hDreal : (C.d (L i) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hterm : (160 : ℝ) * (N : ℝ) * (N : ℝ) * (C.d (L i) : ℝ) * C.frac M ≤
      coeff * C.frac M := by
    dsimp only [coeff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDreal (by positivity)) (C.frac_nonneg _)
  have hMterm := (mul_le_mul_of_nonneg_left hM hcoeff).trans hεcoeff
  linarith only [hsum, hterm, hMterm, hbase]

end SyracuseRotation

/-!
# Integer cuts and empty comparison intervals

A compact interval that misses all limiting marked positions has
an exact matching block in almost every lap of the chosen filter.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

namespace Family

variable {d : ℕ}

/-- An arbitrary nonnegative real phase is realized as a limit of integer cuts. -/
theorem approximate_cut (f : Family d) (x : ℝ) (hx : 0 ≤ x) :
    ∃ a : ℕ → ℕ, Tendsto (fun i => (f.C i).frac (a i)) along (nhds x) := by
  let a := fun i => ⌊x * (f.C i).p⌋₊
  refine ⟨a, ?_⟩
  have hlow : Tendsto (fun i => x - (f.C i).frac 1) along (nhds x) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := x)).sub (f.constant_frac 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro i
    have hp : (0 : ℝ) < (f.C i).p := by exact_mod_cast (f.C i).hp
    apply sub_le_iff_le_add.mpr
    rw [← Cycle.frac_add]
    unfold Cycle.frac
    rw [le_div_iff₀ hp, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · intro i
    have hp : (0 : ℝ) < (f.C i).p := by exact_mod_cast (f.C i).hp
    apply (div_le_iff₀ hp).mpr
    exact Nat.floor_le (mul_nonneg hx hp.le)

/-- A positive record of size below one supplies a proper lag eventually. -/
theorem offset_proper (f : Family d) (T : Returns f.α) (n : ℕ) (hs : T.e n < 1) :
    ∀ᶠ i in along, 0 < f.offset T n i ∧ f.offset T n i < (f.C i).p := by
  have ht := tendsto_order.mp (f.offset_limit T n hs)
  filter_upwards [ht.1 0 (T.he n), ht.2 1 hs] with i hi hj
  refine ⟨(f.C i).frac_lt.mp ?_, (f.C i).frac_lt.mp ?_⟩
  · simpa only [Cycle.frac, Nat.cast_zero, zero_div] using hi
  · rwa [Cycle.frac_period]

/-- If the closed limiting interval contains no candidate then every
row in the approximating interval agrees with its comparison partner. -/
theorem same_between (f : Family d) (T : Returns f.α) (n : ℕ)
    (a b : ℕ → ℕ) (u v : ℝ)
    (ha : Tendsto (fun i => (f.C i).frac (a i)) along (nhds u))
    (hb : Tendsto (fun i => (f.C i).frac (b i)) along (nhds v))
    (hmiss : ∀ x : ℝ, u ≤ x → x ≤ v → ∀ r : Fin d, ∀ j l : ℤ, inBlock T n j →
      x = f.β r - (j : ℝ)*f.α - l → False) :
    ∀ᶠ i in along, ∀ z, a i ≤ z → z ≤ b i →
      (f.C i).e z = (f.C i).e (z+f.offset T n i) := by
  by_contra h
  have hh := Ultrafilter.eventually_not.mpr h
  have hm : ∀ᶠ i in along, ∃ z, a i ≤ z ∧ z ≤ b i ∧ f.altered T n i z := by
    filter_upwards [hh] with i hi
    push Not at hi
    exact hi
  obtain ⟨x, hx, hy, r, j, l, hj, he⟩ := f.interval_source T n a b u v ha hb hm
  exact hmiss x hx hy r j l hj he

end Family
end SyracuseRotation

/-!
# Forward height and matched rows

The forward orbit grows by at most three halves at each row. A matched
segment gives a dyadic divisor of the difference at its initial cut.
Combining these two facts bounds the length of the segment.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A positive exponent bounds the one-row increase by three halves. -/
theorem row_growth_sharp (C : Cycle) (i : ℕ) :
    2 * (C.X (i+1) + C.K) ≤ 3 * (C.X i + C.K) := by
  have he : (2 : ℕ)^1 ≤ 2^C.e i := Nat.pow_le_pow_right (by decide) (C.he i)
  rw [pow_one] at he
  have h := Nat.mul_le_mul_right (C.X (i+1)) he
  rw [C.row] at h
  omega

/-- The exact dyadic comparison for the ternary factor at exponent two hundred. -/
private theorem ternary_upper_power : (3 : ℕ)^200 ≤ 2^317 := by
  rw [show (317 : ℕ) = 200+117 by decide, pow_add]
  decide

/-- Bound the lifted height at a forward cut using integer powers. -/
theorem forward_power (C : Cycle) (i : ℕ) :
    (C.X i+C.K)^200 ≤ 2^(200*C.B+117*i) := by
  induction i with
  | zero =>
    calc
      _ ≤ ((2 : ℕ)^C.B)^200 := Nat.pow_le_pow_left C.hlow 200
      _ = _ := by
        rw [← pow_mul]
        congr 1
        omega
  | succ i ih =>
    have hstep := Nat.pow_le_pow_left (C.row_growth_sharp i) 200
    rw [mul_pow, mul_pow] at hstep
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ)^200)
    calc
      (2 : ℕ)^200 * (C.X (i+1)+C.K)^200 ≤ 3^200 * (C.X i+C.K)^200 := hstep
      _ ≤ 2^317 * 2^(200*C.B+117*i) := Nat.mul_le_mul ternary_upper_power ih
      _ = 2^200 * 2^(200*C.B+117*(i+1)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

/-- Subtraction transports the absolute difference across a matched row. -/
theorem matching_difference (C : Cycle) (a t : ℕ)
    (h : C.e a = C.e (a+t)) :
    2^C.e a * Nat.dist (C.X (a+1)) (C.X (a+1+t)) =
      3 * Nat.dist (C.X a) (C.X (a+t)) := by
  have hrow := C.row (a+t)
  rw [← h, show a+t+1 = a+1+t by omega] at hrow
  rw [← Nat.dist_mul_left, C.row, hrow, Nat.dist_add_add_right, Nat.dist_mul_left]

/-- Each matched row contributes a factor of two to the starting difference. -/
theorem matching_dvd (C : Cycle) (a t m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+t)) :
    (2 : ℕ)^m ∣ Nat.dist (C.X a) (C.X (a+t)) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have htail (i : ℕ) (hi : i < m) : C.e (a+1+i) = C.e (a+1+i+t) := by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega)
    have he : 2 ∣ (2 : ℕ)^C.e a := by
      simpa only [pow_one] using pow_dvd_pow (2 : ℕ) (C.he a)
    have hd : (2 : ℕ)^(m+1) ∣ 2^C.e a * Nat.dist (C.X (a+1)) (C.X (a+1+t)) := by
      rw [pow_succ']
      exact mul_dvd_mul he (ih (a+1) htail)
    have hs : C.e a = C.e (a+t) := by simpa only [Nat.add_zero] using h 0 (by omega)
    rw [C.matching_difference a t hs] at hd
    exact (((by decide : Nat.Coprime 2 3).pow_left (m+1)).dvd_mul_left).mp hd

/-- The larger starting height bounds the length of a matched segment at a proper lag. -/
theorem match_cap (C : Cycle) (a t m : ℕ) (ht : 0 < t) (hlt : t < C.p)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+t)) :
    200*m ≤ 200*C.B+117*(a+t) := by
  have hd := Nat.le_of_dvd (Nat.dist_pos_of_ne (C.hneq a t ht hlt)) (C.matching_dvd a t m h)
  obtain ⟨i, hi, hx⟩ : ∃ i ≤ a+t, (2 : ℕ)^m ≤ C.X i := by
    rcases le_total (C.X a) (C.X (a+t)) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at hd
      exact ⟨a+t, le_rfl, hd.trans (Nat.sub_le _ _)⟩
    · rw [Nat.dist_eq_sub_of_le_right hle] at hd
      exact ⟨a, Nat.le_add_right _ _, hd.trans (Nat.sub_le _ _)⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    (2 : ℕ)^(200*m) = (2^m)^200 := by rw [← pow_mul, Nat.mul_comm 200 m]
    _ ≤ (C.X i+C.K)^200 := Nat.pow_le_pow_left (hx.trans (Nat.le_add_right _ _)) 200
    _ ≤ 2^(200*C.B+117*i) := C.forward_power i
    _ ≤ 2^(200*C.B+117*(a+t)) := Nat.pow_le_pow_right (by decide) (by omega)

end SyracuseRotation.Cycle

/-!
# Disagreements near a large letter

Before the translation order is reached, distinct visited positions
contribute separately to the multiplicity of the initial letter.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- A sufficiently large letter has a forward disagreement within the given steps. -/
theorem Cycle.forward_exit (C : Cycle) (t z J : ℕ)
    (ho : J < C.order t)
    (hcost : 2*C.p + (J+1)*C.B < (J+1)*C.e z) :
    ∃ h : ℕ, h < J ∧ C.e (z+h*t) = C.e z ∧ C.e (z+h*t) ≠ C.e (z+h*t+t) := by
  by_contra! hstay
  have hsame (i : ℕ) (hi : i ≤ J) : C.e (z+i*t) = C.e z := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hin : i < J := by omega
      have he := ih hin.le
      rw [Nat.succ_mul, ← Nat.add_assoc, ← hstay i hin he]
      exact he
  let f (i : ℕ) := (z+i*t)%C.p
  let S := (Finset.range (J+1)).image f
  have hinj : Set.InjOn f (Finset.range (J+1)) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact C.translation_inj t z i j (by omega) (by omega) he
  have hcard : S.card = J+1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hs (a : ℕ) (ha : a ∈ S) : a < C.p := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mod_lt _ C.hp
  have he (a : ℕ) (ha : a ∈ S) : C.e z ≤ C.e a := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hi' := Finset.mem_range.mp hi
    dsimp only [f]
    rw [C.letter_mod, hsame i (by omega)]
  have hbound := C.multiplicity S (C.e z) hs he
  rw [hcard] at hbound
  exact (not_le_of_gt hcost) hbound

/-- A sufficiently large letter also has a disagreement within the reverse steps. -/
theorem Cycle.backward_exit (C : Cycle) (t z J : ℕ)
    (ht : t < C.p) (ho : J < C.order t)
    (hcost : 2*C.p + (J+1)*C.B < (J+1)*C.e z) :
    ∃ k : ℕ, 0 < k ∧ k ≤ J ∧
      C.e (z+k*(C.p-t)) ≠ C.e (z+k*(C.p-t)+t) := by
  have horder : C.order (C.p-t) = C.order t := by
    simp only [Cycle.order, Nat.gcd_self_sub_left ht.le]
  obtain ⟨h, hh, _, hne⟩ := C.forward_exit (C.p-t) z J (by rwa [horder]) hcost
  refine ⟨h+1, by omega, by omega, ?_⟩
  have hend : z+(h+1)*(C.p-t)+t = z+h*(C.p-t)+C.p := by
    rw [Nat.succ_mul]
    omega
  rw [hend, C.ep, Nat.succ_mul, ← Nat.add_assoc]
  exact hne.symm

end SyracuseRotation

/-!
# Anchored labels at the ends of a large-letter run

Bounded forward and backward displacements from a row tending to the
origin supply two distinct disagreement labels in the limit.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Each disagreement on the extended word has a label at its residue. -/
private theorem Family.label_at {d : ℕ} (f : Family d) (i w : ℕ)
    (hm : (f.C i).e w ≠ (f.C i).e (w+f.t i)) :
    ∃ u : Fin d, f.b i u = w%(f.C i).p := by
  let C := f.C i
  let t := f.t i
  have he : C.e (w%C.p+t) = C.e (w+t) := by
    rw [← C.letter_mod (w%C.p+t), ← C.letter_mod (w+t)]
    rw [Nat.add_mod (w%C.p) t, Nat.mod_mod, ← Nat.add_mod]
  apply f.hlist i _ (Nat.mod_lt _ C.hp)
  change C.e (w%C.p) ≠ C.e (w%C.p+t)
  rwa [C.letter_mod w, he]

/-- A persistent label at a fixed displacement has the corresponding limiting phase. -/
private theorem Family.incident_limit {d : ℕ} (f : Family d) (z t : ℕ → ℕ)
    (j : ℕ) (u : Fin d) (r : ℝ)
    (hz : Tendsto (fun i => (f.C i).frac (z i)) along (nhds 1))
    (ht : Tendsto (fun i => (f.C i).frac (t i)) along (nhds r))
    (hu : ∀ᶠ i in along, f.b i u = (z i+j*t i)%(f.C i).p) :
    ∃ l : ℤ, f.β u = (j : ℝ)*r + l := by
  have hlim := (hz.add ((tendsto_const_nhds (x := (j : ℝ))).mul ht)).sub (f.hpos u)
  have hint : ∀ᶠ i in along, ∃ a : ℤ,
      (f.C i).frac (z i) + (j : ℝ)*(f.C i).frac (t i) - (f.C i).frac (f.b i u) = a := by
    filter_upwards [hu] with i hi
    let C := f.C i
    refine ⟨((z i+j*t i)/C.p : ℕ), ?_⟩
    have he := C.residue_phase (z i+j*t i)
    rw [C.frac_add, C.frac_mul, ← hi] at he
    simp only [Int.cast_natCast]
    linarith only [he]
  obtain ⟨a, ha⟩ := integer_limit hlim hint
  refine ⟨1-a, ?_⟩
  rw [Int.cast_sub, Int.cast_one]
  linarith only [ha]

/-- A large letter near the origin yields a forward and a distinct backward anchored label. -/
theorem Family.incident {d : ℕ} (f : Family d) (z : ℕ → ℕ) (J : ℕ)
    (hz : Tendsto (fun i => (f.C i).frac (z i)) along (nhds 1))
    (ho : ∀ᶠ i in along, J < (f.C i).order (f.t i) ∧
      2*(f.C i).p+(J+1)*(f.C i).B < (J+1)*(f.C i).e (z i)) :
    ∃ u v : Fin d, u ≠ v ∧ ∃ h k : ℕ, 0 < k ∧ ∃ l m : ℤ,
      f.β u = (h : ℝ) * f.α + l ∧ f.β v = -(k : ℝ) * f.α + m := by
  obtain ⟨⟨u, h⟩, hu⟩ := stable_choice
    (fun i (a : Fin d × Fin (J+1)) => f.b i a.1 = (z i+a.2*f.t i)%(f.C i).p)
    (ho.mono fun i hi => by
      obtain ⟨h, hh, _, hm⟩ := (f.C i).forward_exit (f.t i) (z i) J hi.1 hi.2
      obtain ⟨u, hu⟩ := f.label_at i (z i+h*f.t i) hm
      exact ⟨⟨u, ⟨h, by omega⟩⟩, hu⟩)
  let t' (i : ℕ) := (f.C i).p-f.t i
  obtain ⟨⟨v, k⟩, hv⟩ := stable_choice
    (fun i (a : Fin d × Fin (J+1)) => 0 < (a.2 : ℕ) ∧
      f.b i a.1 = (z i+a.2*t' i)%(f.C i).p)
    (ho.mono fun i hi => by
      obtain ⟨k, hk, hJ, hm⟩ := (f.C i).backward_exit (f.t i) (z i) J (f.ht i).2 hi.1 hi.2
      obtain ⟨v, hv⟩ := f.label_at i (z i+k*t' i) hm
      exact ⟨⟨v, ⟨k, by omega⟩⟩, hk, hv⟩)
  have hk : 0 < (k : ℕ) := by
    obtain ⟨_, hi⟩ := hv.exists
    exact hi.1
  have ht' : Tendsto (fun i => (f.C i).frac (t' i)) along (nhds (1-f.α)) := by
    have he (i : ℕ) : (f.C i).frac (t' i) = 1-(f.C i).frac (f.t i) := by
      let C := f.C i
      have hsum : C.frac (t' i) + C.frac (f.t i) = 1 := by
        rw [← C.frac_add, show t' i+f.t i = C.p from Nat.sub_add_cancel (f.ht i).2.le,
          C.frac_period]
      linarith only [hsum]
    simpa only [he] using (tendsto_const_nhds (x := (1 : ℝ))).sub f.htend
  obtain ⟨l, hl⟩ := f.incident_limit z f.t h u f.α hz f.htend hu
  obtain ⟨m, hm⟩ := f.incident_limit z t' k v (1-f.α) hz ht' (hv.mono fun _ hi => hi.2)
  have huv : u ≠ v := by
    intro he
    rw [he] at hl
    have hnonzero : ((h : ℕ) : ℤ) + ((k : ℕ) : ℤ) ≠ 0 := by omega
    apply f.irrational_shift _ (((k : ℕ) : ℤ)+m-l) hnonzero
    push_cast
    linarith only [hl, hm]
  refine ⟨u, v, huv, h, k, hk, l, ((k : ℕ) : ℤ)+m, hl, ?_⟩
  push_cast
  linarith only [hm]

end SyracuseRotation

/-!
# Uniform lower bounds for large letters

A positive normalized letter has an outgoing disagreement at a bounded
number of steps. The finitely many limiting disagreement weights then
give a common lower bound for every such letter.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A fixed positive normalized height eventually pays for a bounded exit. -/
theorem Family.heavy_cost {d : ℕ} (f : Family d) (ε : ℝ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ᶠ i in along, J < (f.C i).order (f.t i) ∧
      ∀ z : ℕ, ε ≤ (f.C i).frac ((f.C i).e z) →
        2*(f.C i).p + (J+1)*(f.C i).B < (J+1)*(f.C i).e z := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 / ε)
  let K : ℝ := ((J+1 : ℕ) : ℝ)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hcast : (J : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast Nat.le_succ J
  have hlarge : 2 < K * ε := (div_lt_iff₀ he).mp (hJ.trans_le hcast)
  have hmargin : 0 < (K*ε-2) / K := div_pos (sub_pos.mpr hlarge) hK
  have hsmall := (tendsto_order.mp f.hB).2 _ hmargin
  have horder := f.horder.eventually (eventually_gt_atTop J)
  refine ⟨J, ?_⟩
  filter_upwards [horder, hsmall] with i hi hs
  refine ⟨hi, ?_⟩
  intro z hz
  let C := f.C i
  apply C.frac_lt.mp
  rw [C.frac_add, C.frac_mul, C.frac_period, C.frac_mul, C.frac_mul]
  change 2*1 + K*C.frac C.B < K*C.frac (C.e z)
  have hm := (lt_div_iff₀ hK).mp hs
  rw [mul_comm _ K] at hm
  have hleft : 2*1 + K*C.frac C.B < K*ε := by linarith only [hm]
  exact hleft.trans_le (mul_le_mul_of_nonneg_left hz hK.le)

/-- A finite family of weights has a common positive bound below its positive entries. -/
private theorem positive_weight_floor {d : ℕ} (w : Fin d → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ j, 0 < w j → η < w j := by
  classical
  let S : Finset ℝ := insert 1 ((Finset.univ.filter (fun j => 0 < w j)).image w)
  have hs : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hmin : 0 < S.min' hs := by
    have hm := S.min'_mem hs
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact (Finset.mem_filter.mp hj).2
  refine ⟨S.min' hs / 2, by positivity, ?_⟩
  intro j hj
  have hjS : w j ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
  exact (half_lt_self hmin).trans_le (S.min'_le _ hjS)

/-- Every letter with positive normalized size eventually exceeds a common lower bound. -/
theorem Family.uniform_weight {d : ℕ} (f : Family d) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in along,
      ∀ z : ℕ, ε ≤ (f.C i).frac ((f.C i).e z) → η ≤ (f.C i).frac ((f.C i).e z) := by
  obtain ⟨η, hη, hfloor⟩ := positive_weight_floor f.w
  refine ⟨η, hη, ?_⟩
  intro ε he
  obtain ⟨J, hJ⟩ := f.heavy_cost ε he
  have hlabels : ∀ᶠ i in along, ∀ j : Fin d, ε ≤ (f.C i).frac ((f.C i).e (f.b i j)) →
      η ≤ (f.C i).frac ((f.C i).e (f.b i j)) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hw : 0 < f.w j
    · filter_upwards [(tendsto_order.mp (f.hmass j)).1 η (hfloor j hw)] with i hi
      exact fun _ => hi.le
    · have hw' : f.w j < ε := (le_of_not_gt hw).trans_lt he
      filter_upwards [(tendsto_order.mp (f.hmass j)).2 ε hw'] with i hi
      exact fun hz => (not_le_of_gt hi hz).elim
  filter_upwards [hJ, hlabels] with i hi hli
  intro z hz
  let C := f.C i
  let t := f.t i
  obtain ⟨h, _, hsame, hne⟩ := C.forward_exit t z J hi.1 (hi.2 z hz)
  let a := z+h*t
  let r := a % C.p
  have hre : C.e r = C.e a := C.letter_mod _
  have hnext : C.e (r+t) = C.e (a+t) := by
    rw [← C.letter_mod (r+t), ← C.letter_mod (a+t)]
    dsimp only [r]
    rw [Nat.mod_add_mod]
  obtain ⟨j, hj⟩ := f.hlist i r (Nat.mod_lt _ C.hp) (by
    change C.e r ≠ C.e (r+t)
    rw [hre, hnext]
    exact hne)
  have hjw : C.e (f.b i j) = C.e z := by
    rw [hj, hre]
    exact hsame
  have hw := hli j
  change ε ≤ C.frac (C.e (f.b i j)) → η ≤ C.frac (C.e (f.b i j)) at hw
  rw [hjw] at hw
  exact hw hz

end SyracuseRotation

/-!
# Capturing large letters near the reference cut

The last position above the common weight bound lies in every fixed
sufficiently small predecessor block along the comparison.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Uniformly large letters can be chosen with normalized position approaching one. -/
theorem Family.heavy_row {d : ℕ} (f : Family d) (T : Returns f.α) :
    ∃ (η : ℝ) (z : ℕ → ℕ), 0 < η ∧
      (∀ᶠ i in along, z i < (f.C i).p ∧ η ≤ (f.C i).frac ((f.C i).e (z i))) ∧
      Tendsto (fun i => (f.C i).frac (z i)) along (nhds 1) := by
  classical
  obtain ⟨η, hη, huniform⟩ := f.uniform_weight
  let S (i : ℕ) := (Finset.range (f.C i).p).filter
    (fun z => η ≤ (f.C i).frac ((f.C i).e z))
  let z (i : ℕ) := if h : (S i).Nonempty then (S i).max' h else 0
  have hnear (u : ℝ) (hu : u < 1) :
      ∀ᶠ i in along, z i < (f.C i).p ∧ η ≤ (f.C i).frac ((f.C i).e (z i)) ∧
        u < (f.C i).frac (z i) := by
    let δ := min (1/1000 : ℝ) (1-u)
    have hδ : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hu)
    obtain ⟨n, hn⟩ := ((tendsto_order.mp T.hzero).2 δ hδ).exists
    have hn₁ : T.e n < 1/1000 := hn.trans_le (min_le_left _ _)
    have hn₂ : T.e n < 1-u := hn.trans_le (min_le_right _ _)
    have hlim := f.offset_limit T n (by linarith only [hn₁])
    have hsmall := (tendsto_order.mp hlim).2 (1-u) hn₂
    have hcount : ∀ᶠ i in along, (f.C i).d (f.offset T n i) ≤ (T.q n).toNat*d :=
      Eventually.of_forall fun i =>
        ((f.C i).lag_count (f.t i) (T.q n).toNat (T.s n)).trans
          (Nat.mul_le_mul_left _ (f.hcount i))
    obtain ⟨ε, hε, hpre⟩ := f.predecessor (f.offset T n) ((T.q n).toNat*d)
      (T.e n) (T.he n) hn₁ hlim hcount
    filter_upwards [hpre, hsmall, huniform ε hε] with i hpre_i hsmall_i hweight
    obtain ⟨a, ha, hlo, hmass⟩ := hpre_i
    have haS : a ∈ S i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hweight a hmass.le⟩
    have hs : (S i).Nonempty := ⟨a, haS⟩
    have hzS : z i ∈ S i := by
      dsimp only [z]
      rw [dif_pos hs]
      exact (S i).max'_mem hs
    have haz : a ≤ z i := by
      dsimp only [z]
      rw [dif_pos hs]
      exact (S i).le_max' _ haS
    obtain ⟨hz, hmassz⟩ := Finset.mem_filter.mp hzS
    refine ⟨Finset.mem_range.mp hz, hmassz, ?_⟩
    have hcover : (f.C i).p ≤ z i + f.offset T n i := by omega
    have hnorm := (f.C i).frac_le.mpr hcover
    rw [(f.C i).frac_period, (f.C i).frac_add] at hnorm
    linarith only [hnorm, hsmall_i]
  have hrows : ∀ᶠ i in along, z i < (f.C i).p ∧ η ≤ (f.C i).frac ((f.C i).e (z i)) :=
    (hnear 0 zero_lt_one).mono fun _ h => ⟨h.1, h.2.1⟩
  refine ⟨η, z, hη, hrows, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro u hu
    exact (hnear u hu).mono fun _ h => h.2.2
  · intro u hu
    filter_upwards [hrows] with i hi
    have hfrac := (f.C i).frac_lt.mpr hi.1
    rw [(f.C i).frac_period] at hfrac
    exact hfrac.trans hu

end SyracuseRotation

/-!
# Reduction to two free phases

Anchored phases eventually leave no interior marks. If at most two
labels remain, the gaps then form a chain of the excluded two-phase
type. Finite complements supply the required two-label covers.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Anchored phases and a two-label cover cannot supply all the late gaps. -/
theorem Family.two_free_impossible {d : ℕ} (f : Family d) (T : Returns f.α)
    (hg : ∀ᶠ n in Filter.atTop, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ T.r n →
      (∀ i z, visible T n (f.β i) z → u < z → z < v → False) →
      v+1 ≤ rate * (u+1))
    (cover : Fin 2 → Fin d) (hs : ∀ i, anchored f.α (f.β i) ∨ ∃ j, cover j = i) : False := by
  classical
  have hlate : ∀ᶠ n in Filter.atTop, ∀ i, anchored f.α (f.β i) →
      ∀ z, ¬ visible T n (f.β i) z := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : anchored f.α (f.β i)
    · obtain ⟨h, l, hβ⟩ := hi
      exact (no_anchor T f.irrational_shift (f.β i) h l hβ).mono (fun _ hn _ => hn)
    · exact Filter.Eventually.of_forall (fun _ hb => (hi hb).elim)
  apply two_phase_clash T (fun j => f.β (cover j))
  filter_upwards [hg, hlate] with n hn hanchor
  intro u v hu huv hv hempty
  apply hn u v hu huv hv
  intro i z hz huz hzv
  rcases hs i with hi | ⟨j, rfl⟩
  · exact hanchor i hi z hz
  · exact hempty j z hz huz hzv

/-- A finite complement is covered by any sufficiently large number of slots. -/
theorem cover_complement {d r : ℕ} (a : Fin d) (s : Finset (Fin d))
    (hcard : (sᶜ).card ≤ r) :
    ∃ cover : Fin r → Fin d, ∀ i, i ∉ s → ∃ j, cover j = i := by
  let e := (sᶜ : Finset (Fin d)).equivFin
  let cover (j : Fin r) : Fin d :=
    if hj : (j : ℕ) < (sᶜ).card then (e.symm ⟨j, hj⟩ : Fin d) else a
  refine ⟨cover, ?_⟩
  intro i hi
  let x : (sᶜ : Finset (Fin d)) := ⟨i, Finset.mem_compl.mpr hi⟩
  let j := e x
  refine ⟨⟨j, j.isLt.trans_le hcard⟩, ?_⟩
  dsimp only [cover]
  rw [dif_pos j.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply x)

/-- At most two labels remain after excluding two distinct labels from four. -/
theorem two_cover {d : ℕ} (hd : d ≤ 4) (a b : Fin d) (hne : a ≠ b) :
    ∃ cover : Fin 2 → Fin d, ∀ i, i = a ∨ i = b ∨ ∃ j, cover j = i := by
  let s : Finset (Fin d) := {a, b}
  have ha : a ∉ ({b} : Finset (Fin d)) := by simpa using hne
  have hs : s.card = 2 := by simp [s, Finset.card_insert_of_notMem ha]
  have hc : (sᶜ).card ≤ 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
    omega
  obtain ⟨cover, hcover⟩ := cover_complement a s hc
  refine ⟨cover, ?_⟩
  intro i
  by_cases hi : i ∈ s
  · have h : i = a ∨ i = b := by simpa [s] using hi
    exact h.imp_right Or.inl
  · exact Or.inr (Or.inr (hcover i hi))

/-- At most two labels remain after excluding three distinct labels from five. -/
theorem three_cover {d : ℕ} (hd : d ≤ 5) (a b c : Fin d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ cover : Fin 2 → Fin d, ∀ i, i = a ∨ i = b ∨ i = c ∨ ∃ j, cover j = i := by
  let s : Finset (Fin d) := {a, b, c}
  have ha : a ∉ ({b, c} : Finset (Fin d)) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset (Fin d)) := by simpa using hbc
  have hs : s.card = 3 := by
    simp [s, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]
  have hc : (sᶜ).card ≤ 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
    omega
  obtain ⟨cover, hcover⟩ := cover_complement a s hc
  refine ⟨cover, ?_⟩
  intro i
  by_cases hi : i ∈ s
  · have h : i = a ∨ i = b ∨ i = c := by simpa [s] using hi
    exact h.imp_right (fun h' => h'.imp_right Or.inl)
  · exact Or.inr (Or.inr (Or.inr (hcover i hi)))

end SyracuseRotation

/-!
# Compactness for feasible comparisons

A sequence with increasing order and decreasing relative height has a
common collection of limits for the shift and the labeled disagreements.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Enumerate the changed sources in one lap and pad any spare labels with zero. -/
private theorem Cycle.number_labels (C : Cycle) (t d : ℕ) (h : C.d t ≤ d) :
    ∃ b : Fin d → ℕ, (∀ j, b j < C.p) ∧
      ∀ z, z < C.p → C.e z ≠ C.e (z+t) → ∃ j, b j = z := by
  let s := C.changes t
  let b (i : Fin d) := if hi : (i : ℕ) < s.card
    then s.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  refine ⟨b, ?_, ?_⟩
  · intro j
    dsimp only [b]
    split
    · have hm := s.orderEmbOfFin_mem rfl ⟨j, by assumption⟩
      exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    · exact C.hp
  · intro z hz hne
    have hs : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hne⟩
    have hr : z ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hs
    obtain ⟨j, hj⟩ := hr
    have hcard : s.card ≤ d := h
    refine ⟨⟨j, j.isLt.trans_le hcard⟩, ?_⟩
    simpa [b, j.isLt] using hj

/-- When the reference height is at most one period in bits, all scaled letters are at most three. -/
private theorem Cycle.lap_letter_bound (C : Cycle) (hB : C.B ≤ C.p) (z : ℕ) (hz : z < C.p) :
    C.e z ≤ 3*C.p := by
  have hg := C.state_growth 0 z
  simp only [zero_add] at hg
  have hh : C.X z+C.K ≤ 2^(C.B+z) := by
    calc
      _ ≤ 2^z * (C.X 0+C.K) := hg
      _ ≤ 2^z * 2^C.B := Nat.mul_le_mul_left _ C.hlow
      _ = _ := by rw [pow_add, Nat.mul_comm]
  have hletter := C.letter_cap z (C.B+z) hh
  have hp := C.hp
  omega

/-- Reciprocal decay controls the normalized height along the free ultrafilter. -/
private theorem height_limit (C : ℕ → Cycle)
    (h : ∀ i : ℕ, (i+1)*(C i).B ≤ (C i).p) :
    Tendsto (fun i => (C i).frac (C i).B) along (nhds 0) := by
  have hs : Tendsto (fun i : ℕ => i+1) along atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) along_le
  have hinv : Tendsto (fun i : ℕ => (((i+1 : ℕ) : ℝ))⁻¹) along (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hs)
  refine squeeze_zero (fun i => (C i).frac_nonneg _) (fun i => ?_) hinv
  have hp : (0 : ℝ) < (C i).p := by exact_mod_cast (C i).hp
  have hn : (0 : ℝ) < ((i+1 : ℕ) : ℝ) := by positivity
  change ((C i).B : ℝ) / (C i).p ≤ (((i+1 : ℕ) : ℝ))⁻¹
  rw [← one_div, div_le_div_iff₀ hp hn]
  have hb : (((i+1 : ℕ) : ℝ)) * ((C i).B : ℝ) ≤ ((C i).p : ℝ) := by exact_mod_cast h i
  simpa only [mul_comm, one_mul, mul_one] using hb

/-- Feasible laps with arbitrarily large orders and small relative heights produce a limiting family. -/
theorem family_of_laps (d : ℕ) (hd : 0 < d) (h5 : d ≤ 5)
    (hlaps : ∀ n : ℕ, ∃ (C : Cycle) (t : ℕ),
      C.feasible t d ∧ n < C.order t ∧ (n+1)*C.B ≤ C.p) : Nonempty (Family d) := by
  choose C t h using hlaps
  have hf (i : ℕ) : (C i).feasible (t i) d := (h i).1
  have ho (i : ℕ) : i < (C i).order (t i) := (h i).2.1
  have hcost (i : ℕ) : (i+1)*(C i).B ≤ (C i).p := (h i).2.2
  have hbudget (i : ℕ) : (C i).B ≤ (C i).p := by
    calc
      (C i).B = 1*(C i).B := by rw [one_mul]
      _ ≤ (i+1)*(C i).B := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := hcost i
  have hord : Tendsto (fun i => (C i).order (t i)) along atTop :=
    tendsto_atTop_mono (fun i => (ho i).le) along_le
  have hperiod : Tendsto (fun i => (C i).p) along atTop :=
    tendsto_atTop_mono (fun i => Nat.div_le_self _ _) hord
  have ht (i : ℕ) : 0 < t i ∧ t i < (C i).p := (hf i).2.1
  have hcount (i : ℕ) : (C i).d (t i) ≤ d := (hf i).2.2.1
  choose b hb using fun i => (C i).number_labels (t i) d (hcount i)
  obtain ⟨α, _, hα⟩ := along_limit (fun i => (C i).frac (t i)) 0 1
    (Eventually.of_forall fun i => ⟨(C i).frac_nonneg _,
      ((C i).frac_le.mpr (ht i).2.le).trans_eq (C i).frac_period⟩)
  have hpos (j : Fin d) :
      ∃ β : ℝ, Tendsto (fun i => (C i).frac (b i j)) along (nhds β) := by
    obtain ⟨β, _, hβ⟩ := along_limit (fun i => (C i).frac (b i j)) 0 1
      (Eventually.of_forall fun i => ⟨(C i).frac_nonneg _,
        ((C i).frac_le.mpr ((hb i).1 j).le).trans_eq (C i).frac_period⟩)
    exact ⟨β, hβ⟩
  have hmass (j : Fin d) :
      ∃ w : ℝ, Tendsto (fun i => (C i).frac ((C i).e (b i j))) along (nhds w) := by
    have hw (i : ℕ) : (C i).frac ((C i).e (b i j)) ≤ 2+(d : ℝ) := by
      have hupper := (C i).frac_le.mpr
        ((C i).lap_letter_bound (hbudget i) (b i j) ((hb i).1 j))
      rw [(C i).frac_mul, (C i).frac_period, mul_one] at hupper
      have hin : (1 : ℝ) ≤ d := by exact_mod_cast hd
      norm_num at hupper
      linarith only [hupper, hin]
    obtain ⟨w, _, hwm⟩ := along_limit (fun i => (C i).frac ((C i).e (b i j))) 0 (2+d)
      (Eventually.of_forall fun i => ⟨(C i).frac_nonneg _, hw i⟩)
    exact ⟨w, hwm⟩
  choose β hβ using hpos
  choose w hw using hmass
  exact ⟨{
    C := C
    t := t
    b := b
    α := α
    β := β
    w := w
    hd := h5
    hp := hperiod
    hB := height_limit C hcost
    hmin := fun i => (hf i).1
    ht := ht
    hcount := hcount
    hlist := fun i => (hb i).2
    hb := fun i => (hb i).1
    horder := hord
    hlag := fun i => (hf i).2.2.2.1
    hlarge := fun i => (hf i).2.2.2.2
    htend := hα
    hpos := hβ
    hmass := hw }⟩

end SyracuseRotation

/-!
# Forward gaps in a limiting rotation

Normalize the dyadic divisor bound on each lap, then let a slightly
smaller closed interval approach a candidate-free open interval.
-/

set_option autoImplicit false

namespace SyracuseRotation.Family

open Filter

variable {d : ℕ}

/-- Matched rows between two limiting cuts give the rescaled gap estimate. -/
private theorem gap_bound (f : Family d) (T : Returns f.α) (n : ℕ) (hs : T.e n < 1)
    (a b : ℕ → ℕ) (u v : ℝ)
    (ha : Tendsto (fun i => (f.C i).frac (a i)) along (nhds (u*T.e n)))
    (hb : Tendsto (fun i => (f.C i).frac (b i)) along (nhds (v*T.e n)))
    (hm : ∀ᶠ i in along, ∀ z, a i ≤ z → z ≤ b i →
      (f.C i).e z = (f.C i).e (z+f.offset T n i)) :
    v+1 ≤ rate * (u+1) := by
  have ht := f.offset_limit T n hs
  have h₁ := (tendsto_const_nhds (x := (200 : ℝ))).mul hb
  have h₂ := ((tendsto_const_nhds (x := (200 : ℝ))).mul (ha.add f.hB)).add
    ((tendsto_const_nhds (x := (117 : ℝ))).mul (ha.add ht))
  have h : 200*(v*T.e n) ≤ 200*(u*T.e n+0) + 117*(u*T.e n+T.e n) := by
    apply le_of_tendsto_of_tendsto h₁ h₂
    filter_upwards [hm, f.offset_proper T n hs] with i hi ho
    let C := f.C i
    have hc := C.match_cap (a i) (f.offset T n i) (b i-a i) ho.1 ho.2
      (fun j hj => hi (a i+j) (by omega) (by omega))
    have hnat : 200*b i ≤ 200*(a i+C.B)+117*(a i+f.offset T n i) := by omega
    have hn := C.frac_le.mpr hnat
    simp only [Cycle.frac_add, Cycle.frac_mul, Nat.cast_ofNat] at hn
    exact hn
  apply (mul_le_mul_iff_left₀ (T.he n)).mp
  unfold rate
  linarith only [h]

/-- Every open interval without a visible phase obeys the forward growth rule. -/
theorem ordinary_gap (f : Family d) (T : Returns f.α) :
    ∀ᶠ n in Filter.atTop, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ T.r n →
      (∀ i z, visible T n (f.β i) z → u < z → z < v → False) →
      v+1 ≤ rate * (u+1) := by
  filter_upwards [(tendsto_order.mp T.hzero).2 1 zero_lt_one] with n hs
  intro u v hu huv hv hmiss
  by_contra! hbad
  let ε := (v+1-rate*(u+1))/10
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  have huv' : u+ε < v-ε := by
    unfold ε rate
    unfold rate at hbad
    linarith only [hu, hbad]
  obtain ⟨a, ha⟩ := f.approximate_cut ((u+ε)*T.e n) (by have := T.he n; positivity)
  obtain ⟨b, hb⟩ := f.approximate_cut ((v-ε)*T.e n)
    (mul_nonneg (by linarith only [hu, he, huv']) (T.he n).le)
  have hm := f.same_between T n a b _ _ ha hb (by
    intro x hx hy i j l hj heq
    have h₁ := (le_div_iff₀ (T.he n)).mpr hx
    have h₂ := (div_le_iff₀ (T.he n)).mpr hy
    exact hmiss i (x/T.e n) ⟨by linarith only [hu, h₁, he],
      by linarith only [hv, h₂, he], j, l, hj, by rw [div_mul_cancel₀ _ (T.he n).ne', heq]⟩
      (by linarith only [h₁, he]) (by linarith only [h₂, he]))
  have h := f.gap_bound T n hs a b (u+ε) (v-ε) ha hb hm
  unfold ε at h
  unfold rate at h hbad
  linarith only [h, hbad]

end SyracuseRotation.Family

/-!
# Bounded order or large height with at most four changes

At a vanishing return a large letter near the minimum supplies two
different anchored phases. Every remaining disagreement must then be
one of at most two labels, which contradicts the forward gap rule.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A large row with both of its incident phases, common to all return scales. -/
structure Boundary {d : ℕ} (f : Family d) where
  /-- Lower bound on the normalized letter. -/
  η : ℝ
  /-- Index of that letter. -/
  z : ℕ → ℕ
  /-- Its weight is positive in the limit. -/
  hη : 0 < η
  /-- A large letter chosen in the first lap. -/
  heavy : ∀ᶠ i in along, z i < (f.C i).p ∧ η ≤ (f.C i).frac ((f.C i).e (z i))
  /-- The position approaches the end of the lap. -/
  hz : Tendsto (fun i => (f.C i).frac (z i)) along (nhds 1)
  /-- The forward incident label. -/
  a : Fin d
  /-- The backward incident label. -/
  b : Fin d
  /-- The labels are distinct. -/
  hab : a ≠ b
  /-- Number of steps to the forward label. -/
  h : ℕ
  /-- Number of steps back to the backward label. -/
  k : ℕ
  /-- A backward step is necessary. -/
  hk : 0 < k
  /-- Integer lift at the forward label. -/
  l : ℤ
  /-- Integer lift at the backward label. -/
  m : ℤ
  /-- Forward phase identity. -/
  ha : f.β a = (h : ℝ)*f.α+l
  /-- Backward phase identity. -/
  hb : f.β b = -(k : ℝ)*f.α+m

variable {d : ℕ} {f : Family d}

/-- Every family admits a large row and two incident labels. -/
theorem Family.boundary (f : Family d) (T : Returns f.α) : Nonempty (Boundary f) := by
  obtain ⟨η, z, he, hw, hz⟩ := f.heavy_row T
  obtain ⟨J, hJ⟩ := f.heavy_cost η he
  obtain ⟨a, b, hab, h, k, hk, l, m, ha, hb⟩ := f.incident z J hz (by
    filter_upwards [hJ, hw] with i hi hi'
    exact ⟨hi.1, hi.2 _ hi'.2⟩)
  exact ⟨⟨η, z, he, hw, hz, a, b, hab, h, k, hk, l, m, ha, hb⟩⟩

/-- The forward incident label is anchored. -/
theorem Boundary.left (W : Boundary f) : anchored f.α (f.β W.a) :=
  ⟨W.h, W.l, by simpa only [Int.cast_natCast] using W.ha⟩

/-- The backward incident label is anchored. -/
theorem Boundary.right (W : Boundary f) : anchored f.α (f.β W.b) :=
  ⟨-(W.k : ℤ), W.m, by simpa only [Int.cast_neg, Int.cast_natCast] using W.hb⟩

/-- A third anchored label would leave at most two free labels. -/
theorem Boundary.exhaust (W : Boundary f) (T : Returns f.α) (i : Fin d)
    (hi : anchored f.α (f.β i)) : i = W.a ∨ i = W.b := by
  by_contra! h
  obtain ⟨c, hc⟩ := three_cover f.hd W.a W.b i W.hab h.1.symm h.2.symm
  apply f.two_free_impossible T (f.ordinary_gap T) c
  intro j
  rcases hc j with rfl | rfl | rfl | hj
  · exact Or.inl W.left
  · exact Or.inl W.right
  · exact Or.inl hi
  · exact Or.inr hj

/-- No family with at most four labels has both diverging order and negligible height. -/
theorem no_four_family (f : Family d) (hd : d ≤ 4) : False := by
  obtain ⟨T⟩ := exists_returns f.α f.interior.1 f.interior.2 f.irrational_shift
  obtain ⟨W⟩ := f.boundary T
  obtain ⟨c, hc⟩ := two_cover hd W.a W.b W.hab
  apply f.two_free_impossible T (f.ordinary_gap T) c
  intro i
  rcases hc i with rfl | rfl | hi
  · exact Or.inl W.left
  · exact Or.inl W.right
  · exact Or.inr hi

/-- A single universal bound controls the order or the relative height. -/
theorem order_or_cost (d : ℕ) (hd : 0 < d) (hd4 : d ≤ 4) :
    ∃ N : ℕ, ∀ (C : Cycle) (t : ℕ), C.feasible t d →
      N < C.order t → C.p < (N+1)*C.B := by
  by_contra! h
  obtain ⟨F⟩ := family_of_laps d hd (by omega) h
  exact no_four_family F hd4

end SyracuseRotation

/-!
# The input to the three-place argument

The first proposition states the general p-adic subspace theorem in
the same form as Prove2Me. The second is its required arithmetic
consequence for positive integer triples.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Integer-vector formulation with real and p-adic algebraic forms. -/
def subspace : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
          (∏ p : {p : ℕ // p ∈ S},
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V

/-- The product constraint on separated triples at the primes two and three. -/
def triple_estimate : Prop :=
  ∀ m : ℕ, 0 < m → ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U a b k : ℕ,
    0 < X → Q*X < Y → Q*Y < U → U = 2^k * X →
    2^a ∣ Y-X → 3^b ∣ U-Y → (2^a * 3^b)^m ≤ (X^2 * Y)^m * U

end SyracuseSparse

/-!
# Escaping a finite cover by proper rational subspaces

For a nonzero linear relation, the term with the last nonzero coefficient
dominates when consecutive coordinates grow by a sufficiently large factor.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- A proper subspace is annihilated by a nonzero functional on its quotient. -/
private theorem annihilating_functional (V : Submodule ℚ (Fin 3 → ℚ)) (hV : V ≠ ⊤) :
    ∃ f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ, f ≠ 0 ∧ ∀ x ∈ V, f x = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℚ, x ∉ V := by
    by_contra! hall
    apply hV
    ext x
    simp [hall]
  have hq : V.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero V).mp h)
  obtain ⟨g, hg⟩ : ∃ g : ((Fin 3 → ℚ) ⧸ V) →ₗ[ℚ] ℚ, g (V.mkQ x) = 1 := by
    exact Module.Projective.exists_dual_eq_one ℚ hq
  refine ⟨g.comp V.mkQ, ?_, ?_⟩
  · intro hf
    have h := congrArg (fun l : (Fin 3 → ℚ) →ₗ[ℚ] ℚ => l x) hf
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hg] at h
    norm_num at h
  · intro y hy
    have hyq : V.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
    simp only [LinearMap.comp_apply, hyq, map_zero]

/-- Multiples of a positive rational eventually exceed any fixed rational. -/
private theorem coefficient_threshold (s v : ℚ) (hv : v ≠ 0) :
    ∃ Q : ℕ, 1 ≤ Q ∧ s < |v| * (Q : ℚ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s / |v|)
  refine ⟨n + 1, by omega, ?_⟩
  have hcast : (n : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ n
  simpa only [mul_comm] using (div_lt_iff₀ (abs_pos.mpr hv)).mp (hn.trans_le hcast)

/-- With sufficiently separated positive coordinates a nonzero relation cannot vanish. -/
private theorem escape_relation (a b c : ℚ) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U : ℕ, 0 < X → Q*X < Y → Q*Y < U →
      a*(X : ℚ) + b*(Y : ℚ) + c*(U : ℚ) ≠ 0 := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := by simpa only [hb, hc, ne_self_iff_false, or_false] using habc
      refine ⟨1, le_rfl, ?_⟩
      intro X Y U hx _ _
      simpa only [hb, hc, zero_mul, add_zero] using
        mul_ne_zero ha (by exact_mod_cast hx.ne' : (X : ℚ) ≠ 0)
    · obtain ⟨Q, hQ, hcut⟩ := coefficient_threshold |a| b hb
      refine ⟨Q, hQ, ?_⟩
      intro X Y U hx hxy _ hrel
      have hx' : (0 : ℚ) < X := by exact_mod_cast hx
      have hxy' : (Q : ℚ) * X < Y := by exact_mod_cast hxy
      have hdom : |a| * (X : ℚ) < |b| * (Y : ℚ) := calc
        _ < (|b| * (Q : ℚ)) * X := mul_lt_mul_of_pos_right hcut hx'
        _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hxy' (abs_pos.mpr hb)
      have he : a*(X : ℚ) = -(b*(Y : ℚ)) := by
        simp only [hc, zero_mul, add_zero] at hrel
        linarith only [hrel]
      apply hdom.ne
      simpa [abs_mul] using congrArg abs he
  · obtain ⟨Q, hQ, hcut⟩ := coefficient_threshold (|a| + |b|) c hc
    refine ⟨Q, hQ, ?_⟩
    intro X Y U hx hxy hyu hrel
    have hXQ : X ≤ Q * X := by simpa only [one_mul] using Nat.mul_le_mul_right X hQ
    have hXY : (X : ℚ) ≤ Y := by exact_mod_cast hXQ.trans hxy.le
    have hY : (0 : ℚ) < Y := by exact_mod_cast hx.trans_le (hXQ.trans hxy.le)
    have hYU : (Q : ℚ) * Y < U := by exact_mod_cast hyu
    have hmul : |a| * (X : ℚ) ≤ |a| * (Y : ℚ) :=
      mul_le_mul_of_nonneg_left hXY (abs_nonneg a)
    have hdom : |a| * (X : ℚ) + |b| * (Y : ℚ) < |c| * (U : ℚ) := calc
      _ ≤ |a| * (Y : ℚ) + |b| * (Y : ℚ) := add_le_add hmul le_rfl
      _ = (|a| + |b|) * (Y : ℚ) := (add_mul _ _ _).symm
      _ < (|c| * (Q : ℚ)) * Y := mul_lt_mul_of_pos_right hcut hY
      _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hYU (abs_pos.mpr hc)
    have he : a*(X : ℚ) + b*(Y : ℚ) = -(c*(U : ℚ)) := by linarith only [hrel]
    exact (not_le_of_gt hdom) (by simpa [he, abs_mul] using abs_add_le (a*(X : ℚ)) (b*(Y : ℚ)))

/-- The three coefficients are the functional's values on the coordinate vectors. -/
private theorem coordinate_evaluation (f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (x y u : ℚ) :
    f ![x,y,u] = x * f ![1,0,0] + y * f ![0,1,0] + u * f ![0,0,1] := by
  have h : ![x,y,u] = x • ![1,0,0] + y • ![0,1,0] + u • ![0,0,1] := by
    funext i
    fin_cases i <;> simp
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

/-- A single proper subspace is excluded by a sufficiently large growth factor. -/
private theorem escape_subspace (V : Submodule ℚ (Fin 3 → ℚ)) (hV : V ≠ ⊤) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U : ℕ, 0 < X → Q*X < Y → Q*Y < U →
      ![(X : ℚ), (Y : ℚ), (U : ℚ)] ∉ V := by
  obtain ⟨f, hf, hVf⟩ := annihilating_functional V hV
  let a := f ![1,0,0]
  let b := f ![0,1,0]
  let c := f ![0,0,1]
  have hcoeff : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro v
    have hv : v = ![v 0,v 1,v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, coordinate_evaluation]
    change v 0*a + v 1*b + v 2*c = 0
    simp only [h.1, h.2.1, h.2.2, mul_zero, add_zero]
  obtain ⟨Q, hQ, hescape⟩ := escape_relation a b c hcoeff
  refine ⟨Q, hQ, ?_⟩
  intro X Y U hx hxy hyu hv
  apply hescape X Y U hx hxy hyu
  have h := hVf _ hv
  rw [coordinate_evaluation, mul_comm (X : ℚ), mul_comm (Y : ℚ), mul_comm (U : ℚ)] at h
  exact h

/-- A single integer growth factor excludes all subspaces of a finite proper cover. -/
theorem escape_cover (T : Finset (Submodule ℚ (Fin 3 → ℚ))) (hT : ∀ V ∈ T, V ≠ ⊤) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U : ℕ, 0 < X → Q*X < Y → Q*Y < U →
      ∀ V ∈ T, ![(X : ℚ), (Y : ℚ), (U : ℚ)] ∉ V := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert V T hVT ih =>
    obtain ⟨Q₁, hQ₁, hV⟩ := escape_subspace V (hT V (Finset.mem_insert_self _ _))
    obtain ⟨Q₂, _, hrest⟩ := ih (fun W hW => hT W (Finset.mem_insert_of_mem hW))
    refine ⟨max Q₁ Q₂, hQ₁.trans (le_max_left _ _), ?_⟩
    intro X Y U hx hxy hyu W hW
    have weaken (Q : ℕ) (hQ : Q ≤ max Q₁ Q₂) : Q*X < Y ∧ Q*Y < U :=
      ⟨(Nat.mul_le_mul_right _ hQ).trans_lt hxy, (Nat.mul_le_mul_right _ hQ).trans_lt hyu⟩
    rcases Finset.mem_insert.mp hW with rfl | hW
    · obtain ⟨hxy', hyu'⟩ := weaken Q₁ (le_max_left _ _)
      exact hV X Y U hx hxy' hyu'
    · obtain ⟨hxy', hyu'⟩ := weaken Q₂ (le_max_right _ _)
      exact hrest X Y U hx hxy' hyu' W hW

end SyracuseSparse

/-!
# Three-place product for ordered triples

The two finite places charge the divisors of the two differences
and the dyadic factor in the largest coordinate.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- The finite places used in the product. -/
private def places : Finset ℕ := {2, 3}

/-- The finite places are prime. -/
private theorem places_prime (p : ℕ) (hp : p ∈ places) : p.Prime := by
  simp only [places, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- The product over the two finite places as a product of two terms. -/
private theorem places_prod (f : {p : ℕ // p ∈ places} → ℝ) :
    (∏ p, f p) = f ⟨2, by simp [places]⟩ * f ⟨3, by simp [places]⟩ := by
  have h : (Finset.univ : Finset {p : ℕ // p ∈ places}) =
      {⟨2, by simp [places]⟩, ⟨3, by simp [places]⟩} := by
    ext p
    obtain ⟨p, hp⟩ := p
    simp only [places, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  rw [h, Finset.prod_pair]
  decide

/-- The finite matrices encode the corresponding adjacent differences. -/
private noncomputable def primeForms (p : ℕ) [Fact p.Prime] : Matrix (Fin 3) (Fin 3) ℚ_[p] :=
  !![1, 0, 0; if p = 2 then -1 else 0, 1, 0; 0, if p = 3 then -1 else 0, 1]

/-- The archimedean forms are the coordinate projections. -/
private theorem real_algebraic (i j : Fin 3) :
    IsAlgebraic ℚ ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  rw [Matrix.one_apply]
  split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

/-- All coefficients of the finite forms are rational integers. -/
private theorem prime_algebraic (p : ℕ) [Fact p.Prime] (hp : p ∈ places) (i j : Fin 3) :
    IsAlgebraic ℚ (primeForms p i j) := by
  have hneg : IsAlgebraic ℚ (-1 : ℚ_[p]) := by
    simpa only [map_neg, map_one] using (isAlgebraic_algebraMap (A := ℚ_[p]) (-1 : ℚ))
  simp only [places, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    norm_num [primeForms, Matrix.cons_val_two, isAlgebraic_zero, isAlgebraic_one, hneg]

/-- The finite matrices have determinant one. -/
private theorem prime_det (p : ℕ) [Fact p.Prime] (_ : p ∈ places) :
    (primeForms p).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [primeForms]

/-- The product of the three dyadic norms. -/
private theorem two_product [Fact (Nat.Prime 2)] (x : Fin 3 → ℤ) :
    (∏ i : Fin 3, ‖(primeForms 2).mulVec (fun j => (x j : ℚ_[2])) i‖) =
      ‖(x 0 : ℚ_[2])‖ * ‖(x 1 : ℚ_[2]) - (x 0 : ℚ_[2])‖ * ‖(x 2 : ℚ_[2])‖ := by
  norm_num [primeForms, Matrix.mulVec, dotProduct, Fin.prod_univ_three, Fin.sum_univ_three,
    Matrix.cons_val_two, sub_eq_add_neg, add_comm]

/-- The product of the three ternary norms. -/
private theorem three_product [Fact (Nat.Prime 3)] (x : Fin 3 → ℤ) :
    (∏ i : Fin 3, ‖(primeForms 3).mulVec (fun j => (x j : ℚ_[3])) i‖) =
      ‖(x 0 : ℚ_[3])‖ * ‖(x 1 : ℚ_[3])‖ * ‖(x 2 : ℚ_[3]) - (x 1 : ℚ_[3])‖ := by
  norm_num [primeForms, Matrix.mulVec, dotProduct, Fin.prod_univ_three, Fin.sum_univ_three,
    Matrix.cons_val_two, sub_eq_add_neg, add_comm]

/-- A natural number has p-adic norm at most one. -/
private theorem norm_natural (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (n : ℤ)

/-- Divisibility by a prime power bounds the corresponding p-adic norm. -/
private theorem norm_of_pow_dvd (p : ℕ) [Fact p.Prime] (a n : ℕ) (h : p^a ∣ n) :
    ‖(n : ℚ_[p])‖ ≤ ((p : ℝ)^a)⁻¹ := by
  obtain ⟨w, rfl⟩ := h
  rw [Nat.cast_mul, Nat.cast_pow, Padic.padicNormE.mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (norm_natural p w) (by positivity : 0 ≤ ((p : ℝ)^a)⁻¹)

/-- The subspace theorem covers triples with a sufficiently small three-place product. -/
theorem triple_cover (hs : subspace) (δ : ℝ) (hd : 0 < δ) :
    ∃ T : Finset (Submodule ℚ (Fin 3 → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ X Y U a b k : ℕ, 0 < X → X < Y → Y < U → U = 2^k * X →
      2^a ∣ Y-X → 3^b ∣ U-Y →
      ((X : ℝ)^2 * Y) / ((2 : ℝ)^a * 3^b) < (U : ℝ)^(-δ) →
        ∃ V ∈ T, ![(X : ℚ), (Y : ℚ), (U : ℚ)] ∈ V := by
  obtain ⟨T, hT, hcover⟩ :=
    hs 3 (by decide) places places_prime 1 real_algebraic (by simp)
      primeForms prime_algebraic prime_det δ hd
  refine ⟨T, hT, ?_⟩
  intro X Y U a b k hX hXY hYU hU ha hb hsmall
  let z : Fin 3 → ℤ := ![(X : ℤ), (Y : ℤ), (U : ℤ)]
  have hz : z ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    simp [z, hX.ne'] at h0
  have hheight : Finset.univ.sup (fun i => (z i).natAbs) = U := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [z] <;> omega
    · have h := Finset.le_sup (f := fun i => (z i).natAbs)
        (Finset.mem_univ (2 : Fin 3))
      simpa [z] using h
  have hreal : (∏ i : Fin 3, |(1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec
      (fun j => (z j : ℝ)) i|) = (X : ℝ)*Y*U := by
    simp [Matrix.one_mulVec, Fin.prod_univ_three, z, abs_of_nonneg]
  let fp (p : {p : ℕ // p ∈ places}) : ℝ :=
    haveI : Fact p.1.Prime := ⟨places_prime p.1 p.2⟩
    ∏ i : Fin 3, ‖(primeForms p.1).mulVec (fun j => (z j : ℚ_[p.1])) i‖
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha' : ‖(Y : ℚ_[2]) - (X : ℚ_[2])‖ ≤ ((2 : ℝ)^a)⁻¹ := by
    simpa only [Nat.cast_sub hXY.le, Nat.cast_ofNat] using norm_of_pow_dvd 2 a (Y-X) ha
  have hb' : ‖(U : ℚ_[3]) - (Y : ℚ_[3])‖ ≤ ((3 : ℝ)^b)⁻¹ := by
    simpa only [Nat.cast_sub hYU.le, Nat.cast_ofNat] using norm_of_pow_dvd 3 b (U-Y) hb
  have hk' : ‖(U : ℚ_[2])‖ ≤ ((2 : ℝ)^k)⁻¹ :=
    norm_of_pow_dvd 2 k U ⟨X, hU⟩
  have htwo : fp ⟨2, by simp [places]⟩ ≤ ((2 : ℝ)^a)⁻¹ * ((2 : ℝ)^k)⁻¹ := by
    change (∏ i : Fin 3, ‖(primeForms 2).mulVec (fun j => (z j : ℚ_[2])) i‖) ≤ _
    rw [two_product]
    change ‖(X : ℚ_[2])‖ * ‖(Y : ℚ_[2]) - (X : ℚ_[2])‖ * ‖(U : ℚ_[2])‖ ≤ _
    calc
      _ ≤ (1 * ((2 : ℝ)^a)⁻¹) * ((2 : ℝ)^k)⁻¹ := by
        gcongr
        exact norm_natural 2 X
      _ = _ := by rw [one_mul]
  have hthree : fp ⟨3, by simp [places]⟩ ≤ ((3 : ℝ)^b)⁻¹ := by
    change (∏ i : Fin 3, ‖(primeForms 3).mulVec (fun j => (z j : ℚ_[3])) i‖) ≤ _
    rw [three_product]
    change ‖(X : ℚ_[3])‖ * ‖(Y : ℚ_[3])‖ * ‖(U : ℚ_[3]) - (Y : ℚ_[3])‖ ≤ _
    calc
      _ ≤ (1 * 1) * ((3 : ℝ)^b)⁻¹ := by
        gcongr <;> first | exact norm_natural 3 X | exact norm_natural 3 Y
      _ = _ := by simp
  have hbound : (X : ℝ)*Y*U * (∏ p, fp p) ≤
      ((X : ℝ)^2*Y) / ((2 : ℝ)^a * 3^b) := by
    rw [places_prod]
    calc
      _ ≤ (X : ℝ)*Y*U * ((((2 : ℝ)^a)⁻¹ * ((2 : ℝ)^k)⁻¹) * ((3 : ℝ)^b)⁻¹) := by
        gcongr
      _ = _ := by
        have hu : (U : ℝ) = (2 : ℝ)^k * (X : ℝ) := by exact_mod_cast hU
        rw [hu]
        field_simp
  obtain ⟨V, hmem, hzV⟩ := hcover z hz (by
    rw [hheight, hreal]
    exact hbound.trans_lt hsmall)
  refine ⟨V, hmem, ?_⟩
  convert hzV using 1
  ext i
  fin_cases i <;> simp [z]

end SyracuseSparse

/-!
# Two divisors of differences in a separated triple

An integer power clears the real exponent in the application of
the subspace theorem. This makes the resulting bound usable in the
finite row estimates without p-adic notation.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Convert an integer power deficit into the strict real-height condition. -/
private theorem power_deficit (m X Y U a b : ℕ) (hm : 0 < m) (hu : 0 < U)
    (h : (X^2 * Y)^m * U < (2^a * 3^b)^m) :
    ((X : ℝ)^2 * Y) / ((2 : ℝ)^a * 3^b) < (U : ℝ)^(-(1/(m : ℝ))) := by
  have hU : (0 : ℝ) < U := by exact_mod_cast hu
  have hM : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h' : ((X : ℝ)^2 * Y)^m * U < ((2 : ℝ)^a * 3^b)^m := by exact_mod_cast h
  by_contra! hge
  have hmono := pow_le_pow_left₀ (Real.rpow_nonneg hU.le _) hge m
  rw [← Real.rpow_mul_natCast hU.le, neg_mul, div_mul_cancel₀ _ hM,
    Real.rpow_neg_one, div_pow] at hmono
  have hd : 0 < ((2 : ℝ)^a * 3^b)^m := by positivity
  have hh := (le_div_iff₀ hd).mp hmono
  rw [← div_eq_inv_mul, div_le_iff₀ hU] at hh
  exact h'.not_ge hh

/-- The integer-vector subspace theorem implies the two-prime product bound. -/
theorem triples_of_subspace (hs : subspace) : triple_estimate := by
  intro m hm
  have hm' : 0 < (1 : ℝ)/m := by positivity
  obtain ⟨T, hproper, hcover⟩ := triple_cover hs _ hm'
  obtain ⟨Q, hQ, hescape⟩ := escape_cover T hproper
  refine ⟨Q, hQ, ?_⟩
  intro X Y U a b k hx hxy hyu he ha hb
  have h₁ : X < Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hQ) hxy
  have h₂ : Y < U := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hQ) hyu
  by_contra! h
  obtain ⟨V, hv, hin⟩ := hcover X Y U a b k hx h₁ h₂ he ha hb
    (power_deficit m X Y U a b hm (hx.trans (h₁.trans h₂)) h)
  exact hescape X Y U hx hxy hyu V hv hin

end SyracuseSparse

/-!
# Signed marks at successive return scales

The signed first gap and the reuse rule for a label force the next
scale ratio below a bound incompatible with the return recurrence.
-/

set_option autoImplicit false

namespace SyracuseSparse

open SyracuseRotation

/-- Spacing, signed first marks, and the gap bound at a return scale. -/
def signedCover (r : ℝ) (A : Fin 3 → ℝ → Prop) : Prop :=
  1 < r ∧
  (∀ i u v, A i u → A i v → u < v → r ≤ v-u) ∧
  (∃ a x : ℝ, 0 < a ∧ 0 < x ∧ 1+x ≤ rate*(1-a) ∧ (∃ i, A i (-a)) ∧ (∃ j, A j x)) ∧
  (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ r →
    (∀ i z, A i z → u < z → z < v → False) → v+1 ≤ rate*(u+1))

/-- The first-gap inequality bounds each of its two marked coordinates. -/
private theorem signed_mark_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hgap : 1 + x ≤ rate * (1 - a)) : a < 37/100 ∧ x < 59/100 := by
  norm_num [rate] at hgap
  constructor <;> linarith

/-- Three distinct labels exhaust the label set. -/
private theorem three_label_cases (i k l m : Fin 3)
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) : m = i ∨ m = k ∨ m = l := by
  have hi : i ∉ ({k, l} : Finset (Fin 3)) := by simp [hik, hil]
  have hk : k ∉ ({l} : Finset (Fin 3)) := by simp [hkl]
  have hcard : ({i, k, l} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hk]
    simp
  have hall : ({i, k, l} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard]
  have hm : m ∈ ({i, k, l} : Finset (Fin 3)) := hall ▸ Finset.mem_univ m
  simpa using hm

/-- The three available labels force the next return ratio below the gap threshold. -/
theorem signed_step (r s : ℝ) (A B : Fin 3 → ℝ → Prop)
    (ha : signedCover r A) (hb : signedCover s B)
    (hstep : ∀ i u v, A i u → B i v → -(r*s) < v-s*u → v-s*u < s → v-s*u ≤ -1) :
    s+1 ≤ rate^2 := by
  obtain ⟨hr, hsepA, ⟨a, x, ha0, hx0, hfirstA, ⟨i, hi⟩, ⟨j, hj⟩⟩, _⟩ := ha
  obtain ⟨hs, hsepB, ⟨b, y, hb0, hy0, hfirstB, ⟨k, hk⟩, ⟨l, hl⟩⟩, hgapB⟩ := hb
  obtain ⟨haSmall, hxSmall⟩ := signed_mark_bounds ha0 hx0 hfirstA
  obtain ⟨hbSmall, hySmall⟩ := signed_mark_bounds hb0 hy0 hfirstB
  have hs0 : 0 < s := by linarith only [hs]
  have hprod : 1 < r*s := by nlinarith only [hs, mul_pos (sub_pos.mpr hr) hs0]
  have hsa : 0 < s*a := mul_pos hs0 ha0
  have hsaSmall : s*a < s*(37/100 : ℝ) := mul_lt_mul_of_pos_left haSmall hs0
  have hnonlink (v : ℝ) (hvLo : -1 < v) (hvHi : v < 59/100) : ¬ B i v := by
    intro hv
    have hlow : -1 < v-s*(-a) := by nlinarith only [hvLo, hsa]
    have hhigh : v-s*(-a) < s := by nlinarith only [hvHi, hsaSmall, hs]
    have hbound := hstep i (-a) v hi hv (by linarith only [hprod, hlow]) hhigh
    exact (not_le_of_gt hlow) hbound
  have hik : i ≠ k := by
    intro h
    subst k
    exact hnonlink (-b) (by linarith only [hbSmall]) (by linarith only [hb0]) hk
  have hil : i ≠ l := by
    intro h
    subst l
    exact hnonlink y (by linarith only [hy0]) hySmall hl
  have hkl : k ≠ l := by
    intro h
    subst l
    have h := hsepB k (-b) y hk hl (by linarith only [hb0, hy0])
    linarith only [h, hbSmall, hySmall, hs]
  have hji : j ≠ i := by
    intro h
    subst j
    have h := hsepA i (-a) x hi hj (by linarith only [ha0, hx0])
    linarith only [h, haSmall, hxSmall, hr]
  obtain ⟨v, hv, hvLo, hvHi⟩ : ∃ v : ℝ, B j v ∧ -b ≤ v ∧ v < 59/100 := by
    rcases three_label_cases i k l j hik hil hkl with h | h | h
    · exact (hji h).elim
    · exact ⟨-b, h ▸ hk, le_rfl, by linarith only [hb0]⟩
    · exact ⟨y, h ▸ hl, by linarith only [hb0, hy0], hySmall⟩
  have hsx : 1-b ≤ s*x := by
    by_contra! h
    have hlow : -1 < v-s*x := by linarith only [hvLo, h]
    have hhigh : v-s*x < s := by linarith only [hvHi, mul_pos hs0 hx0, hs]
    exact (not_le_of_gt hlow) (hstep j x v hj hv (by linarith only [hprod, hlow]) hhigh)
  have hsaBound : s*rate*a ≤ s*(rate-1)-1+b := by
    have h := mul_le_mul_of_nonneg_left hfirstA hs0.le
    nlinarith only [h, hsx]
  have hrate : 0 ≤ rate := by norm_num [rate]
  have hyGap : rate*(y+1) ≤ rate^2*(1-b) := by
    calc
      rate*(y+1) ≤ rate*(rate*(1-b)) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hfirstB]) hrate
      _ = rate^2*(1-b) := by ring
  by_contra! hsLarge
  have hpoint : ∃ m z, B m z ∧ y < z ∧ z < s-b := by
    by_contra hnone
    have hempty : ∀ m z, B m z → y < z → z < s-b → False := by
      intro m z hz hyz hzs
      exact hnone ⟨m, z, hz, hyz, hzs⟩
    have h := hgapB y (s-b) hy0.le (by linarith only [hs, hbSmall, hySmall])
      (by linarith only [hb0]) hempty
    have hbound := h.trans hyGap
    norm_num [rate] at hbound hsLarge
    linarith only [hbound, hsLarge, hb0]
  have hlabel (m : Fin 3) (z : ℝ) (hz : B m z) (hyz : y < z) (hzs : z < s-b) : m = i := by
    rcases three_label_cases i k l m hik hil hkl with h | h | h
    · exact h
    · subst m
      have h := hsepB k (-b) z hk hz (by linarith only [hb0, hy0, hyz])
      linarith only [h, hzs]
    · subst m
      have h := hsepB l y z hl hz hyz
      linarith only [h, hzs, hb0, hy0]
  obtain ⟨m, z, hz, hyz, hzs⟩ := hpoint
  have hzI : B i z := hlabel m z hz hyz hzs ▸ hz
  have hempty : ∀ m w, B m w → y < w → w < z → False := by
    intro n w hw hyw hwz
    have hwI : B i w := hlabel n w hw hyw (hwz.trans hzs) ▸ hw
    have h := hsepB i w z hwI hzI hwz
    linarith only [h, hzs, hb0, hy0, hyw]
  have hzBound := (hgapB y z hy0.le hyz (by linarith only [hzs, hb0]) hempty).trans hyGap
  have hzLower : s*(1-a) ≤ z := by
    by_contra! h
    have hzPos : 0 < z-s*(-a) := by nlinarith only [hyz, hy0, hsa]
    have hhigh : z-s*(-a) < s := by nlinarith only [h]
    have hbound := hstep i (-a) z hi hzI (by linarith only [hprod, hzPos]) hhigh
    linarith only [hzPos, hbound]
  norm_num [rate] at hzBound hsaBound hsLarge
  nlinarith only [hzBound, hsaBound, hsLarge, hzLower, hb0]

/-- No sequence of signed covers satisfies the return-ratio lower bound and the reuse rule. -/
theorem signed_clash (R : ℕ → ℝ) (A : ℕ → Fin 3 → ℝ → Prop)
    (hR : ∀ n, 1+1/R (n+1) ≤ R n)
    (hc : ∀ n, signedCover (R n) (A n))
    (hstep : ∀ n i u v, A n i u → A (n+1) i v →
      -(R n * R (n+1)) < v-R (n+1)*u → v-R (n+1)*u < R (n+1) →
      v-R (n+1)*u ≤ -1) : False := by
  have hfirst := signed_step (R 0) (R 1) (A 0) (A 1) (hc 0) (hc 1) (hstep 0)
  have hsecond := signed_step (R 1) (R 2) (A 1) (A 2) (hc 1) (hc 2) (hstep 1)
  have hpos : 0 < R 2 := zero_lt_one.trans (hc 2).1
  have hcap : R 2 ≤ rate^2 - 1 := by linarith only [hsecond]
  have hinv : 1/(rate^2 - 1) ≤ 1/R 2 := one_div_le_one_div_of_le hpos hcap
  have hgap : rate^2 - 1 < 1 + 1/(rate^2 - 1) := by norm_num [rate]
  linarith only [hfirst, hR 1, hinv, hgap]

end SyracuseSparse

/-!
# Signed marks at successive returns

Best approximation bounds the spacing between marks of the same phase.
The signed lattice comparison links two such marks at consecutive scales.
-/

set_option autoImplicit false

namespace SyracuseSparse

open SyracuseRotation

/-- A lift of a phase from the signed index block to a rescaled position. -/
def mark {α : ℝ} (T : Returns α) (n : ℕ) (β u : ℝ) : Prop :=
  ∃ j l : ℤ, inBlock T n j ∧ u * T.e n = β - (j : ℝ)*α - l

/-- Distinct ordered indices for one phase are separated by the best-approximation width. -/
private theorem ordered_mark_distance {α : ℝ} (T : Returns α) (n : ℕ) {β u v : ℝ}
    {j k l m : ℤ} (hj : inBlock T n j) (hk : inBlock T n k) (hjk : j < k)
    (hu : u*T.e n = β-(j : ℝ)*α-l) (hv : v*T.e n = β-(k : ℝ)*α-m) :
    T.r n*T.e n ≤ |(v-u)*T.e n| := by
  have hw : k-j < T.q n := by
    rcases hj with ⟨hs, hlo, hhi⟩ | ⟨hs, hlo, hhi⟩ <;>
      rcases hk with ⟨ht, hlow, hhigh⟩ | ⟨ht, hlow, hhigh⟩ <;> omega
  have hbest := T.hbest n (k-j) (l-m) (by omega) hw
  have he : ((k-j : ℤ) : ℝ)*α-((l-m : ℤ) : ℝ) = -((v-u)*T.e n) := by
    push_cast
    rw [sub_mul]
    linarith only [hu, hv]
  simpa only [he, abs_neg] using hbest

/-- Two ordered marks of one phase are separated by at least the return ratio. -/
theorem mark_spacing {α : ℝ} (T : Returns α) (n : ℕ) (β u v : ℝ)
    (hs : T.r n * T.e n ≤ 1) (hu : mark T n β u) (hv : mark T n β v) (hlt : u < v) :
    T.r n ≤ v-u := by
  obtain ⟨j, l, hj, hu⟩ := hu
  obtain ⟨k, m, hk, hv⟩ := hv
  have hpos : 0 < (v-u)*T.e n := mul_pos (sub_pos.mpr hlt) (T.he n)
  apply le_of_mul_le_mul_right _ (T.he n)
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · simpa only [abs_of_pos hpos] using ordered_mark_distance T n hj hk hjk hu hv
  · subst k
    have he : (v-u)*T.e n = ((l-m : ℤ) : ℝ) := by
      rw [sub_mul]
      push_cast
      linarith only [hu, hv]
    have hpos' : (0 : ℤ) < l-m := by
      rw [he] at hpos
      exact_mod_cast hpos
    have hgap : (1 : ℝ) ≤ ((l-m : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ l-m by omega)
    exact hs.trans (he ▸ hgap)
  · have h := ordered_mark_distance T n hk hj hjk hv hu
    rw [show u-v = -(v-u) by ring, neg_mul, abs_neg, abs_of_pos hpos] at h
    exact h

/-- The signed error interval forces a negative displacement between consecutive marks. -/
theorem mark_link {α : ℝ} (T : Returns α) (n : ℕ) (β u v : ℝ)
    (hu : mark T n β u) (hv : mark T (n+1) β v)
    (hl : -(T.r n * T.r (n+1)) < v-T.r (n+1)*u)
    (hh : v-T.r (n+1)*u < T.r (n+1)) : v-T.r (n+1)*u ≤ -1 := by
  obtain ⟨j, l, hj, hu⟩ := hu
  obtain ⟨k, l', hk, hv⟩ := hv
  let m := T.s n*(j-k)
  let w := T.s n*(l'-l)
  have hm : 0 < m ∧ m < T.q n+T.q (n+1) := by
    have hf := T.hflip n
    dsimp only [m]
    rcases hj with ⟨hs, hlo, hhi⟩ | ⟨hs, hlo, hhi⟩ <;>
      rcases hk with ⟨ht, hlow, hhigh⟩ | ⟨ht, hlow, hhigh⟩
    · omega
    · rw [hs, one_mul]
      omega
    · rw [hs, neg_one_mul]
      omega
    · omega
  have hsign : (T.s n : ℝ)^2 = 1 := by
    rcases T.hs n with h | h <;> rw [h] <;> norm_num
  have herror : (T.s n : ℝ)*((m : ℝ)*α-w) =
      (v-T.r (n+1)*u)*T.e (n+1) := by
    dsimp only [m, w]
    push_cast
    calc
      _ = (T.s n : ℝ)^2 * (((j : ℝ)-(k : ℝ))*α-((l' : ℝ)-(l : ℝ))) := by ring
      _ = v*T.e (n+1)-u*T.e n := by rw [hsign, one_mul]; linarith only [hu, hv]
      _ = _ := by rw [sub_mul, mul_comm (T.r (n+1)) u, mul_assoc, T.hnext n]
  have hlo : -((T.k n : ℝ)*T.e n+T.e (n+1)) < (T.s n : ℝ)*((m : ℝ)*α-w) := by
    rw [herror]
    have h := mul_lt_mul_of_pos_right hl (T.he (n+1))
    rwa [neg_mul, mul_assoc, T.hnext n, T.hfold n] at h
  have hhi : (T.s n : ℝ)*((m : ℝ)*α-w) < T.e n := by
    rw [herror]
    exact (mul_lt_mul_of_pos_right hh (T.he (n+1))).trans_eq (T.hnext n)
  have hnext : (T.q (n+1) : ℝ)*α-T.p (n+1) = -(T.s n : ℝ)*T.e (n+1) := by
    rw [T.heq (n+1), T.hflip n, Int.cast_neg]
  obtain ⟨h, _, he⟩ := link_error (T.q n) (T.p n) (T.q (n+1)) (T.p (n+1)) (T.s n)
    (T.k n) α (T.e n) (T.e (n+1)) (T.hq n) (T.hk n) (T.hQ n) (T.hs n)
    (T.hdet n) (T.he n) (T.he (n+1)) (T.heq n) hnext m w hm.1 hm.2 hlo hhi
  rw [herror] at he
  apply le_of_mul_le_mul_right _ (T.he (n+1))
  rw [neg_one_mul]
  have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (T.he n).le
  linarith only [he, hnonneg]

end SyracuseSparse

/-!
# Anchored phases near the reference cut

The negative interior interval excludes all anchored phases at late
returns. At phase zero, the sign of the return selects which anchored
label and coefficient can occur.
-/

set_option autoImplicit false

namespace SyracuseSparse

open SyracuseRotation Filter

/-- At late returns an anchored phase has no mark strictly between minus one and zero. -/
theorem no_negative_anchor {α : ℝ} (T : Returns α) (hi : aperiodic α)
    (β : ℝ) (h l : ℤ) (hb : β = (h : ℝ)*α+l) :
    ∀ᶠ n in Filter.atTop, ∀ x : ℝ, -1 < x → x < 0 → ¬ mark T n β x := by
  have hsmall : ∀ᶠ n in atTop, T.r n * T.e n < 1 :=
    (width_zero T).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have hq : ∀ᶠ n in atTop, |h| < T.q n :=
    (T.hinf.eventually (eventually_ge_atTop (|h|+1))).mono (fun n hn => by omega)
  have hsep : ∀ᶠ n in atTop, ∀ d ∈ Finset.Icc (-|h|) |h|,
      ∀ z : ℤ, 0 < (d : ℝ)*α-z → T.e n < (d : ℝ)*α-z := by
    rw [eventually_all_finset]
    intro d _
    obtain ⟨ε, hε, hgap⟩ := anchor_distance hi d
    exact (T.hzero.eventually (Iio_mem_nhds hε)).mono
      (fun _ hn z hz => hn.trans_le (hgap z hz))
  filter_upwards [hsmall, hq, hsep] with n hn hqn hsn
  intro x hxlo hxhi hx
  obtain ⟨j, z, hj, heq⟩ := hx
  let m := h-j
  let b := z-l
  have herror : (m : ℝ)*α-b = x*T.e n := by
    rw [hb] at heq
    dsimp only [m, b]
    push_cast
    linarith only [heq]
  have hlo : -T.e n < (m : ℝ)*α-b := by
    rw [herror, ← neg_one_mul (T.e n)]
    exact mul_lt_mul_of_pos_right hxlo (T.he n)
  have hhi : (m : ℝ)*α-b < 0 := herror ▸ mul_neg_of_neg_of_pos hxhi (T.he n)
  by_cases hm : |m| < T.q n
  · have he : ((-m : ℤ) : ℝ)*α-((-b : ℤ) : ℝ) = -((m : ℝ)*α-b) := by
      push_cast
      ring
    apply anchor_short_error T n (-m) (-b) (by simpa only [abs_neg] using hm) _ _ hn
    · rw [he]
      linarith only [hhi]
    · rw [he]
      have hr := mul_lt_mul_of_pos_right (T.hr n) (T.he n)
      linarith only [hlo, hr]
  · obtain ⟨c, hc, hcmax, hindex⟩ := anchor_long_index T n h j hqn hj hm
    let d := -T.s n*c
    have hdmem : d ∈ Finset.Icc (-|h|) |h| := by
      apply Finset.mem_Icc.mpr
      rcases T.hs n with hs | hs <;> simp [d, hs] <;> omega
    have hm' : m = -T.s n*T.q n+d := by
      rw [show m = h-j from rfl, hindex]
      unfold d
      ring
    have herr : ((-T.s n : ℤ) : ℝ)*((T.q n : ℝ)*α-(T.p n : ℝ)) = -T.e n := by
      rw [T.heq n]
      rcases T.hs n with hs | hs <;> rw [hs] <;> norm_num
    have htranslate :
        (d : ℝ)*α-((b+T.s n*T.p n : ℤ) : ℝ) = (m : ℝ)*α-b+T.e n := by
      calc
        _ = (m : ℝ)*α-b-((-T.s n : ℤ) : ℝ)*((T.q n : ℝ)*α-(T.p n : ℝ)) := by
          rw [hm']
          push_cast
          ring
        _ = _ := by rw [herr]; ring
    have hpositive : 0 < (d : ℝ)*α-((b+T.s n*T.p n : ℤ) : ℝ) := by
      rw [htranslate]
      linarith only [hlo]
    have hgap := hsn d hdmem (b+T.s n*T.p n) hpositive
    rw [htranslate] at hgap
    linarith only [hgap, hhi]

/-- At an aperiodic phase, a lift equal to one determines the anchor coefficient. -/
private theorem zero_coefficient {α β : ℝ} (hi : aperiodic α)
    (h l j u : ℤ) (ha : β = (h : ℝ)*α+l)
    (he : 1 = β-(j : ℝ)*α-u) : j = h := by
  by_contra hj
  apply hi (h-j) (u+1-l) (by omega)
  push_cast
  linarith only [ha, he]

/-- Two candidates at the reference phase have the same label, index, and integer lift. -/
theorem unique_zero {d : ℕ} (f : Family d) (T : Returns f.α) (a b : Fin d)
    (h k : ℕ) (hk : 0 < k) (l m : ℤ)
    (ha : f.β a = (h : ℝ)*f.α+l) (hb : f.β b = -(k : ℝ)*f.α+m)
    (hc : ∀ i, anchored f.α (f.β i) → i = a ∨ i = b)
    (n : ℕ) (i i' : Fin d) (j j' u u' : ℤ) (hj : inBlock T n j) (hj' : inBlock T n j')
    (he : 1 = f.β i - (j : ℝ)*f.α - u) (he' : 1 = f.β i' - (j' : ℝ)*f.α - u') :
    i = i' ∧ j = j' ∧ u = u' := by
  have hclass (i : Fin d) (j u : ℤ) (hbj : inBlock T n j)
      (hzero : 1 = f.β i - (j : ℝ)*f.α - u) :
      (i = a ∧ j = (h : ℤ) ∧ T.s n = 1) ∨
      (i = b ∧ j = -(k : ℤ) ∧ T.s n = -1) := by
    have hanchored : anchored f.α (f.β i) := ⟨j, u+1, by push_cast; linarith only [hzero]⟩
    rcases hc i hanchored with rfl | rfl
    · have hindex := zero_coefficient f.irrational_shift (h : ℤ) l j u
        (by simpa only [Int.cast_natCast] using ha) hzero
      refine Or.inl ⟨rfl, hindex, ?_⟩
      rcases hbj with ⟨hs, _, _⟩ | ⟨_, _, hneg⟩
      · exact hs
      · omega
    · have hindex := zero_coefficient f.irrational_shift (-(k : ℤ)) m j u
        (by simpa only [Int.cast_neg, Int.cast_natCast] using hb) hzero
      refine Or.inr ⟨rfl, hindex, ?_⟩
      rcases hbj with ⟨_, hnonneg, _⟩ | ⟨hs, _, _⟩
      · omega
      · exact hs
  have hsame : i = i' ∧ j = j' := by
    rcases hclass i j u hj he with ⟨hi, hji, hs⟩ | ⟨hi, hji, hs⟩ <;>
      rcases hclass i' j' u' hj' he' with ⟨hi', hji', hs'⟩ | ⟨hi', hji', hs'⟩
    · exact ⟨hi.trans hi'.symm, hji.trans hji'.symm⟩
    · omega
    · omega
    · exact ⟨hi.trans hi'.symm, hji.trans hji'.symm⟩
  obtain ⟨rfl, rfl⟩ := hsame
  have hlu : (u : ℝ) = u' := by linarith only [he, he']
  exact ⟨rfl, rfl, by exact_mod_cast hlu⟩

end SyracuseSparse

/-!
# First signed marks and the return obstruction

Select the closest mark on each side of zero, using the outer endpoint
when no mark occurs. The signed gap bound eliminates both endpoint
choices. The resulting covers cannot persist on a tail of the returns.
-/

set_option autoImplicit false

namespace SyracuseSparse

open SyracuseRotation Filter

/-- In a window no wider than the spacing, each label supplies at most one candidate. -/
private theorem nearest_or_endpoint {r w : ℝ} (A : Fin 3 → ℝ → Prop)
    (hw : 0 < w) (hr : w ≤ r)
    (hs : ∀ i u v, A i u → A i v → u < v → r ≤ v-u) :
    ∃ x : ℝ, 0 < x ∧ x ≤ w ∧ (x = w ∨ ∃ i, A i x) ∧
      (∀ i z, A i z → 0 < z → z < x → False) := by
  classical
  have hpick (i : Fin 3) : ∃ x : ℝ, 0 < x ∧ x ≤ w ∧ (x = w ∨ A i x) ∧
      (∀ z, A i z → 0 < z → x ≤ z) := by
    by_cases hi : ∃ x, A i x ∧ 0 < x ∧ x < w
    · obtain ⟨x, hx, hx0, hxw⟩ := hi
      refine ⟨x, hx0, hxw.le, Or.inr hx, ?_⟩
      intro z hz hz0
      by_contra! hzx
      have hsep := hs i z x hz hx hzx
      linarith only [hsep, hxw, hz0, hr]
    · refine ⟨w, hw, le_rfl, Or.inl rfl, ?_⟩
      intro z hz hz0
      exact le_of_not_gt (fun hzw => hi ⟨z, hz, hz0, hzw⟩)
  choose p hp0 hpw hpmark hpmin using hpick
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image p Finset.univ_nonempty
  refine ⟨p j, hp0 j, hpw j, (hpmark j).imp_right (fun h => ⟨j, h⟩), ?_⟩
  intro i z hz hz0 hzp
  exact (not_lt_of_ge ((hj i (Finset.mem_univ i)).trans (hpmin i z hz hz0))) hzp

/-- The signed first-gap bound forces an interior mark on each side of zero. -/
theorem cover_from_gap {α : ℝ} (T : Returns α) (n : ℕ) (β : Fin 3 → ℝ)
    (hs : T.r n * T.e n ≤ 1)
    (hg : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ T.r n →
      (∀ i z, mark T n (β i) z → u < z → z < v → False) → v+1 ≤ rate*(u+1))
    (hf : ∀ a x : ℝ, 0 < a → a ≤ 1 → 0 < x → x ≤ T.r n →
      (∀ i z, mark T n (β i) z → -a < z → z < x → z = 0) → 1+x ≤ rate*(1-a)) :
    signedCover (T.r n) (fun i => mark T n (β i)) := by
  have hsep (i : Fin 3) (u v : ℝ) (hu : mark T n (β i) u) (hv : mark T n (β i) v)
      (huv : u < v) : T.r n ≤ v-u := mark_spacing T n (β i) u v hs hu hv huv
  have hneg (i : Fin 3) (u v : ℝ) (hu : mark T n (β i) (-u)) (hv : mark T n (β i) (-v))
      (huv : u < v) : T.r n ≤ v-u := by
    have h := hsep i (-v) (-u) hv hu (neg_lt_neg huv)
    linarith only [h]
  obtain ⟨a, ha0, ha1, haChoice, haGap⟩ := nearest_or_endpoint
    (fun i z => mark T n (β i) (-z)) zero_lt_one (T.hr n).le hneg
  obtain ⟨x, hx0, hxR, hxChoice, hxGap⟩ := nearest_or_endpoint
    (fun i => mark T n (β i)) (zero_lt_one.trans (T.hr n)) le_rfl hsep
  have hfirst := hf a x ha0 ha1 hx0 hxR (by
    intro i z hz hza hzx
    rcases lt_trichotomy z 0 with h | h | h
    · exact (haGap i (-z) (by simpa only [neg_neg] using hz) (neg_pos.mpr h)
        (by linarith only [hza])).elim
    · exact h
    · exact (hxGap i z hz h hzx).elim)
  have haMark : ∃ i, mark T n (β i) (-a) := by
    rcases haChoice with ha | ha
    · rw [ha, sub_self, mul_zero] at hfirst
      linarith only [hfirst, hx0]
    · exact ha
  have hxMark : ∃ i, mark T n (β i) x := by
    rcases hxChoice with hx | hx
    · rw [hx] at hfirst
      norm_num [rate] at hfirst
      linarith only [hfirst, ha0, T.hr n]
    · exact hx
  exact ⟨T.hr n, hsep, ⟨a, x, ha0, hx0, hfirst, haMark, hxMark⟩, hg⟩

/-- Signed covers at all late return scales contradict the adjacent link rule. -/
theorem no_signed_marks {α : ℝ} (T : Returns α) (β : Fin 3 → ℝ)
    (h : ∀ᶠ n in Filter.atTop, signedCover (T.r n) (fun i => mark T n (β i))) : False := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let R (n : ℕ) := T.r (N+n)
  let A (n : ℕ) (i : Fin 3) (z : ℝ) := mark T (N+n) (β i) z
  refine signed_clash R A ?_ (fun n => hN _ (Nat.le_add_right N n)) ?_
  · intro n
    let m := N+n
    have hr : T.r (m+1) ≠ 0 := (zero_lt_one.trans (T.hr (m+1))).ne'
    have hinv : 1 / T.r (m+1) * T.e m = T.e (m+1) := by
      rw [← T.hnext m, ← mul_assoc, div_mul_cancel₀ _ hr, one_mul]
    have hk : (1 : ℝ) ≤ (T.k m : ℝ) := by exact_mod_cast T.hk m
    have hrec : 1 + 1 / T.r (m+1) ≤ T.r m := by
      apply le_of_mul_le_mul_right _ (T.he m)
      rw [add_mul, one_mul, hinv, T.hfold]
      have hke : T.e m ≤ (T.k m : ℝ) * T.e m := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (T.he m).le
      linarith only [hke]
    simpa only [R, m, Nat.add_assoc] using hrec
  · intro n i u v hu hv hlo hhi
    simpa only [R, Nat.add_assoc] using mark_link T (N+n) (β i) u v hu
      (by simpa only [A, Nat.add_assoc] using hv)
      (by simpa only [R, Nat.add_assoc] using hlo)
      (by simpa only [R, Nat.add_assoc] using hhi)

end SyracuseSparse

/-!
# Matched rows around a mismatch

A common future preserves the strict order seen at the minimum cut.
Matched past and future rows give ternary and dyadic divisors,
respectively, at the mismatch.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Strict order at the end of a matched segment holds at its start. -/
private theorem matching_order (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L))
    (hend : C.X (a+m) < C.X (a+m+L)) :
    C.X a < C.X (a+L) := by
  induction m generalizing a with
  | zero => simpa only [Nat.add_zero] using hend
  | succ m ih =>
    have he : C.e a = C.e (a+L) := by
      simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ m)
    have htail (i : ℕ) (hi : i < m) : C.e (a+1+i) = C.e (a+1+i+L) := by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega)
    have hnext := ih (a+1) htail (by
      rw [show a+1+m = a+(m+1) by omega]
      exact hend)
    by_contra! hle
    have hr := C.row (a+L)
    rw [← he, show a+L+1 = a+1+L by omega] at hr
    have hmul : 2^C.e a * C.X (a+1+L) ≤ 2^C.e a * C.X (a+1) := by
      rw [hr, C.row]
      omega
    exact (not_le_of_gt hnext) (Nat.le_of_mul_le_mul_left hmul (by positivity))

/-- The post-mismatch state precedes its partner in height when the paths match to the minimum. -/
theorem lower_after (C : Cycle) (z L : ℕ) (hz : z < C.p) (hL : 0 < L) (hl : L < C.p)
    (hmin : ∀ j, C.X 0 ≤ C.X j)
    (h : ∀ j, z < j → j < C.p → C.e j = C.e (j+L)) :
    C.X (z+1) < C.X (z+1+L) := by
  have hproper : C.X 0 ≠ C.X L := by
    simpa only [Nat.zero_add] using C.hneq 0 L hL hl
  have hmin' : C.X 0 < C.X L := lt_of_le_of_ne (hmin L) hproper
  have hp : C.X C.p < C.X (C.p+L) := by
    have hp0 : C.X C.p = C.X 0 := by simpa only [Nat.zero_add] using C.xp 0
    rw [hp0, Nat.add_comm C.p L, C.xp]
    exact hmin'
  have hend : z+1+(C.p-(z+1)) = C.p := by omega
  apply C.matching_order (z+1) L (C.p-(z+1))
  · intro i hi
    exact h _ (by omega) (by omega)
  · rwa [hend]

/-- The common future gives a dyadic divisor of the positive difference after the mismatch. -/
theorem future_dvd (C : Cycle) (z L M : ℕ)
    (hxy : C.X (z+1) < C.X (z+1+L))
    (h : ∀ j, z < j → j ≤ z+M → C.e j = C.e (j+L)) :
    2^M ∣ C.X (z+1+L)-C.X (z+1) := by
  rw [← Nat.dist_eq_sub_of_le hxy.le]
  exact C.matching_dvd (z+1) L M (fun i hi => h _ (by omega) (by omega))

/-- Each matched past row contributes a factor of three to the terminal difference. -/
theorem matching_past_dvd (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L)) :
    (3 : ℕ)^m ∣ Nat.dist (C.X (a+m)) (C.X (a+m+L)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih fun i hi => h i (by omega)
    have hrow := C.matching_difference (a+m) L (h m (by omega))
    rw [show a+(m+1) = a+m+1 by omega]
    have hmul : (3 : ℕ)^(m+1) ∣ 2^C.e (a+m) *
        Nat.dist (C.X (a+m+1)) (C.X (a+m+1+L)) := by
      rw [hrow, pow_succ']
      exact mul_dvd_mul (dvd_refl 3) hprev
    exact ((((by decide : Nat.Coprime 3 2).pow_left (m+1)).pow_right
      (C.e (a+m))).dvd_mul_left).mp hmul

/-- The common past and mismatch supply the ternary divisor after rescaling. -/
theorem past_dvd (C : Cycle) (z L A : ℕ) (hA : A ≤ z)
    (he : C.e (z+L) ≤ C.e z)
    (h : ∀ j, z-A ≤ j → j < z → C.e j = C.e (j+L)) :
    3^(A+1) ∣ 2^(C.e z-C.e (z+L))*C.X (z+1) - C.X (z+1+L) := by
  let x := 2^(C.e z-C.e (z+L))*C.X (z+1)
  let y := C.X (z+1+L)
  have hprev : (3 : ℕ)^A ∣ Nat.dist (C.X z) (C.X (z+L)) := by
    have hh := C.matching_past_dvd (z-A) L A (fun i hi => h _ (by omega) (by omega))
    simpa only [Nat.sub_add_cancel hA] using hh
  have hx : 2^C.e (z+L) * x = 3*C.X z+C.K := by
    dsimp only [x]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le he, C.row]
  have hy : 2^C.e (z+L) * y = 3*C.X (z+L)+C.K := by
    simpa only [y, show z+L+1 = z+1+L by omega] using C.row (z+L)
  have hrow : 2^C.e (z+L) * Nat.dist x y = 3 * Nat.dist (C.X z) (C.X (z+L)) := by
    rw [← Nat.dist_mul_left, hx, hy, Nat.dist_add_add_right, Nat.dist_mul_left]
  have hmul : (3 : ℕ)^(A+1) ∣ 2^C.e (z+L) * Nat.dist x y := by
    rw [hrow, pow_succ']
    exact mul_dvd_mul (dvd_refl 3) hprev
  have hdist : (3 : ℕ)^(A+1) ∣ Nat.dist x y :=
    ((((by decide : Nat.Coprime 3 2).pow_left (A+1)).pow_right
      (C.e (z+L))).dvd_mul_left).mp hmul
  change 3^(A+1) ∣ x-y
  rcases le_total y x with hyx | hxy
  · rwa [Nat.dist_eq_sub_of_le_right hyx] at hdist
  · rw [Nat.sub_eq_zero_of_le hxy]
    exact dvd_zero _

end SyracuseRotation.Cycle

/-!
# Full clock divisibility on a matched segment

The common future contributes the sum of its exponents to the
dyadic divisor. Odd terminal states add one more factor of two.
The matched past contributes independently at the prime three.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A clock counts at least one unit per row. -/
theorem clock_size (C : Cycle) (a j : ℕ) : j ≤ C.clock a j := by
  calc
    j = ∑ _i ∈ Finset.range j, (1 : ℕ) := by simp
    _ ≤ C.clock a j := Finset.sum_le_sum fun i _ => C.he (a+i)

/-- Subtracting matched rows gives the full product relation for the differences. -/
private theorem matching_clock_difference (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L)) :
    2^(C.clock a m) * Nat.dist (C.X (a+m)) (C.X (a+m+L)) =
      3^m * Nat.dist (C.X a) (C.X (a+L)) := by
  induction m with
  | zero => simp [clock]
  | succ m ih =>
    have hprev := ih fun i hi => h i (by omega)
    have hend := C.matching_difference (a+m) L (h m (by omega))
    have hclock : C.clock a (m+1) = C.clock a m + C.e (a+m) :=
      Finset.sum_range_succ _ _
    rw [hclock, pow_add, mul_assoc, show a+(m+1) = a+m+1 by omega, hend]
    calc
      _ = 3 * (2^(C.clock a m) * Nat.dist (C.X (a+m)) (C.X (a+m+L))) := by ac_rfl
      _ = _ := by rw [hprev, pow_succ']; ac_rfl

/-- The difference of two orbit states is even. -/
private theorem dist_even (C : Cycle) (a b : ℕ) : 2 ∣ Nat.dist (C.X a) (C.X b) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have ha := C.hodd a
  have hb := C.hodd b
  unfold Nat.dist
  omega

/-- The dyadic power from the full clock and terminal parity divides the starting difference. -/
theorem matching_exact (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L)) :
    2^(C.clock a m+1) ∣ Nat.dist (C.X a) (C.X (a+L)) := by
  have hd : (2 : ℕ)^(C.clock a m+1) ∣
      2^(C.clock a m) * Nat.dist (C.X (a+m)) (C.X (a+m+L)) := by
    rw [pow_add, pow_one]
    exact mul_dvd_mul (dvd_refl _) (C.dist_even (a+m) (a+m+L))
  rw [C.matching_clock_difference a L m h] at hd
  have hcop := ((by decide : Nat.Coprime 2 3).pow_left (C.clock a m+1)).pow_right m
  exact hcop.dvd_mul_left.mp hd

/-- The past and future divisors multiply to bound a nonzero difference from below. -/
theorem joint_lower (C : Cycle) (a L l j : ℕ) (ha : l ≤ a) (hL : 0 < L) (hl : L < C.p)
    (h : ∀ i, a-l ≤ i → i < a+j → C.e i = C.e (i+L)) :
    2^(j+1)*3^l ≤ Nat.dist (C.X a) (C.X (a+L)) := by
  have hclock := C.matching_exact a L j (fun i hi => h _ (by omega) (by omega))
  have hpow : (2 : ℕ)^(j+1) ∣ 2^(C.clock a j+1) :=
    pow_dvd_pow _ (Nat.add_le_add_right (C.clock_size a j) 1)
  have hpast := C.matching_past_dvd (a-l) L l (fun i hi => h _ (by omega) (by omega))
  rw [Nat.sub_add_cancel ha] at hpast
  have hcop := ((by decide : Nat.Coprime 2 3).pow_left (j+1)).pow_right l
  exact Nat.le_of_dvd (Nat.dist_pos_of_ne (C.hneq a L hL hl))
    (hcop.mul_dvd_of_dvd_of_dvd (hpow.trans hclock) hpast)

end SyracuseRotation.Cycle

/-!
# Exponent comparisons

A ternary factor can be moved to a nonnegative exponent and bounded by
dyadic powers. The unrounded forward height estimate gives the starting
clock bound for this comparison.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Clear the denominators and express the triple product bound in dyadic exponents. -/
theorem clear_triple (m X Y U M A L V B W : ℕ) (hm : 0 < m) (ha : A ≤ L)
    (hx : X ≤ 2^V) (hy : 2^L * Y ≤ 2^B * 3^L) (hu : U ≤ 2^W)
    (he : (2^M * 3^A)^m ≤ (X^2 * Y)^m * U) :
    200*m*(M+L) + 317*m*A ≤ 317*m*L + 200*m*(2*V+B) + 200*W := by
  let S := 2*V+B
  have hXY : 2^L*(X^2*Y) ≤ 2^S*3^L := by
    calc
      _ = X^2*(2^L*Y) := by ring
      _ ≤ (2^V)^2*(2^B*3^L) := Nat.mul_le_mul (Nat.pow_le_pow_left hx 2) hy
      _ = _ := by
        rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.mul_comm V 2]
  have hjoined : (2^(M+L)*3^A)^m ≤ (2^S*3^L)^m*2^W := by
    calc
      _ = (2^L)^m*(2^M*3^A)^m := by
        rw [← mul_pow, pow_add]
        congr 1
        ring
      _ ≤ (2^L)^m*((X^2*Y)^m*U) := Nat.mul_le_mul_left _ he
      _ = (2^L*(X^2*Y))^m*U := by simp only [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hXY m) hu
  have hsplit : (3 : ℕ)^L = 3^A*3^(L-A) := by rw [← pow_add, Nat.add_sub_of_le ha]
  have h3m : 0 < (3 : ℕ)^m := (by decide : 0 < (3 : ℕ)^1).trans_le
    (Nat.pow_le_pow_right (by decide) (show 1 ≤ m from hm))
  have h3Am : 0 < (3 : ℕ)^(A*m) := by
    rw [Nat.mul_comm A m, pow_mul]
    exact pow_pos h3m _
  have hcancel : (2 : ℕ)^((M+L)*m) ≤ 2^(S*m+W)*3^((L-A)*m) := by
    apply Nat.le_of_mul_le_mul_left _ h3Am
    calc
      _ = (2^(M+L)*3^A)^m := by simp only [mul_pow, pow_mul]; ac_rfl
      _ ≤ (2^S*3^L)^m*2^W := hjoined
      _ = _ := by
        rw [hsplit, pow_add (2 : ℕ) (S*m) W]
        simp only [mul_pow]
        rw [pow_mul (2 : ℕ) S m, pow_mul (3 : ℕ) A m, pow_mul (3 : ℕ) (L-A) m]
        ac_rfl
  have h3 : (3 : ℕ)^200 ≤ 2^317 := by
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  have hpow : (2 : ℕ)^(((M+L)*m)*200) ≤ 2^((S*m+W)*200+317*((L-A)*m)) := by
    calc
      _ = (2^((M+L)*m))^200 := pow_mul _ _ _
      _ ≤ (2^(S*m+W)*3^((L-A)*m))^200 := Nat.pow_le_pow_left hcancel 200
      _ = (2^(S*m+W))^200*(3^200)^((L-A)*m) := by
        rw [mul_pow, pow_right_comm 3 ((L-A)*m) 200]
      _ ≤ (2^(S*m+W))^200*(2^317)^((L-A)*m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  have hdiff : (L-A)*m+A*m = L*m := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  change 200*m*(M+L)+317*m*A ≤ 317*m*L+200*m*S+200*W
  calc
    _ = ((M+L)*m)*200+317*(A*m) := by ring
    _ ≤ ((S*m+W)*200+317*((L-A)*m))+317*(A*m) := Nat.add_le_add_right hexp _
    _ = ((S*m+W)*200)+317*((L-A)*m+A*m) := by ring
    _ = _ := by rw [hdiff]; ring

end SyracuseSparse

namespace SyracuseRotation.Cycle

/-- The exact forward bound before replacing the ternary factor by a dyadic one. -/
theorem forward_rate (C : Cycle) (i : ℕ) : 2^i * (C.X i+C.K) ≤ 2^C.B * 3^i := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, mul_one] using C.hlow
  | succ i ih =>
    calc
      _ = 2^i*(2*(C.X (i+1)+C.K)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2^i*(3*(C.X i+C.K)) := Nat.mul_le_mul_left _ (C.row_growth_sharp i)
      _ = 3*(2^i*(C.X i+C.K)) := by ring
      _ ≤ 3*(2^C.B*3^i) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

end SyracuseRotation.Cycle

/-!
# From the signed gap bound to a contradiction

Two incident labels are anchored. Their only possible interior mark at
late scales is at zero, so the remaining labels suffice for both gap
bounds used in the signed return obstruction.
-/

set_option autoImplicit false

namespace SyracuseSparse

open SyracuseRotation Filter

/-- Late anchored marks in the signed interior lie at zero. -/
private theorem anchored_at_zero {d : ℕ} (f : Family d) (T : Returns f.α) :
    ∀ᶠ n in Filter.atTop, ∀ i, anchored f.α (f.β i) →
      ∀ z, mark T n (f.β i) z → -1 < z → z < T.r n → z = 0 := by
  classical
  rw [Filter.eventually_all]
  intro i
  by_cases hi : anchored f.α (f.β i)
  · obtain ⟨h, l, hβ⟩ := hi
    filter_upwards [no_anchor T f.irrational_shift (f.β i) h l hβ,
      no_negative_anchor T f.irrational_shift (f.β i) h l hβ] with n hpos hneg
    intro _ z hmark hzlo hzhi
    rcases lt_trichotomy z 0 with hz | hz | hz
    · exact (hneg z hzlo hz hmark).elim
    · exact hz
    · exact (hpos z ⟨hz, hzhi, hmark⟩).elim
  · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)

/-- With at most three free labels, the signed first-gap bound is impossible on a tail. -/
theorem no_free_family {d : ℕ} (f : Family d) (T : Returns f.α) (W : Boundary f)
    (hf : ∀ᶠ n in Filter.atTop, ∀ a x : ℝ, 0 < a → a ≤ 1 → 0 < x → x ≤ T.r n →
      (∀ i z, mark T n (f.β i) z → -a < z → z < x → z = 0) →
      1+x ≤ rate*(1-a)) : False := by
  let s : Finset (Fin d) := {W.a, W.b}
  have ha : W.a ∉ ({W.b} : Finset (Fin d)) := by simpa using W.hab
  have hs : s.card = 2 := by simp [s, Finset.card_insert_of_notMem ha]
  have hc : (sᶜ).card ≤ 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
    exact Nat.sub_le_sub_right f.hd 2
  obtain ⟨cover, hcover⟩ := cover_complement W.a s hc
  have hlabels (i : Fin d) : anchored f.α (f.β i) ∨ ∃ j, cover j = i := by
    by_cases hi : i ∈ s
    · have h : i = W.a ∨ i = W.b := by simpa [s] using hi
      rcases h with rfl | rfl
      · exact Or.inl W.left
      · exact Or.inl W.right
    · exact Or.inr (hcover i hi)
  have hwidth : ∀ᶠ n in Filter.atTop, T.r n * T.e n ≤ 1 :=
    ((tendsto_order.mp (width_zero T)).2 1 zero_lt_one).mono (fun _ hn => hn.le)
  apply no_signed_marks T (fun j => f.β (cover j))
  filter_upwards [hwidth, f.ordinary_gap T, hf, anchored_at_zero f T] with n hn hg hfirst hanchor
  apply cover_from_gap T n (fun j => f.β (cover j)) hn
  · intro u v hu huv hv hempty
    apply hg u v hu huv hv
    intro i z hz huz hzv
    rcases hlabels i with hi | ⟨j, rfl⟩
    · have hz0 := hz.1
      have hzero := hanchor i hi z hz.2.2 (by linarith only [hz0]) hz.2.1
      linarith only [hzero, hz0]
    · exact hempty j z hz.2.2 huz hzv
  · intro a x ha0 ha1 hx0 hxR hempty
    apply hfirst a x ha0 ha1 hx0 hxR
    intro i z hz haz hzx
    rcases hlabels i with hi | ⟨j, rfl⟩
    · exact hanchor i hi z hz (by linarith only [ha1, haz]) (hzx.trans_le hxR)
    · exact hempty j z hz haz hzx

end SyracuseSparse

/-!
# Matching intervals near the distinguished row

When there is no interior candidate other than zero, the large row
accounts for every actual change in a slightly smaller interval.
The index and lift at the zero candidate must agree on the filter.
-/

set_option autoImplicit false

namespace SyracuseRotation.Boundary

open Filter SyracuseSparse

variable {d : ℕ} {f : Family d}

/-- At any fixed scale there is at most one changed row with limiting phase one. -/
theorem same_row (W : Boundary f) (T : Returns f.α) (n : ℕ)
    (hw : ∀ᶠ i in along, f.altered T n i (W.z i)) (y : ℕ → ℕ)
    (hy : Tendsto (fun i => (f.C i).frac (y i)) along (nhds 1))
    (ha : ∀ᶠ i in along, f.altered T n i (y i)) :
    ∀ᶠ i in along, y i = W.z i := by
  obtain ⟨r, j, u, hj, he, hp⟩ := f.limit_source T n W.z 1 W.hz hw
  obtain ⟨s, k, v, hk, hg, hq⟩ := f.limit_source T n y 1 hy ha
  obtain ⟨rfl, rfl, rfl⟩ := unique_zero f T W.a W.b W.h W.k W.hk W.l W.m
    W.ha W.hb (W.exhaust T) n r s j k u v hj hk he hg
  filter_upwards [hp, hq] with i hi hi'
  exact le_antisymm ((f.C i).frac_le.mp (hi'.trans hi.symm).le)
    ((f.C i).frac_le.mp (hi.trans hi'.symm).le)

/-- On an interval about the changed row, all other rows agree with their partners. -/
theorem punctured (W : Boundary f) (T : Returns f.α) (n : ℕ)
    (hw : ∀ᶠ i in along, f.altered T n i (W.z i)) (a x u v : ℝ)
    (hu : u < a) (hv : v < x)
    (hmiss : ∀ r z, mark T n (f.β r) z → -a < z → z < x → z = 0)
    (A M : ℕ → ℕ)
    (hA : Tendsto (fun i => (f.C i).frac (A i)) along (nhds (u*T.e n)))
    (hM : Tendsto (fun i => (f.C i).frac (M i)) along (nhds (v*T.e n))) :
    ∀ᶠ i in along, ∀ j, W.z i ≤ j+A i → j ≤ W.z i+M i →
      j ≠ W.z i → (f.C i).e j = (f.C i).e (j+f.offset T n i) := by
  by_contra h
  have hy : ∀ᶠ i in along, ∃ j, W.z i ≤ j+A i ∧ j ≤ W.z i+M i ∧
      j ≠ W.z i ∧ f.altered T n i j := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    push Not at hi
    exact hi
  obtain ⟨y, hy⟩ := select_rows _ hy
  have hle : ∀ᶠ i in along, (f.C i).frac (W.z i) ≤ (f.C i).frac (y i)+(f.C i).frac (A i) ∧
      (f.C i).frac (y i) ≤ (f.C i).frac (W.z i)+(f.C i).frac (M i) := by
    filter_upwards [hy] with i hi
    simp only [← Cycle.frac_add, Cycle.frac_le]
    exact ⟨hi.1, hi.2.1⟩
  have htop := (tendsto_order.mp (W.hz.add hM)).2 _ (lt_add_one (1+v*T.e n))
  obtain ⟨c, _, hc⟩ := along_limit (fun i => (f.C i).frac (y i)) 0 (1+v*T.e n+1)
    ((hle.and htop).mono fun i hi => ⟨(f.C i).frac_nonneg _, hi.1.2.trans hi.2.le⟩)
  have hlow := le_of_tendsto_of_tendsto W.hz (hc.add hA) (hle.mono fun _ hi => hi.1)
  have hhigh := le_of_tendsto_of_tendsto hc (W.hz.add hM) (hle.mono fun _ hi => hi.2)
  have halt := hy.mono (fun _ hi => hi.2.2.2)
  obtain ⟨r, j, l, hj, he, _⟩ := f.limit_source T n y c hc halt
  have hmark : mark T n (f.β r) ((c-1)/T.e n) := by
    refine ⟨j, l+1, hj, ?_⟩
    rw [div_mul_cancel₀ _ (T.he n).ne', he]
    push_cast
    ring
  have hzero := hmiss r _ hmark ((lt_div_iff₀ (T.he n)).mpr (by
    linarith only [hlow, mul_lt_mul_of_pos_right hu (T.he n)]))
    ((div_lt_iff₀ (T.he n)).mpr (by
      linarith only [hhigh, mul_lt_mul_of_pos_right hv (T.he n)]))
  have hcone := sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right (T.he n).ne')
  rw [hcone] at hc
  obtain ⟨_, hne, heq⟩ := (hy.and (W.same_row T n hw y hc halt)).exists
  exact hne.2.2.1 heq

end SyracuseRotation.Boundary

/-!
# Height bounds across the reference cut

After a shift crosses the reference cut, its partner rows are near the
initial low state. The dyadic and ternary height bounds transfer to
these rows by periodicity.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- The coarse forward height bound starting at the reference cut. -/
private theorem dyadic_height (C : Cycle) (i : ℕ) : C.X i+C.K ≤ 2^(C.B+i) := by
  calc
    _ ≤ 2^i*(C.X 0+C.K) := by simpa only [zero_add] using C.state_growth 0 i
    _ ≤ 2^i*2^C.B := Nat.mul_le_mul_left _ C.hlow
    _ = _ := by rw [← pow_add, Nat.add_comm i C.B]

/-- When the partner row crosses the cut, its forward distance is at most the lag. -/
theorem wrapped_bounds (C : Cycle) (z L : ℕ) (hz : z < C.p) (hwrap : C.p ≤ z+L) :
    C.e (z+L) ≤ C.B+L+2 ∧ C.X (z+1+L) ≤ 2^(C.B+L) ∧
      2^L * C.X (z+1+L) ≤ 2^C.B * 3^L ∧ C.e z ≤ C.B+C.p+2 := by
  let s := z+L-C.p
  have hs : s+1 ≤ L := by dsimp only [s]; omega
  have heq : s+C.p = z+L := by dsimp only [s]; omega
  have heq' : s+1+C.p = z+1+L := by omega
  have he : C.e (z+L) = C.e s := by simpa only [heq] using C.ep s
  have hx : C.X (z+1+L) = C.X (s+1) := by simpa only [heq'] using C.xp (s+1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he]
    have h := C.letter_cap s _ (dyadic_height C s)
    omega
  · rw [hx]
    exact (Nat.le_add_right _ _).trans
      ((dyadic_height C (s+1)).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [hx]
    calc
      2^L * C.X (s+1) = 2^(L-(s+1))*(2^(s+1)*C.X (s+1)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
      _ ≤ 2^(L-(s+1))*(2^(s+1)*(C.X (s+1)+C.K)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      _ ≤ 3^(L-(s+1))*(2^C.B*3^(s+1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (C.forward_rate (s+1))
      _ = 2^C.B*3^L := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hs]
  · have h := C.letter_cap z _ (dyadic_height C z)
    omega

/-- Scaling the original state's height by the letter difference stays dyadically bounded. -/
theorem scaled_bound (C : Cycle) (z L V : ℕ) (hz : z < C.p) (hwrap : C.p ≤ z+L)
    (hv : C.X (z+1) ≤ 2^V) :
    2^(C.e z-C.e (z+L))*C.X (z+1) ≤ 2^(C.B+C.p+2+V) := by
  have he := (C.wrapped_bounds z L hz hwrap).2.2.2
  have hdiff := (Nat.sub_le (C.e z) (C.e (z+L))).trans he
  calc
    _ ≤ 2^(C.B+C.p+2)*2^V :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdiff) hv
    _ = _ := (pow_add _ _ _).symm

end SyracuseRotation.Cycle

/-!
# The cost of matched rows around a large mismatch

The matched future and past give dyadic and ternary divisors of a
separated triple. The wrapped height bounds then give an exponent
inequality for the lengths of the two matched intervals.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

open SyracuseSparse

/-- The triple estimate bounds the total dyadic and ternary costs at a wrapped mismatch. -/
theorem frame_cost (C : Cycle) (m Q z L V A M : ℕ) (hm : 0 < m)
    (ht : ∀ X Y U a b k : ℕ, 0 < X → Q*X < Y → Q*Y < U → U = 2^k * X →
      2^a ∣ Y-X → 3^b ∣ U-Y → (2^a * 3^b)^m ≤ (X^2 * Y)^m * U)
    (hz : z < C.p) (hwrap : C.p ≤ z+L) (hbig : 2*(C.B+L+2)+Q < C.e z)
    (hv : C.X (z+1) ≤ 2^V) (hxy : C.X (z+1) < C.X (z+1+L))
    (ha : A ≤ L) (haz : A ≤ z) (hM : V+Q < M)
    (h : ∀ j, z ≤ j+A → j ≤ z+M → j ≠ z → C.e j = C.e (j+L)) :
    200*m*(M+L) + 317*m*A ≤ 317*m*L + 200*m*(2*V+C.B) + 200*(C.B+C.p+2+V) := by
  let X := C.X (z+1)
  let Y := C.X (z+1+L)
  let k := C.e z-C.e (z+L)
  let U := 2^k*X
  have hX : 0 < X := C.hx (z+1)
  obtain ⟨hletter, hY, hYrate, _⟩ := C.wrapped_bounds z L hz hwrap
  have hk : C.B+L+Q < k := by dsimp only [k]; omega
  have hd₂ : 2^M ∣ Y-X := C.future_dvd z L M hxy fun j hj hEnd =>
    h j (by omega) hEnd (by omega)
  have hd₃ : 3^A ∣ U-Y := (pow_dvd_pow (3 : ℕ) (Nat.le_succ A)).trans
    (C.past_dvd z L A haz (by omega) fun j hStart hj =>
      h j (by omega) (by omega) (by omega))
  have hpositive : 0 < Y-X := Nat.sub_pos_of_lt hxy
  have hYlower : 2^M ≤ Y := (Nat.le_of_dvd hpositive hd₂).trans (Nat.sub_le _ _)
  have hQ : Q ≤ 2^Q := Q.lt_two_pow_self.le
  have hsep₁ : Q*X < Y := by
    calc
      _ ≤ 2^Q*2^V := Nat.mul_le_mul hQ hv
      _ = 2^(V+Q) := by rw [← pow_add, Nat.add_comm Q V]
      _ < 2^M := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hM
      _ ≤ Y := hYlower
  have hsep₂ : Q*Y < U := by
    calc
      _ ≤ 2^Q*2^(C.B+L) := Nat.mul_le_mul hQ hY
      _ = 2^(C.B+L+Q) := by rw [← pow_add, Nat.add_comm Q]
      _ < 2^k := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hk
      _ ≤ U := by
        simpa only [U, mul_one] using Nat.mul_le_mul_left (2^k) (show 1 ≤ X from hX)
  have hU : U ≤ 2^(C.B+C.p+2+V) := C.scaled_bound z L V hz hwrap hv
  exact clear_triple m X Y U M A L V C.B _ hm ha hv hYrate hU
    (ht X Y U M A k hX hsep₁ hsep₂ rfl hd₂ hd₃)

end SyracuseRotation.Cycle

/-!
# The two states immediately after the large row

The partner wraps across the minimum. Every fixed late return thus
bounds the same post-mismatch state. The normalized bit length of
this state tends to zero.
-/

set_option autoImplicit false

namespace SyracuseRotation.Boundary

open Filter

variable {d : ℕ} {f : Family d}

/-- The weight of the large row dominates both forward height charges. -/
theorem dominant (W : Boundary f) (T : Returns f.α) (n : ℕ)
    (hs : T.e n < 1) (he : 2*T.e n < W.η) (Q : ℕ) :
    ∀ᶠ i in along, (f.C i).p ≤ W.z i+f.offset T n i ∧
      2*((f.C i).B+f.offset T n i+2)+Q < (f.C i).e (W.z i) := by
  have ht := f.offset_limit T n hs
  have hwrap := (tendsto_order.mp (W.hz.add ht)).1 1 (lt_add_of_pos_right _ (T.he n))
  have hb := ((tendsto_const_nhds (x := (2 : ℝ))).mul
    ((f.hB.add ht).add (f.constant_frac 2))).add (f.constant_frac Q)
  have hsmall := (tendsto_order.mp hb).2 W.η (by simpa only [zero_add, add_zero] using he)
  filter_upwards [W.heavy, hwrap, hsmall] with i hi hj hk
  constructor
  · apply (f.C i).frac_le.mp
    rw [Cycle.frac_period, Cycle.frac_add]
    exact hj.le
  · apply (f.C i).frac_lt.mp
    simp only [Cycle.frac_add, Cycle.frac_mul, Nat.cast_ofNat]
    exact hk.trans_le hi.2

/-- At a late return scale the distinguished row actually changes. -/
theorem changes (W : Boundary f) (T : Returns f.α) (n : ℕ)
    (hs : T.e n < 1) (he : 2*T.e n < W.η) :
    ∀ᶠ i in along, f.altered T n i (W.z i) := by
  filter_upwards [W.heavy, W.dominant T n hs he 0] with i hi hc
  have h := ((f.C i).wrapped_bounds (W.z i) (f.offset T n i) hi.1 hc.1).1
  unfold Family.altered
  omega

/-- The large row is the final changed row before the minimum. -/
theorem through_minimum (W : Boundary f) (T : Returns f.α) (n : ℕ)
    (hs : T.e n < 1) (he : 2*T.e n < W.η) :
    ∀ᶠ i in along, ∀ j, W.z i < j → j < (f.C i).p →
      (f.C i).e j = (f.C i).e (j+f.offset T n i) := by
  by_contra h
  have hx : ∀ᶠ i in along, ∃ j, W.z i < j ∧ j < (f.C i).p ∧ f.altered T n i j := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    push Not at hi
    exact hi
  obtain ⟨y, hy⟩ := select_rows _ hx
  have hlim : Tendsto (fun i => (f.C i).frac (y i)) along (nhds 1) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [(tendsto_order.mp W.hz).1 a ha, hy] with i hi hj
      exact hi.trans ((f.C i).frac_lt.mpr hj.1)
    · intro a ha
      filter_upwards [hy] with i hi
      exact (((f.C i).frac_lt.mpr hi.2.1).trans_eq (f.C i).frac_period).trans ha
  have heq := W.same_row T n (W.changes T n hs he) y hlim (hy.mono fun _ h => h.2.2)
  obtain ⟨_, hne, hsame⟩ := (hy.and heq).exists
  exact hne.1.ne hsame.symm

/-- Strict order at the wrapped minimum propagates back to the cut following the large row. -/
theorem state_lt (W : Boundary f) (T : Returns f.α) (n : ℕ)
    (hs : T.e n < 1) (he : 2*T.e n < W.η) :
    ∀ᶠ i in along, (f.C i).X (W.z i+1) < (f.C i).X (W.z i+1+f.offset T n i) := by
  filter_upwards [W.heavy, f.offset_proper T n hs, W.through_minimum T n hs he]
    with i hi ho hc
  exact (f.C i).lower_after _ _ hi.1 ho.1 ho.2 (f.hmin i) hc

/-- Bits needed by the same post-mismatch numerator at all scales. -/
def bits (W : Boundary f) (i : ℕ) : ℕ :=
  Nat.clog 2 ((f.C i).X (W.z i+1))

/-- Arbitrarily small fixed returns bound the normalized bit length by arbitrarily little. -/
theorem bits_limit (W : Boundary f) (T : Returns f.α) :
    Tendsto (fun i => (f.C i).frac (W.bits i)) along (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha => Eventually.of_forall fun i => ha.trans_le ((f.C i).frac_nonneg _)
  · intro a ha
    obtain ⟨n, hn⟩ := ((tendsto_order.mp T.hzero).2 (min 1 (min (W.η/2) a))
      (lt_min zero_lt_one (lt_min (half_pos W.hη) ha))).exists
    obtain ⟨hs, hmin⟩ := lt_min_iff.mp hn
    obtain ⟨hη, hlt⟩ := lt_min_iff.mp hmin
    have he : 2*T.e n < W.η := by linarith only [hη]
    have hu := (tendsto_order.mp (f.hB.add (f.offset_limit T n hs))).2 a (by rwa [zero_add])
    filter_upwards [hu, W.heavy, W.dominant T n hs he 0, W.state_lt T n hs he]
      with i hi hw hd hxy
    have hb := ((f.C i).wrapped_bounds (W.z i) (f.offset T n i) hw.1 hd.1).2.1
    have ht : W.bits i ≤ (f.C i).B+f.offset T n i :=
      Nat.clog_le_of_le_pow (hxy.le.trans hb)
    apply ((f.C i).frac_le.mpr ht).trans_lt
    rw [Cycle.frac_add]
    exact hi

end SyracuseRotation.Boundary

/-!
# Passing the integer product inequality to a signed gap

The factor at infinity contributes one unit of normalized height.
The power parameter from the three-place theorem makes that unit
negligible. Shrinking the open interval avoids any loss at its ends.
-/

set_option autoImplicit false

namespace SyracuseRotation.Boundary

open Filter

variable {d : ℕ} {f : Family d}

/-- A real number with all positive natural multiples bounded above is nonpositive. -/
private theorem bounded_multiples (y : ℝ) (h : ∀ m : ℕ, 0 < m → (m : ℝ)*y ≤ 200) :
    y ≤ 0 := by
  by_contra! hy
  obtain ⟨m, hm⟩ := exists_nat_gt (200/y)
  have hm' : 0 < m := by
    exact_mod_cast (show (0 : ℝ) < m from (by positivity : 0 < 200/y).trans hm)
  exact (not_le_of_gt ((div_lt_iff₀ hy).mp hm)) (h m hm')

/-- Normalize the integer estimate at a fixed comparison scale, then let the power grow. -/
theorem limit_cost (W : Boundary f) (T : Returns f.α) (n : ℕ) (hs : T.e n < 1)
    (u v : ℝ) (A M : ℕ → ℕ)
    (hA : Tendsto (fun i => (f.C i).frac (A i)) along (nhds (u*T.e n)))
    (hM : Tendsto (fun i => (f.C i).frac (M i)) along (nhds (v*T.e n)))
    (hc : ∀ m : ℕ, 0 < m → ∀ᶠ i in along,
      200*m*(M i+f.offset T n i) + 317*m*A i ≤
      317*m*f.offset T n i + 200*m*(2*W.bits i+(f.C i).B) +
        200*((f.C i).B+(f.C i).p+2+W.bits i)) :
    1+v ≤ rate*(1-u) := by
  have hL := f.offset_limit T n hs
  have hV := W.bits_limit T
  have hreal :
      (200*(1+v)-317*(1-u))*T.e n ≤ 0 := by
    apply bounded_multiples
    intro m hm
    have h₁ := ((tendsto_const_nhds (x := 200*(m : ℝ))).mul (hM.add hL)).add
      ((tendsto_const_nhds (x := 317*(m : ℝ))).mul hA)
    have h₂ := (((tendsto_const_nhds (x := 317*(m : ℝ))).mul hL).add
      ((tendsto_const_nhds (x := 200*(m : ℝ))).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hV).add f.hB))).add
      ((tendsto_const_nhds (x := (200 : ℝ))).mul
        (((f.hB.add (tendsto_const_nhds (x := (1 : ℝ)))).add (f.constant_frac 2)).add hV))
    have h := le_of_tendsto_of_tendsto h₁ h₂ (by
      filter_upwards [hc m hm] with i hi
      have hn := (f.C i).frac_le.mpr hi
      simp only [Cycle.frac_add, Cycle.frac_mul, Cycle.frac_period, Nat.cast_mul,
        Nat.cast_ofNat] at hn
      exact hn)
    linarith only [h]
  have h := nonpos_of_mul_nonpos_left hreal (T.he n)
  unfold rate
  linarith only [h]

/-- The estimate on all strictly shorter intervals implies the endpoint estimate. -/
theorem exhaust_gap (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (h : ∀ u v : ℝ, 0 < u → u < a → 0 < v → v < x → 1+v ≤ rate*(1-u)) :
    1+x ≤ rate*(1-a) := by
  by_contra! hbad
  let e := min (min (a/2) (x/2)) ((1+x-rate*(1-a))/4)
  have he : 0 < e := lt_min (lt_min (half_pos ha) (half_pos hx))
    (div_pos (sub_pos.mpr hbad) (by norm_num))
  have he1 : e ≤ a/2 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e ≤ x/2 := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : e ≤ (1+x-rate*(1-a))/4 := min_le_right _ _
  have h' := h (a-e) (x-e) (by linarith only [ha, he1]) (by linarith only [he])
    (by linarith only [hx, he2]) (by linarith only [he])
  unfold rate at h' he3
  linarith only [h', he, he3]

end SyracuseRotation.Boundary

/-!
# Five changed letters at large order

The subspace theorem supplies a fixed power estimate for separated
triples. Apply it at every fixed late scale and then use the signed
transition obstruction to exclude all limiting families.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter SyracuseSparse

/-- At late scales both gaps at the origin satisfy one combined growth inequality. -/
theorem Boundary.first_gap {d : ℕ} {f : Family d} (W : Boundary f) (T : Returns f.α)
    (ht : triple_estimate) :
    ∀ᶠ n in Filter.atTop, ∀ a x : ℝ, 0 < a → a ≤ 1 → 0 < x → x ≤ T.r n →
      (∀ i z, mark T n (f.β i) z → -a < z → z < x → z = 0) →
      1+x ≤ rate*(1-a) := by
  filter_upwards [(tendsto_order.mp T.hzero).2 1 zero_lt_one,
    (tendsto_order.mp T.hzero).2 (W.η/2) (half_pos W.hη)] with n hs hh
  have he : 2*T.e n < W.η := by linarith only [hh]
  intro a x ha ha' hx _ hmiss
  apply exhaust_gap a x ha hx
  intro u v hu hua hv hvx
  obtain ⟨A, hA⟩ := f.approximate_cut (u*T.e n) (mul_pos hu (T.he n)).le
  obtain ⟨M, hM⟩ := f.approximate_cut (v*T.e n) (mul_pos hv (T.he n)).le
  have hm := W.punctured T n (W.changes T n hs he) a x u v hua hvx hmiss A M hA hM
  have hsmall : u*T.e n < T.e n := mul_lt_of_lt_one_left (T.he n) (hua.trans_le ha')
  have hal := hA.eventually_lt (f.offset_limit T n hs) hsmall
  have haz := hA.eventually_lt W.hz (hsmall.trans hs)
  apply W.limit_cost T n hs u v A M hA hM
  intro m hp
  obtain ⟨Q, _, hQ⟩ := ht m hp
  have hhigh := ((W.bits_limit T).add (f.constant_frac Q)).eventually_lt hM (by
    rw [zero_add]
    exact mul_pos hv (T.he n))
  filter_upwards [W.heavy, W.dominant T n hs he Q, W.state_lt T n hs he,
    hal, haz, hhigh, hm] with i hi hd hxy hl hz hq h
  apply (f.C i).frame_cost m Q (W.z i) (f.offset T n i) (W.bits i)
    (A i) (M i) hp hQ hi.1 hd.1 hd.2 (Nat.le_pow_clog (by decide : 1 < 2) _)
    hxy ((f.C i).frac_lt.mp hl).le ((f.C i).frac_lt.mp hz).le _ h
  apply (f.C i).frac_lt.mp
  rw [Cycle.frac_add]
  exact hq

/-- The three-place product estimate rules out every small-height family. -/
theorem no_five_family {d : ℕ} (ht : triple_estimate) (f : Family d) : False := by
  obtain ⟨T⟩ := exists_returns f.α f.interior.1 f.interior.2 f.irrational_shift
  obtain ⟨W⟩ := f.boundary T
  exact no_free_family f T W (W.first_gap T ht)

/-- For five changes, bounded order or linear height follows from the product estimate. -/
theorem five_order (ht : triple_estimate) :
    ∃ N : ℕ, ∀ (C : Cycle) (t : ℕ), C.feasible t 5 →
      N < C.order t → C.p < (N+1)*C.B := by
  by_contra! h
  obtain ⟨F⟩ := family_of_laps 5 (by decide) le_rfl h
  exact no_five_family ht F

/-- The rational p-adic subspace theorem suffices for the five-change dichotomy. -/
theorem five_of_subspace (hs : subspace) :
    ∃ N : ℕ, ∀ (C : Cycle) (t : ℕ), C.feasible t 5 →
      N < C.order t → C.p < (N+1)*C.B :=
  five_order (triples_of_subspace hs)

end SyracuseRotation

/-!
# Common columns and spacing of states

Primitivity gives at least one exceptional column. A common stretch of
columns makes the ternary valuation of the difference grow along any
two representatives, including when the stretch crosses the cut.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- The columns with a representative whose letter differs from the first one. -/
def marks (w : List ℕ) (a g : ℕ) : Finset ℕ :=
  (Finset.range g).filter fun i =>
    ∃ k ∈ Finset.range w.length, i+k*g < w.length ∧
      letter w (a+(i+k*g)) ≠ letter w (a+i)

/-- Taking the residue of the offset from a cut leaves its letter unchanged. -/
private theorem spacing_letter_mod (w : List ℕ) (a x : ℕ) :
    letter w (a + x % w.length) = letter w (a + x) := by
  simp only [letter, Nat.add_mod_mod]

/-- A common column has the same letter at every representative. -/
private theorem common_column_letter (w : List ℕ) (a g x : ℕ) (hg : 0 < g)
    (hp : 0 < w.length) (hd : g ∣ w.length) (h : x % g ∉ marks w a g) :
    letter w (a + x) = letter w (a + x % g) := by
  let y := x % w.length
  let k := y / g
  have hy : y < w.length := Nat.mod_lt _ hp
  have hmod : y % g = x % g := Nat.mod_mod_of_dvd _ hd
  have hdecomp : x % g + k * g = y := by
    rw [← hmod, Nat.mul_comm k g]
    exact Nat.mod_add_div y g
  have hk : k < w.length := (Nat.div_le_self _ _).trans_lt hy
  by_contra hletter
  apply h
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hg),
    k, Finset.mem_range.mpr hk, ?_, ?_⟩
  · rw [hdecomp]
    exact hy
  · rw [hdecomp, spacing_letter_mod]
    exact hletter

/-- A proper positive divisor of a primitive word has an exceptional column. -/
theorem marks_nonempty (w : List ℕ) (a g : ℕ) (hg : 0 < g) (hlt : g < w.length)
    (hd : g ∣ w.length)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) :
    (marks w a g).Nonempty := by
  have hp := hg.trans hlt
  by_contra hempty
  have hclear (j : ℕ) : j % g ∉ marks w a g := fun hj => hempty ⟨_, hj⟩
  have hshift (j : ℕ) : letter w (a + (j + g)) = letter w (a + j) := by
    rw [common_column_letter w a g (j + g) hg hp hd (hclear _),
      common_column_letter w a g j hg hp hd (hclear _), Nat.add_mod_right]
  have hrot : w.rotate (a + g) = w.rotate a := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro j _ _
    have h := hshift j
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, show j + (a + g) = a + (j + g) by omega,
      Nat.add_comm j a] using h
  apply hprim g hg hlt
  apply List.rotate_injective a
  change (w.rotate g).rotate a = w.rotate a
  rw [List.rotate_rotate, Nat.add_comm g a]
  exact hrot

/-- The rows leading to the chosen cut have the same column in every copy. -/
private theorem preceding_column_residue {p g i n : ℕ} (hg : g ≤ p) (hd : g ∣ p)
    (hn : n ≤ g) (k j : ℕ) :
    (i + k * g + (p - n) + j) % g = (i + g - n + j) % g := by
  obtain ⟨q, hq⟩ := Nat.dvd_sub hd (dvd_refl g)
  have hindex : i + k * g + (p - n) + j = (i + g - n + j) + g * (k + q) := by
    rw [Nat.mul_add, Nat.mul_comm g k, ← hq]
    omega
  rw [hindex, Nat.add_mul_mod_self_left]

/-- Two different states after `n` common columns require one state at least `2 * 3^n`. -/
theorem spacing (w : List ℕ) (a g K : ℕ) (X : ℕ → ℕ)
    (hg : 0 < g) (hlt : g < w.length) (hd : g ∣ w.length)
    (hpos : ∀ e ∈ w, 0 < e)
    (hper : ∀ j, X (j+w.length) = X j)
    (hodd : ∀ j, X j % 2 ≠ 0)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K)
    (hneq : ∀ j t, 0 < t → t < w.length → X j ≠ X (j+t))
    (i n k l : ℕ) (hi : i < g) (hn : n ≤ g)
    (hk : i+k*g < w.length) (hl : i+l*g < w.length) (hkl : k ≠ l)
    (hclear : ∀ j < n, (i+g-n+j)%g ∉ marks w a g) :
    2 * 3^n ≤ max (X (a+(i+k*g))) (X (a+(i+l*g))) := by
  have hp : 0 < w.length := (Nat.zero_le i).trans_lt (hi.trans hlt)
  let start (m : ℕ) := i + m * g + (w.length - n)
  let x (j : ℕ) := X (a + (start k + j))
  let y (j : ℕ) := X (a + (start l + j))
  let bad (j : ℕ) := decide (letter w (a + (start k + j)) ≠ letter w (a + (start l + j)))
  have hperiod (m j : ℕ) : X (a + (start m + (j + w.length))) = X (a + (start m + j)) := by
    rw [show a + (start m + (j + w.length)) = (a + (start m + j)) + w.length by omega, hper]
  have hxy (j : ℕ) : x j ≠ y j := by
    let base := a + i + (w.length - n) + j
    have hindex (m : ℕ) : a + (start m + j) = base + m * g := by
      dsimp only [start, base]
      omega
    have hordered {d e : ℕ} (hde : d < e) (he : e < w.length) : X (base + d) ≠ X (base + e) := by
      rw [show base + e = (base + d) + (e - d) by omega]
      exact hneq _ _ (by omega) (by omega)
    change X (a + (start k + j)) ≠ X (a + (start l + j))
    rw [hindex k, hindex l]
    rcases lt_or_gt_of_ne hkl with hlt' | hgt'
    · exact hordered (Nat.mul_lt_mul_of_pos_right hlt' hg) (by omega)
    · exact (hordered (Nat.mul_lt_mul_of_pos_right hgt' hg) (by omega)).symm
  have he (j : ℕ) : 0 < letter w j := by
    rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
    exact hpos _ (List.getElem_mem _)
  have hrows (j : ℕ) (hb : bad j = false) : ∃ e : ℕ, 0 < e ∧
      2^e * x (j+1) = 3*x j + K ∧ 2^e * y (j+1) = 3*y j + K := by
    have hsame : letter w (a + (start k + j)) = letter w (a + (start l + j)) := by
      simpa only [bad, decide_eq_false_iff_not, not_not] using hb
    refine ⟨_, he (a + (start k + j)), ?_, ?_⟩
    · simpa only [x, Nat.add_assoc] using hrow (a + (start k + j))
    · rw [hsame]
      simpa only [y, Nat.add_assoc] using hrow (a + (start l + j))
  obtain ⟨u, v, hu, _, hprod, hstep⟩ := valuation_tracks_add K w.length x y bad
    (hperiod k) (hperiod l) (fun j => ⟨hodd _, hodd _⟩) hxy hrows
  have hmatch (j : ℕ) (hj : j < n) : bad j = false := by
    have hboth (m : ℕ) : letter w (a + (start m + j)) = letter w (a + (i+g-n+j)%g) := by
      have hc : (start m + j) % g = (i+g-n+j)%g := preceding_column_residue hlt.le hd hn m j
      rw [← hc]
      exact common_column_letter w a g (start m + j) hg hp hd (by rw [hc]; exact hclear j hj)
    simpa only [bad, decide_eq_false_iff_not, not_not] using (hboth k).trans (hboth l).symm
  have hv (j : ℕ) (hj : j ≤ n) : j ≤ v j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := (hstep j (hmatch j (by omega))).2
      have hprev := ih (by omega)
      omega
  have hfinish (m : ℕ) : X (a + (start m + n)) = X (a + (i + m * g)) := by
    have heq : a + (start m + n) = (a + (i + m * g)) + w.length := by
      dsimp only [start]
      omega
    rw [heq, hper]
  calc
    2 * 3^n ≤ 2^(u n) * 3^(v n) := by
      have htwo : (2 : ℕ)^1 ≤ 2^(u n) := Nat.pow_le_pow_right (by decide) (hu n)
      rw [pow_one] at htwo
      exact Nat.mul_le_mul htwo (Nat.pow_le_pow_right (by decide) (hv n le_rfl))
    _ ≤ max (x n) (y n) := hprod n
    _ = _ := congrArg₂ max (hfinish k) (hfinish l)

end SyracuseColumns

/-!
# Disagreements along translation tracks

The lag visits every representative of a column modulo its gcd with the
period. A nonconstant column has a departure from each of two different
letter values, and distinct columns contribute disjoint sets of departures.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- A multiple of the gcd is reached in fewer than `p` steps of lag `t` modulo `p`. -/
theorem reach_column {p t g : ℕ} (hp : 0 < p) (hd : Nat.gcd t p = g) (i k : ℕ) :
    ∃ m < p, Nat.ModEq p (i + m*t) (i + k*g) := by
  let u : ℤ := (k : ℤ) * Nat.gcdA t p
  let m : ℕ := (u % (p : ℤ)).toNat
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hm : (m : ℤ) = u % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hlt : (m : ℤ) < p := hm ▸ Int.emod_lt_of_pos u hp'
  have hbez : (g : ℤ) = (t : ℤ) * Nat.gcdA t p + (p : ℤ) * Nat.gcdB t p := by
    rw [← hd]
    exact Nat.gcd_eq_gcd_ab t p
  have hu : u % (p : ℤ) + (p : ℤ) * (u / (p : ℤ)) = u := by
    simpa only [mul_comm] using Int.emod_add_ediv_mul u (p : ℤ)
  have hclock : (k : ℤ)*g = (m : ℤ)*t + (p : ℤ)*(u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p) := by
    calc
      _ = u*t + (p : ℤ)*((k : ℤ)*Nat.gcdB t p) := by rw [hbez]; dsimp only [u]; ring
      _ = _ := by
        rw [hm]
        conv_lhs => rw [← hu]
        ring
  refine ⟨m, by exact_mod_cast hlt, Nat.modEq_iff_dvd.mpr
    ⟨u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p, ?_⟩⟩
  push_cast
  rw [hclock]
  ring

/-- A path whose endpoint differs from its start has an edge leaving the starting value. -/
private theorem first_letter_exit (f : ℕ → ℕ) (n : ℕ) (h : f 0 ≠ f n) :
    ∃ j < n, f j = f 0 ∧ f j ≠ f (j+1) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases hstart : f 0 = f n
    · exact ⟨n, Nat.lt_succ_self n, hstart.symm, fun he => h (hstart.trans he)⟩
    · obtain ⟨j, hj, hvalue, hchange⟩ := ih hstart
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hvalue, hchange⟩

/-- Congruent offsets from a cut have the same letter in the periodic word. -/
private theorem changes_letter_congr (w : List ℕ) (a : ℕ) {x y : ℕ}
    (h : Nat.ModEq w.length x y) : letter w (a+x) = letter w (a+y) := by
  exact congrArg (fun r => w.getD r 0) (h.add_left a)

/-- Each exceptional column contributes at least two disagreements at lag `t`. -/
theorem twice_marks (w : List ℕ) (a g t : ℕ) (hg : 0 < g) (ht : t < w.length)
    (hd : Nat.gcd t w.length = g) :
    2 * (marks w a g).card ≤ distance w t := by
  have hdivp : g ∣ w.length := hd ▸ Nat.gcd_dvd_right t w.length
  have hdivt : g ∣ t := hd ▸ Nat.gcd_dvd_left t w.length
  have hp := hg.trans_le (Nat.le_of_dvd ((Nat.zero_le t).trans_lt ht) hdivp)
  let D := (Finset.range w.length).filter (fun u => differs w t (a+u))
  let F (i : ℕ) := D.filter (fun u => u % g = i)
  have hcards : ∀ i ∈ marks w a g, 2 ≤ (F i).card := by
    intro i hmark
    obtain ⟨hi, k, _, _, hmark'⟩ := Finset.mem_filter.mp hmark
    have hil : i < g := Finset.mem_range.mp hi
    obtain ⟨m, hm, hreach⟩ := reach_column hp hd i k
    let f (j : ℕ) := letter w (a + (i+j*t))
    let r (j : ℕ) := (i+j*t) % w.length
    have hadd (j : ℕ) : Nat.ModEq w.length (i+j*t) (r j) := by
      change (i+j*t) % w.length = (r j) % w.length
      simp only [r, Nat.mod_mod]
    have hvalue (j : ℕ) : f j = letter w (a+r j) := changes_letter_congr w a (hadd j)
    have hstarts : f 0 = letter w (a+i) := by simp only [f, Nat.zero_mul, Nat.add_zero]
    have hends : f 0 ≠ f m := by
      rw [hstarts, show f m = letter w (a+(i+k*g)) from changes_letter_congr w a hreach]
      exact hmark'.symm
    have hloop : f w.length = f 0 := by
      rw [hstarts]
      have hz : Nat.ModEq w.length (w.length*t) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      exact changes_letter_congr w a (by simpa only [Nat.add_zero] using hz.add_left i)
    have hback : f (m+0) ≠ f (m+(w.length-m)) := by
      rw [Nat.add_zero, Nat.add_sub_of_le hm.le, hloop]
      exact hends.symm
    obtain ⟨j, _, hj, hjchange⟩ := first_letter_exit f m hends
    obtain ⟨l, _, hl, hlchange⟩ := first_letter_exit (fun j => f (m+j)) (w.length-m) hback
    have hl' : f (m+l) = f m := by simpa only [Nat.add_zero] using hl
    have hlchange' : f (m+l) ≠ f (m+l+1) := by simpa only [Nat.add_assoc] using hlchange
    have hmem (z : ℕ) (hz : f z ≠ f (z+1)) : r z ∈ F i := by
      have hcolumn : r z % g = i := by
        have hmul : g ∣ z*t := dvd_mul_of_dvd_right hdivt z
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ hdivp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hmul,
          Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hil]
      have hnext : f (z+1) = letter w (a+r z+t) := by
        simpa only [f, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
          changes_letter_congr w a ((hadd z).add_right t)
      have hchange : letter w (a+r z) ≠ letter w (a+r z+t) := by
        rw [← hvalue z, ← hnext]
        exact hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), decide_eq_true hchange⟩,
          hcolumn⟩
    have hdistinct : r j ≠ r (m+l) := by
      intro hr
      apply hends
      rw [← hj, ← hl', hvalue j, hvalue (m+l), hr]
    have hsubset : ({r j, r (m+l)} : Finset ℕ) ⊆ F i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hmem j hjchange
      · exact hmem (m+l) hlchange'
    simpa [hdistinct] using Finset.card_le_card hsubset
  have hdisjoint : (↑(marks w a g) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
  have hsubset : (marks w a g).biUnion F ⊆ D := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hui).1
  calc
    2 * (marks w a g).card = ∑ _i ∈ marks w a g, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ marks w a g, (F i).card := Finset.sum_le_sum hcards
    _ = ((marks w a g).biUnion F).card := (Finset.card_biUnion hdisjoint).symm
    _ ≤ D.card := Finset.card_le_card hsubset
    _ = distance w t := distance_translate w t a

end SyracuseColumns

/-!
# The joint cost of matched past and future rows

The two divisors of a paired difference give a mixed-power lower bound.
The positive denominator gives a strict upper bound from the forward
height estimate at either cut.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A state at or before a reference index has a strict scaled height bound. -/
private theorem scaled_height_lt (C : Cycle) (i N : ℕ) (hi : i ≤ N) :
    2^N * C.X i < 2^C.B * 3^N := by
  let k := N-i
  have hsplit : i+k = N := Nat.add_sub_of_le hi
  have hstrict : 2^i * C.X i < 2^C.B * 3^i := by
    have h := Nat.mul_lt_mul_of_pos_left (by have := C.hK; omega : C.X i < C.X i+C.K)
      (by positivity : 0 < (2 : ℕ)^i)
    exact h.trans_le (C.forward_rate i)
  calc
    _ = 2^k * (2^i * C.X i) := by rw [← hsplit, pow_add]; ac_rfl
    _ < 2^k * (2^C.B * 3^i) := Nat.mul_lt_mul_of_pos_left hstrict (by positivity)
    _ ≤ 3^k * (2^C.B * 3^i) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) k)
    _ = _ := by rw [mul_left_comm, ← pow_add, Nat.add_comm k i, hsplit]

/-- Matched past and future rows incur a strict joint charge at the comparison cuts. -/
theorem joint_cost (C : Cycle) (x L l j N : ℕ) (hL : 0 < L) (hl : L < C.p)
    (hh : l ≤ C.p) (hn : x+L ≤ N) (hle : l ≤ N)
    (h : ∀ i, C.p+x-l ≤ i → i < C.p+x+j → C.e i = C.e (i+L)) :
    200*(j+1)+317*l < 200*C.B+117*N := by
  have hlow := C.joint_lower (C.p+x) L l j (hh.trans (Nat.le_add_right _ _)) hL hl h
  have hleft : C.X (C.p+x) = C.X x := by
    rw [Nat.add_comm C.p x, C.xp]
  have hright : C.X (C.p+x+L) = C.X (x+L) := by
    rw [show C.p+x+L = (x+L)+C.p by omega, C.xp]
  rw [hleft, hright] at hlow
  have hupper : 2^N * Nat.dist (C.X x) (C.X (x+L)) < 2^C.B * 3^N := by
    rcases le_total (C.X x) (C.X (x+L)) with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt (C.scaled_height_lt (x+L) N hn)
    · rw [Nat.dist_eq_sub_of_le_right hyx]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
        (C.scaled_height_lt x N (by omega))
  have hmix : (2 : ℕ)^(N+(j+1)) * 3^l < 2^C.B * 3^N := by
    rw [pow_add, mul_assoc]
    exact (Nat.mul_le_mul_left _ hlow).trans_lt hupper
  have hsplit : (3 : ℕ)^N = 3^l * 3^(N-l) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hcancel : (2 : ℕ)^(N+(j+1)) < 2^C.B * 3^(N-l) := by
    apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < (3 : ℕ)^l)).mp
    rw [hsplit] at hmix
    calc
      _ = 2^(N+(j+1)) * 3^l := by ac_rfl
      _ < 2^C.B * (3^l * 3^(N-l)) := hmix
      _ = _ := by ac_rfl
  have h3 : (3 : ℕ)^200 ≤ 2^317 := by
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  have hpow : (2 : ℕ)^((N+(j+1))*200) < 2^(C.B*200+317*(N-l)) := by
    calc
      _ = (2^(N+(j+1)))^200 := pow_mul _ _ _
      _ < (2^C.B * 3^(N-l))^200 := Nat.pow_lt_pow_left hcancel (by decide)
      _ = (2^C.B)^200 * (3^200)^(N-l) := by
        rw [mul_pow, pow_right_comm 3 (N-l) 200]
      _ ≤ (2^C.B)^200 * (2^317)^(N-l) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  omega

/-- Matching only the future already forces a strict forward cost. -/
theorem forward_cost (C : Cycle) (x L j : ℕ) (hL : 0 < L) (hl : L < C.p)
    (h : ∀ i, x ≤ i → i < x+j → C.e i = C.e (i+L)) :
    200*(j+1) < 200*C.B+117*(x+L) := by
  have hperiod (i : ℕ) (hi : C.p+x-0 ≤ i) (hij : i < C.p+x+j) : C.e i = C.e (i+L) := by
    have hleft : i-C.p+C.p = i := Nat.sub_add_cancel (by omega)
    have hright : (i-C.p+L)+C.p = i+L := by omega
    have he := C.ep (i-C.p)
    have he' := C.ep (i-C.p+L)
    rw [hleft] at he
    rw [hright] at he'
    exact he.trans ((h _ (by omega) (by omega)).trans he'.symm)
  simpa only [Nat.mul_zero, Nat.add_zero] using
    C.joint_cost x L 0 j (x+L) hL hl (Nat.zero_le _) le_rfl (Nat.zero_le _) hperiod

end SyracuseRotation.Cycle

/-!
# Counting departures in exceptional columns

Each letter occurring in a nonconstant column has a changed source in
that column. Counting these sources gives an extra departure whenever a
column contains three distinct letters.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- The residues of changed sources modulo the column width. -/
def exceptions (C : Cycle) (t g : ℕ) : Finset ℕ :=
  (C.changes t).image (fun z => z % g)

/-- Changed sources in a specified column. -/
private def departures (C : Cycle) (t g i : ℕ) : Finset ℕ :=
  (C.changes t).filter (fun z => z % g = i)

/-- Congruent cuts modulo the period have equal letters. -/
private theorem periodic_letter_eq (C : Cycle) {x y : ℕ} (h : Nat.ModEq C.p x y) :
    C.e x = C.e y := by
  rw [← C.letter_mod x, ← C.letter_mod y, show x%C.p = y%C.p from h]

/-- From any cut, positive-lag steps reach the letter at any cut in the same column. -/
private theorem column_reaches (C : Cycle) (t g x y : ℕ)
    (hd : Nat.gcd t C.p = g) (hxy : Nat.ModEq g x y) :
    ∃ k : ℕ, C.e (x+k*t) = C.e y := by
  have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
  let u := y+x*C.p
  have hxu : x ≤ u := by
    have hh := Nat.mul_le_mul_left x (show 1 ≤ C.p from C.hp)
    rw [mul_one] at hh
    exact hh.trans (Nat.le_add_left _ _)
  have hup : Nat.ModEq C.p u y := by
    have hh : Nat.ModEq C.p (x*C.p) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa only [u, Nat.add_zero] using hh.add_left y
  have hxu' : Nat.ModEq g x u := hxy.trans (hup.of_dvd hgp).symm
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' hxu).mp hxu'
  have hu : x+l*g = u := by
    rw [Nat.mul_comm l g, ← hl, Nat.add_sub_of_le hxu]
  obtain ⟨k, _, hk⟩ := SyracuseColumns.reach_column C.hp hd x l
  exact ⟨k, C.periodic_letter_eq ((hu ▸ hk).trans hup)⟩

/-- A walk ending at a different letter has a departure from its initial letter. -/
private theorem walk_departure (f : ℕ → ℕ) (m : ℕ) (h : f 0 ≠ f m) :
    ∃ i < m, f i = f 0 ∧ f i ≠ f (i+1) := by
  induction m with
  | zero => exact (h rfl).elim
  | succ m ih =>
    by_cases he : f 0 = f m
    · exact ⟨m, Nat.lt_succ_self m, he.symm, fun hh => h (he.trans hh)⟩
    · obtain ⟨i, hi, hv, hd⟩ := ih he
      exact ⟨i, by omega, hv, hd⟩

/-- Adding the lag stays in the same column. -/
private theorem lag_column (C : Cycle) (t g x : ℕ) (hd : Nat.gcd t C.p = g) :
    (x+t)%g = x%g := by
  have hgt : g ∣ t := hd ▸ Nat.gcd_dvd_left t C.p
  have he := (Nat.modEq_zero_iff_dvd.mpr hgt).add_left x
  simpa only [Nat.ModEq, Nat.add_zero] using he

/-- A letter in a nonconstant column has a departure representative in one lap. -/
private theorem letter_departure (C : Cycle) (t g x y : ℕ)
    (hd : Nat.gcd t C.p = g) (hxy : x%g = y%g) (hne : C.e x ≠ C.e y) :
    ∃ w ∈ C.departures t g (x%g), C.e w = C.e x := by
  obtain ⟨m, hm⟩ := C.column_reaches t g x y hd hxy
  let f (i : ℕ) := C.e (x+i*t)
  have hstart : f 0 = C.e x := by simp [f]
  have hend : f 0 ≠ f m := by
    change f 0 ≠ C.e (x+m*t)
    rwa [hstart, hm]
  obtain ⟨j, _, hj, hchange⟩ := walk_departure f m hend
  let w := (x+j*t)%C.p
  have hw : Nat.ModEq C.p (x+j*t) w := by simp [Nat.ModEq, w]
  have hval : f j = C.e w := C.periodic_letter_eq hw
  have hnext : f (j+1) = C.e (w+t) := by
    simpa only [f, Nat.succ_mul, ← Nat.add_assoc] using C.periodic_letter_eq (hw.add_right t)
  have hbranch : C.e w ≠ C.e (w+t) := by
    rwa [hval, hnext] at hchange
  have hcol : w%g = x%g := by
    have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
    have hgt : g ∣ t := hd ▸ Nat.gcd_dvd_left t C.p
    have ht := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hgt j)).add_left x
    exact (hw.of_dvd hgp).symm.trans (by simpa only [Nat.add_zero] using ht)
  refine ⟨w, Finset.mem_filter.mpr ⟨?_, hcol⟩, hval.symm.trans (hj.trans hstart)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ C.hp), hbranch⟩

/-- An exceptional column has at least two changed sources. -/
private theorem two_departures (C : Cycle) (t g i : ℕ) (hd : Nat.gcd t C.p = g)
    (hi : i ∈ C.exceptions t g) : 2 ≤ (C.departures t g i).card := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  have hne : C.e x ≠ C.e (x+t) := (Finset.mem_filter.mp hx).2
  have hcol := C.lag_column t g x hd
  obtain ⟨y, hy, hval⟩ := C.letter_departure t g (x+t) x hd hcol hne.symm
  rw [hcol] at hy
  have hxy : x ≠ y := by
    intro he
    exact hne ((congrArg C.e he).trans hval)
  have hsub : ({x, y} : Finset ℕ) ⊆ C.departures t g (x%g) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    · exact hy
  simpa [hxy] using Finset.card_le_card hsub

/-- A column with three letter values has at least three changed sources. -/
private theorem three_departures (C : Cycle) (t g x y z : ℕ) (hd : Nat.gcd t C.p = g)
    (hxy : x%g = y%g) (hxz : x%g = z%g)
    (hexy : C.e x ≠ C.e y) (hexz : C.e x ≠ C.e z) (heyz : C.e y ≠ C.e z) :
    (x%g ∈ C.exceptions t g) ∧ 3 ≤ (C.departures t g (x%g)).card := by
  obtain ⟨u, hu, heu⟩ := C.letter_departure t g x y hd hxy hexy
  obtain ⟨v, hv, hev⟩ := C.letter_departure t g y x hd hxy.symm hexy.symm
  obtain ⟨w, hw, hew⟩ := C.letter_departure t g z x hd hxz.symm hexz.symm
  rw [← hxy] at hv
  rw [← hxz] at hw
  have huv : u ≠ v := by
    intro h
    apply hexy
    rw [← heu, ← hev, h]
  have huw : u ≠ w := by
    intro h
    apply hexz
    rw [← heu, ← hew, h]
  have hvw : v ≠ w := by
    intro h
    apply heyz
    rw [← hev, ← hew, h]
  have hsub : ({u, v, w} : Finset ℕ) ⊆ C.departures t g (x%g) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  refine ⟨Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩, ?_⟩
  have hc : ({u, v, w} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw])]
    simp [hvw]
  simpa only [hc] using Finset.card_le_card hsub

/-- The exceptional columns partition the changed sources into their departure sets. -/
private theorem sum_departures (C : Cycle) (t g : ℕ) :
    (∑ i ∈ C.exceptions t g, (C.departures t g i).card) = C.d t := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro u hu
  change u%g ∈ C.exceptions t g
  exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

/-- Constant columns and lower bounds on departures from exceptional columns. -/
theorem columns_spec (C : Cycle) (t g : ℕ) (hg : 0 < g) (hd : Nat.gcd t C.p = g) :
    (∀ i ∈ C.exceptions t g, i < g) ∧ 2*(C.exceptions t g).card ≤ C.d t ∧
      (∀ x y, x%g = y%g → x%g ∉ C.exceptions t g → C.e x = C.e y) ∧
      (∀ x y z, x%g = y%g → x%g = z%g → C.e x ≠ C.e y → C.e x ≠ C.e z →
        C.e y ≠ C.e z → 2*(C.exceptions t g).card+1 ≤ C.d t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.mod_lt _ hg
  · calc
      2*(C.exceptions t g).card = ∑ _i ∈ C.exceptions t g, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ C.exceptions t g, (C.departures t g i).card :=
        Finset.sum_le_sum (fun i hi => C.two_departures t g i hd hi)
      _ = C.d t := C.sum_departures t g
  · intro x y hxy hnot
    by_contra! hne
    obtain ⟨w, hw, _⟩ := C.letter_departure t g x y hd hxy hne
    exact hnot (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
  · intro x y z hxy hxz hexy hexz heyz
    obtain ⟨hmark, hthree⟩ := C.three_departures t g x y z hd hxy hxz hexy hexz heyz
    calc
      2*(C.exceptions t g).card+1 =
          ∑ i ∈ C.exceptions t g, ((2 : ℕ) + if i = x%g then 1 else 0) := by
        simp [Finset.sum_add_distrib, hmark, Nat.mul_comm]
      _ ≤ ∑ i ∈ C.exceptions t g, (C.departures t g i).card := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases he : i = x%g
        · simpa [he] using hthree
        · simpa [he] using C.two_departures t g i hd hi
      _ = C.d t := C.sum_departures t g

end SyracuseRotation.Cycle

/-!
# Position bounds for two exceptional columns

The joint charge rules out a single exceptional column at low height.
With two columns it bounds the common rows across the origin, and the
forward charge bounds the interval between the exceptions.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Two cuts in a column outside the two exceptional residues have the same letter. -/
theorem outside_two (C : Cycle) (t g j l : ℕ) (hg : 0 < g) (hd : Nat.gcd t C.p = g)
    (he : C.exceptions t g = {j,g-l-1}) (x y : ℕ) (h : x%g = y%g)
    (h1 : x%g ≠ j) (h2 : x%g ≠ g-l-1) : C.e x = C.e y := by
  apply (C.columns_spec t g hg hd).2.2.1 x y h
  rw [he, Finset.mem_insert, Finset.mem_singleton]
  exact fun hm => hm.elim h1 h2

/-- In the next block after a multiple, the residue is the distance from that multiple. -/
private theorem residue_after {g a i : ℕ} (hga : g ∣ a) (ha : a ≤ i) (hi : i-a < g) :
    i%g = i-a := by
  calc
    i%g = (a+(i-a))%g := congrArg (fun u => u%g) (Nat.add_sub_of_le ha).symm
    _ = i-a := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hga, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]

/-- The common interval crossing a lap boundary occupies the first and last residues. -/
private theorem residue_near_period (C : Cycle) (g j l i : ℕ) (hg : g ∣ C.p)
    (hgp : g ≤ C.p) (hj : j ≤ g) (hl : l ≤ g)
    (hpost : C.p-l ≤ i) (hpre : i < C.p+j) :
    i%g < j ∨ g-l ≤ i%g := by
  by_cases hi : i < C.p
  · right
    have hbase : g ∣ C.p-g := Nat.dvd_sub hg (dvd_refl g)
    rw [residue_after hbase (by omega) (by omega)]
    omega
  · left
    rw [residue_after hg (by omega) (by omega)]
    omega

/-- Common residues at the beginning and end of a column interval incur the joint charge. -/
private theorem minimum_cost (C : Cycle) (t g j l : ℕ) (hg : 0 < g) (hlt : g < C.p)
    (hd : Nat.gcd t C.p = g) (hj : j ≤ g) (hl : l ≤ g)
    (h : ∀ i < g, i < j ∨ g-l ≤ i → i ∉ C.exceptions t g) :
    200*(j+1)+317*l < 200*C.B+117*g := by
  have hdiv : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
  apply C.joint_cost 0 g l j g hg hlt (hl.trans hlt.le) (by simp) hl
  intro i hi hip
  have he := C.residue_near_period g j l i hdiv hlt.le hj hl (by omega) (by omega)
  exact (C.columns_spec t g hg hd).2.2.1 i (i+g) (by simp) (h _ (Nat.mod_lt _ hg) he)

/-- A low cut with at most two exceptional columns has the indicated two-position layout. -/
theorem two_positions (C : Cycle) (t g : ℕ) (hg : 0 < g) (hlt : g < C.p)
    (hd : Nat.gcd t C.p = g) (hcard : (C.exceptions t g).card ≤ 2)
    (hB : 200*C.B ≤ 83*g) :
    ∃ j l : ℕ, j+l+2 ≤ g ∧ C.exceptions t g = {j,g-l-1} ∧
      200*(j+1)+317*l < 200*C.B+117*g ∧
      200*(g-j-l-1) < 200*C.B+117*(g+j+1) := by
  have hmarks := (C.columns_spec t g hg hd).1
  have htwo : (C.exceptions t g).card = 2 := by
    by_contra hnot
    have hsmall : (C.exceptions t g).card ≤ 1 := by omega
    obtain ⟨j, hj, hsub⟩ : ∃ j < g, C.exceptions t g ⊆ {j} := by
      by_cases hn : (C.exceptions t g).Nonempty
      · obtain ⟨j, hj⟩ := hn
        refine ⟨j, hmarks j hj, ?_⟩
        intro i hi
        exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hsmall) i hi j hj)
      · refine ⟨0, hg, ?_⟩
        intro i hi
        exact (hn ⟨i, hi⟩).elim
    let l := g-j-1
    have hcost := C.minimum_cost t g j l hg hlt hd hj.le (by omega) (by
      intro i _ hi hmark
      have he := Finset.mem_singleton.mp (hsub hmark)
      omega)
    omega
  obtain ⟨r, s, hrs, he⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨j, k, hjk, hpair⟩ : ∃ j k, j < k ∧ C.exceptions t g = {j,k} := by
    rcases lt_or_gt_of_ne hrs with h | h
    · exact ⟨r, s, h, he⟩
    · exact ⟨s, r, h, he.trans (Finset.pair_comm _ _)⟩
  have hj : j < g := hmarks j (by simp [hpair])
  have hk : k < g := hmarks k (by simp [hpair])
  let l := g-k-1
  have hlast : g-l-1 = k := by omega
  have hsum : j+l+2 ≤ g := by omega
  refine ⟨j, l, hsum, by rwa [hlast], ?_, ?_⟩
  · apply C.minimum_cost t g j l hg hlt hd hj.le (by omega)
    intro i _ hi hmem
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · have hcost := C.forward_cost (j+1) g (g-j-l-2) hg hlt (by
      intro i hi hip
      have hik : i < k := by omega
      apply C.outside_two t g j l hg hd (by rwa [hlast]) i (i+g) (by simp)
      · rw [Nat.mod_eq_of_lt (hik.trans hk)]
        omega
      · rw [Nat.mod_eq_of_lt (hik.trans hk), hlast]
        omega)
    omega

end SyracuseRotation.Cycle

/-!
# The two paths following the preceding exception

The paths match through the minimum cut and the first exceptional
column ends their common future. The common past begins immediately
after the first exceptional column in the preceding block.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A row outside both exceptional residues matches its translate by one column width. -/
private theorem common_offset (C : Cycle) (t g j l a i : ℕ) (hg : 0 < g)
    (hd : Nat.gcd t C.p = g) (he : C.exceptions t g = {j,g-l-1})
    (hga : g ∣ a) (ha : a ≤ i) (hi : i-a < g)
    (hfirst : i-a ≠ j) (hlast : i-a ≠ g-l-1) : C.e i = C.e (i+g) := by
  have hr : i%g = i-a := by
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hga).add_right (i-a)
    have hm : i%g = (i-a)%g := by
      simpa only [Nat.ModEq, Nat.add_sub_of_le ha, Nat.zero_add] using hmod
    exact hm.trans (Nat.mod_eq_of_lt hi)
  exact C.outside_two t g j l hg hd he i (i+g) (by simp) (hr ▸ hfirst) (hr ▸ hlast)

/-- The preceding exception separates two ordered states with the specified common rows. -/
theorem two_paths (C : Cycle) (t g j l : ℕ) (hg : 0 < g) (hl : g < C.p)
    (hd : Nat.gcd t C.p = g) (hj : j+l+2 ≤ g)
    (he : C.exceptions t g = {j,g-l-1}) (hmin : ∀ i, C.X 0 ≤ C.X i) :
    let z := C.p-l-1
    let X := C.X (z+1)
    let Y := C.X (z+1+g)
    let E := C.clock (z+1) l
    X < Y ∧ 3^l*X ≤ 2^(C.B+E) ∧ 2^(E+j+1) ∣ Y-X ∧
      (∀ i, z-(g-l-(j+2)) ≤ i → i < z → C.e i = C.e (i+g)) := by
  let z := C.p-l-1
  let a := z+1
  let E := C.clock a l
  change C.X a < C.X (a+g) ∧ 3^l*C.X a ≤ 2^(C.B+E) ∧
    2^(E+j+1) ∣ C.X (a+g)-C.X a ∧
      (∀ i, z-(g-l-(j+2)) ≤ i → i < z → C.e i = C.e (i+g))
  have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
  have hbase : g ∣ C.p-g := Nat.dvd_sub hgp (dvd_refl g)
  have ha : a+l = C.p := by omega
  have hlate (i : ℕ) (hi : z < i) (hp : i < C.p) : C.e i = C.e (i+g) :=
    C.common_offset t g j l (C.p-g) i hg hd he hbase
      (by omega) (by omega) (by omega) (by omega)
  have hxy := C.lower_after z g (by omega) hg hl hmin hlate
  refine ⟨hxy, ?_, ?_, ?_⟩
  · have hclock := C.clock_lower a l
    have hp0 : C.X C.p = C.X 0 := by simpa only [Nat.zero_add] using C.xp 0
    rw [ha, hp0] at hclock
    calc
      _ ≤ 2^E * C.X 0 := hclock
      _ ≤ 2^E * 2^C.B := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans C.hlow)
      _ = _ := by rw [pow_add, mul_comm]
  · have hmatch (i : ℕ) (hi : i < l+j) : C.e (a+i) = C.e (a+i+g) := by
      by_cases hip : a+i < C.p
      · exact hlate (a+i) (by omega) hip
      · exact C.common_offset t g j l C.p (a+i) hg hd he hgp
          (by omega) (by omega) (by omega) (by omega)
    have hsum : C.clock a (l+j) = E + C.clock (a+l) j := by
      simp only [clock, E, Finset.sum_range_add, Nat.add_assoc]
    have hn : E+j+1 ≤ C.clock a (l+j)+1 := by
      rw [hsum]
      have hs := C.clock_size (a+l) j
      omega
    have hdiv := C.matching_exact a g (l+j) hmatch
    rw [Nat.dist_eq_sub_of_le hxy.le] at hdiv
    exact (pow_dvd_pow _ hn).trans hdiv
  · intro i hi hzi
    exact C.common_offset t g j l (C.p-g) i hg hd he hbase
      (by omega) (by omega) (by omega) (by omega)

end SyracuseRotation.Cycle

/-!
# Orientation at the preceding exceptional column

The later input and output can be reduced to forward cuts. If the
ternary divisor exceeds the later rescaled output, the other rescaled
output must be larger. The order of the unscaled outputs then fixes
which exponent is larger.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Forward bounds for the later path and its row at the preceding exception. -/
theorem upper_output (C : Cycle) (g l : ℕ) (hl : l+1 ≤ g) (hg : g < C.p) :
    let z := C.p-l-1
    let Y := C.X (z+1+g)
    2^(g-l)*Y ≤ 2^C.B*3^(g-l) ∧ 2^g*Y ≤ 2^C.B*3^g ∧
      2^(g-l)*(3*C.X (z+g)+C.K) ≤ 2*(2^C.B*3^(g-l)) := by
  let z := C.p-l-1
  let a := g-l
  let b := a-1
  have hab : b+1 = a := by omega
  have hag : a+l = g := by omega
  have hout : C.X (z+1+g) = C.X a := by
    rw [show z+1+g = a+C.p by omega, C.xp]
  have hin : C.X (z+g) = C.X b := by
    rw [show z+g = b+C.p by omega, C.xp]
  change 2^a*C.X (z+1+g) ≤ 2^C.B*3^a ∧
    2^g*C.X (z+1+g) ≤ 2^C.B*3^g ∧
    2^a*(3*C.X (z+g)+C.K) ≤ 2*(2^C.B*3^a)
  rw [hout, hin]
  have hy : 2^a*C.X a ≤ 2^C.B*3^a :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (C.forward_rate a)
  refine ⟨hy, ?_, ?_⟩
  · calc
      _ = 2^l*(2^a*C.X a) := by rw [← hag, pow_add]; ac_rfl
      _ ≤ 3^l*(2^C.B*3^a) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) l) hy
      _ = _ := by rw [← hag, pow_add]; ac_rfl
  · calc
      _ ≤ 2^a*(3*(C.X b+C.K)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*3*(2^b*(C.X b+C.K)) := by rw [← hab, pow_succ]; ring
      _ ≤ 2*3*(2^C.B*3^b) := Nat.mul_le_mul_left _ (C.forward_rate b)
      _ = _ := by rw [← hab, pow_succ]; ring

/-- A large ternary divisor orders the rescaled outputs and orients the exponent gap. -/
theorem ordered_mismatch (C : Cycle) (g l A : ℕ) (hl : l+1 ≤ g) (hg : g < C.p)
    (ha : A ≤ C.p-l-1)
    (h : ∀ i, C.p-l-1-A ≤ i → i < C.p-l-1 → C.e i = C.e (i+g))
    (hxy : C.X (C.p-l-1+1) < C.X (C.p-l-1+1+g))
    (hsmall : 2^C.B*3^(g-l) < 2^(g-l)*3^(A+1)) :
    let z := C.p-l-1
    let X := C.X (z+1)
    let Y := C.X (z+1+g)
    let k := C.e z-C.e (z+g)
    C.e (z+g) < C.e z ∧ 3^(A+1) < 2^k*X ∧ 3^(A+1) ∣ 2^k*X-Y ∧
      2^k*X ≤ 2^(C.B+C.p) := by
  let z := C.p-l-1
  let X := C.X (z+1)
  let Y := C.X (z+1+g)
  let e := C.e z
  let f := C.e (z+g)
  let s := min e f
  let x := 2^(e-s)*X
  let y := 2^(f-s)*Y
  let T := (3 : ℕ)^(A+1)
  let F := (2 : ℕ)^(g-l)
  let H := (2 : ℕ)^C.B*3^(g-l)
  have hs : 1 ≤ s := le_min (C.he z) (C.he (z+g))
  have htwo : (2 : ℕ) ≤ 2^s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
  have hxrow : 2^s*x = 3*C.X z+C.K := by
    dsimp only [x, e, X]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le_left e f), C.row]
  have hyrow : 2^s*y = 3*C.X (z+g)+C.K := by
    dsimp only [y, f, Y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le_right e f)]
    simpa only [show z+g+1 = z+1+g by omega] using C.row (z+g)
  have hybound : F*y ≤ H := by
    have hinput : F*(3*C.X (z+g)+C.K) ≤ 2*H := (C.upper_output g l hl hg).2.2
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2 : ℕ))
    calc
      _ = F*(2*y) := by ac_rfl
      _ ≤ F*(2^s*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htwo)
      _ = _ := by rw [hyrow]
      _ ≤ _ := hinput
  have hysmall : y < T := by
    by_contra! hle
    exact (not_le_of_gt hsmall) ((Nat.mul_le_mul_left F hle).trans hybound)
  have hprev : (3 : ℕ)^A ∣ Nat.dist (C.X z) (C.X (z+g)) := by
    have hh := C.matching_past_dvd (z-A) g A (fun i hi => h _ (by omega) (by omega))
    have haz : A ≤ z := ha
    simpa only [Nat.sub_add_cancel haz] using hh
  have hrow : 2^s * Nat.dist x y = 3 * Nat.dist (C.X z) (C.X (z+g)) := by
    rw [← Nat.dist_mul_left, hxrow, hyrow, Nat.dist_add_add_right, Nat.dist_mul_left]
  have hdist : T ∣ Nat.dist x y := by
    have hmul : (3 : ℕ)^(A+1) ∣ 2^s * Nat.dist x y := by
      rw [hrow, pow_succ']
      exact mul_dvd_mul (dvd_refl 3) hprev
    have hcop := ((by decide : Nat.Coprime 3 2).pow_left (A+1)).pow_right s
    exact hcop.dvd_mul_left.mp hmul
  have hne : x ≠ y := by
    intro hsame
    have hsrow := congrArg (fun a : ℕ => 2^s*a) hsame
    change 2^s*x = 2^s*y at hsrow
    rw [hxrow, hyrow] at hsrow
    exact C.hneq z g (by omega) hg (by omega)
  have hT := Nat.le_of_dvd (Nat.dist_pos_of_ne hne) hdist
  have hypos : 0 < y := Nat.mul_pos (by positivity) (C.hx (z+1+g))
  have hxlarge : T < x := by
    unfold Nat.dist at hT
    omega
  have hlt : f < e := by
    by_contra! hle
    have hmin : s = e := min_eq_left hle
    have hXe : x = X := by simp [x, hmin]
    have hyone : 1 ≤ (2 : ℕ)^(f-s) := pow_pos (by decide : 0 < (2 : ℕ)) _
    have hYle : Y ≤ y := by
      simpa only [one_mul] using Nat.mul_le_mul_right Y hyone
    change X < Y at hxy
    omega
  have hmin : s = f := min_eq_right hlt.le
  have hXe : x = 2^(e-f)*X := by
    change 2^(e-s)*X = 2^(e-f)*X
    rw [hmin]
  have hYe : y = Y := by simp [y, hmin]
  have hupper : x ≤ 2^(C.B+C.p) := by
    have hxstep := Nat.mul_le_mul_right x htwo
    rw [hxrow] at hxstep
    have hgrowth := C.state_growth 0 z
    simp only [Nat.zero_add] at hgrowth
    calc
      x ≤ 2*(C.X z+C.K) := by omega
      _ ≤ 2*(2^z*(C.X 0+C.K)) := Nat.mul_le_mul_left _ hgrowth
      _ ≤ 2*(2^z*2^C.B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ C.hlow)
      _ = 2^(C.B+(z+1)) := by rw [pow_add, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.dist_eq_sub_of_le_right (by omega : y ≤ x), hXe, hYe] at hdist
  rw [hXe] at hxlarge hupper
  exact ⟨hlt, hxlarge, hdist, hupper⟩

end SyracuseRotation.Cycle

/-!
# A lower bound on the unequal exponent gap

The ternary divisor before a marked row and the common clock after it
give opposite bounds on the intervening power of two. Cancelling the
common clock gives a linear lower bound on the unequal exponent gap.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- The preceding ternary divisor forces a large difference of exponents. -/
theorem exponent_gap (k X Y E j l g B : ℕ) (hj : j+l+2 ≤ g)
    (hc : 200*(j+1)+317*l < 200*B+117*g) (hu : 3^(g-l-(j+1)) < 2^k*X)
    (he : 3^l*X ≤ 2^(B+E)) (hy : 2^g*Y ≤ 2^B*3^g) (hl : 2^(E+j+1) ≤ Y) :
    26311*g < 40000*k+103400*B := by
  let J := j+1
  have hsplit : l+(g-l-J) = g-J := by dsimp only [J]; omega
  have hsplit' : J+(g-J) = g := Nat.add_sub_of_le (by dsimp only [J]; omega)
  have hlow : (3 : ℕ)^(g-J) < 2^(k+B+E) := by
    calc
      _ = 3^l*3^(g-l-J) := by rw [← pow_add, hsplit]
      _ < 3^l*(2^k*X) := Nat.mul_lt_mul_of_pos_left hu (by positivity)
      _ = 2^k*(3^l*X) := by rw [mul_left_comm]
      _ ≤ 2^k*2^(B+E) := Nat.mul_le_mul_left _ he
      _ = _ := by rw [← pow_add, Nat.add_assoc]
  have hfirst : (2 : ℕ)^(g+J) < 2^(k+2*B)*3^J := by
    apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < (2 : ℕ)^E)).mp
    calc
      _ = 2^g*2^(E+J) := by
        rw [← pow_add, ← pow_add, show E+(g+J) = g+(E+J) by omega]
      _ ≤ 2^g*Y := by
        apply Nat.mul_le_mul_left
        simpa only [J, Nat.add_assoc] using hl
      _ ≤ 2^B*3^g := hy
      _ = (2^B*3^J)*3^(g-J) := by rw [mul_assoc, ← pow_add, hsplit']
      _ < (2^B*3^J)*2^(k+B+E) := Nat.mul_lt_mul_of_pos_left hlow (by positivity)
      _ = _ := by
        have htwo : (2 : ℕ)^B * 2^(k+B+E) = 2^E*2^(k+2*B) := by
          rw [← pow_add, ← pow_add, show B+(k+B+E) = E+(k+2*B) by omega]
        calc
          _ = (2^B*2^(k+B+E))*3^J := by ac_rfl
          _ = _ := by rw [htwo, mul_assoc]
  have hternary : (3 : ℕ)^200 ≤ 2^317 := by
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  have hpow : (2 : ℕ)^((g+J)*200) < 2^((k+2*B)*200+317*J) := by
    calc
      _ = (2^(g+J))^200 := pow_mul _ _ _
      _ < (2^(k+2*B)*3^J)^200 := Nat.pow_lt_pow_left hfirst (by decide)
      _ = (2^(k+2*B))^200*(3^200)^J := by rw [mul_pow, pow_right_comm 3 J 200]
      _ ≤ (2^(k+2*B))^200*(2^317)^J :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hternary _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  change 200*J+317*l < 200*B+117*g at hc
  omega

end SyracuseSparse

/-!
# A forced large drop at the preceding exceptional column

The small-budget condition already puts the second rescaled state
below the ternary divisor. This orients the mismatch without any
Diophantine approximation input.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Compare the ternary divisor to the numerator reached by the forward path. -/
theorem upper_margin (g j l B : ℕ) (hj : j+l+2 ≤ g) (hB : 103400*B ≤ 2911*g)
    (hc : 200*(j+1)+317*l < 200*B+117*g) :
    2^B*3^(g-l) < 2^(g-l)*3^(g-l-(j+1)) := by
  have hm : 200*B+317*(j+1) < 200*(g-l) := by omega
  have hlt : 2^B*3^(j+1) < (2 : ℕ)^(g-l) := by
    have h₃ : (3 : ℕ)^200 ≤ 2^317 := by
      rw [show (317 : ℕ) = 200+117 by decide, pow_add]
      decide
    apply lt_of_pow_lt_pow_left₀ 200 (by positivity)
    calc
      _ = 2^(200*B)*(3^200)^(j+1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring
      _ ≤ 2^(200*B)*(2^317)^(j+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ _)
      _ = 2^(200*B+317*(j+1)) := by rw [← pow_mul, pow_add]
      _ < 2^(200*(g-l)) := Nat.pow_lt_pow_right (by decide) hm
      _ = _ := by rw [← pow_mul, mul_comm 200]
  have h := Nat.mul_lt_mul_of_pos_right hlt
    (by positivity : 0 < (3 : ℕ)^(g-l-(j+1)))
  rwa [mul_assoc, ← pow_add, show j+1+(g-l-(j+1)) = g-l by omega] at h

end SyracuseSparse

namespace SyracuseRotation.Cycle

open SyracuseSparse

/-- The pair at the preceding exception is ordered and separated by a large exponent gap. -/
theorem forced_drop (C : Cycle) (t g : ℕ) (hg : 0 < g) (hl : g < C.p)
    (hd : Nat.gcd t C.p = g) (hmin : ∀ i, C.X 0 ≤ C.X i)
    (hcard : (C.exceptions t g).card ≤ 2) (hB : 103400*C.B ≤ 2911*g) :
    ∃ j l : ℕ, j+l+2 ≤ g ∧ C.exceptions t g = {j,g-l-1} ∧
      let z := C.p-l-1
      C.e (z+g) < C.e z ∧
      26311*g < 40000*(C.e z-C.e (z+g))+103400*C.B := by
  obtain ⟨j, l, hj, hex, hc, _⟩ := C.two_positions t g hg hl hd hcard (by omega)
  obtain ⟨hxy, he, hdiv, hpast⟩ := C.two_paths t g j l hg hl hd hj hex hmin
  have hM := upper_margin g j l C.B hj hB hc
  let A := g-l-(j+2)
  have ha : A+1 = g-l-(j+1) := by unfold A; omega
  rw [← ha] at hM
  obtain ⟨hor, hu, _, _⟩ := C.ordered_mismatch g l A (by omega) hl
    (by unfold A; omega) hpast hxy hM
  rw [ha] at hu
  refine ⟨j, l, hj, hex, hor, ?_⟩
  have hy := (C.upper_output g l (by omega) hl).2.1
  exact exponent_gap _ _ _ _ _ _ _ _ hj hc hu he hy
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hdiv).trans (Nat.sub_le _ _))

end SyracuseRotation.Cycle

/-!
# Separation at the effective two-column slope

The strict ternary-to-dyadic comparison absorbs any fixed factor when
the future gap grows. For a bounded future gap, the linear room at a
large period absorbs that factor directly.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- A unit increase in the base gives at least a linear gain after rescaling. -/
private theorem larger_base (a j : ℕ) : (a+j) * a^j ≤ a * (a+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (a+j+1)*a ≤ (a+1)*(a+j) := by
      calc
        _ = a*(a+j)+a := by ring
        _ ≤ a*(a+j)+(a+j) := Nat.add_le_add_left (Nat.le_add_right _ _) _
        _ = _ := by ring
    calc
      _ = ((a+j+1)*a) * a^j := by rw [pow_succ]; ring
      _ ≤ ((a+1)*(a+j)) * a^j := Nat.mul_le_mul_right _ h
      _ = (a+1)*((a+j)*a^j) := by ring
      _ ≤ (a+1)*(a*(a+1)^j) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- The slope and gap bounds give a dyadic margin for any fixed factor. -/
theorem ratio_margin (Q : ℕ) : ∃ g₀ : ℕ, ∀ g j l B : ℕ,
    g₀ ≤ g → j+l+2 ≤ g → 103400*B ≤ 2911*g →
    200*(j+1)+317*l < 200*B+117*g → Q*2^B*3^(j+1) < 2^(g-l) := by
  let a : ℕ := (3 : ℕ)^200
  let J₀ : ℕ := a * Q^200
  have ha : 0 < a := by dsimp only [a]; positivity
  have hgap : a+1 ≤ (2 : ℕ)^317 := by
    dsimp only [a]
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  refine ⟨200*Q+317*J₀+1, ?_⟩
  intro g j l B hg hj hB hclock
  have hroom : 200*B+317*(j+1)+300*l < 200*(g-l) := by omega
  have hrewrite : (Q*2^B*3^(j+1))^200 = 2^(200*B) * (Q^200*a^(j+1)) := by
    dsimp only [a]
    rw [mul_pow, mul_pow, ← pow_mul (2 : ℕ) B 200, Nat.mul_comm B 200,
      pow_right_comm 3 (j+1) 200, mul_assoc, mul_left_comm (Q^200)]
  have hpowered : (Q*2^B*3^(j+1))^200 < 2^(200*(g-l)) := by
    rw [hrewrite]
    by_cases hcut : J₀ ≤ j+1
    · have hdom : Q^200 * a^(j+1) ≤ ((2 : ℕ)^317)^(j+1) := by
        apply Nat.le_of_mul_le_mul_left _ ha
        calc
          _ = (a*Q^200)*a^(j+1) := by ac_rfl
          _ ≤ (a+(j+1))*a^(j+1) :=
            Nat.mul_le_mul_right _ (hcut.trans (Nat.le_add_left _ _))
          _ ≤ a*(a+1)^(j+1) := larger_base a _
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgap _)
      calc
        _ ≤ 2^(200*B)*((2 : ℕ)^317)^(j+1) := Nat.mul_le_mul_left _ hdom
        _ = 2^(200*B+317*(j+1)) := by rw [← pow_mul, ← pow_add]
        _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr (by omega)
    · have hBsmall : 20*B ≤ g := by omega
      have hlsmall : 2*l ≤ g := by omega
      have hsmall : 200*(B+Q)+317*(j+1) < 200*(g-l) := by omega
      have hQ : Q ≤ (2 : ℕ)^Q := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
      have hbase : a ≤ (2 : ℕ)^317 := (Nat.le_add_right _ _).trans hgap
      calc
        _ ≤ 2^(200*B)*(((2 : ℕ)^Q)^200 * ((2 : ℕ)^317)^(j+1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hQ _) (Nat.pow_le_pow_left hbase _))
        _ = 2^(200*(B+Q)+317*(j+1)) := by
          have he : 200*B+(Q*200+317*(j+1)) = 200*(B+Q)+317*(j+1) := by omega
          rw [← pow_mul (2 : ℕ) Q 200, ← pow_mul (2 : ℕ) 317 (j+1),
            ← pow_add, ← pow_add, he]
        _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hsmall
  rw [Nat.mul_comm 200 (g-l), pow_mul] at hpowered
  exact lt_of_not_ge (fun h => (not_le_of_gt hpowered) (Nat.pow_le_pow_left h 200))

/-- The dyadic margin transfers the lifted height bound to the remaining ternary gap. -/
theorem ratio_pass (Q g j l B Y : ℕ) (hj : j+l+2 ≤ g)
    (hmargin : Q*2^B*3^(j+1) < 2^(g-l)) (hy : 2^(g-l)*Y ≤ 2^B*3^(g-l)) :
    Q*Y < 3^(g-l-(j+1)) := by
  by_cases hY : Y = 0
  · rw [hY, Nat.mul_zero]
    positivity
  have hsplit : j+1+(g-l-(j+1)) = g-l := Nat.add_sub_of_le (by omega)
  apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < (2 : ℕ)^B*3^(j+1))).mp
  calc
    _ = (Q*2^B*3^(j+1))*Y := by ac_rfl
    _ < 2^(g-l)*Y := Nat.mul_lt_mul_of_pos_right hmargin (Nat.pos_of_ne_zero hY)
    _ ≤ 2^B*3^(g-l) := hy
    _ = _ := by rw [mul_assoc, ← pow_add, hsplit]

end SyracuseSparse

/-!
# The product cost for two exceptional columns

Combining the height estimates with the separation of the first two
states cancels the intervening clock. The remaining ternary factor
gives a dyadic exponent bound.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- The separated triple inequality bounds the two-column cost after cancelling the clock. -/
theorem product_cost (m X Y U E j l g B R W : ℕ) (hm : 0 < m) (hx : 0 < X)
    (hj : j+l+2 ≤ g) (hs : 2^R*X ≤ Y) (he : 3^l*X ≤ 2^(B+E))
    (hy : 2^g*Y ≤ 2^B*3^g) (hu : U ≤ 2^W)
    (h : (2^(E+j+1)*3^(g-l-(j+1)))^m ≤ (X^2*Y)^m * U) :
    200*m*(R+(j+1)+2*g) ≤ 200*m*(3*B)+317*m*(g+(j+1))+200*W := by
  let P := R+2*g
  let N := E+j+1
  let A := g-l-(j+1)
  let S := R+(j+1)+2*g
  let H := g-(j+1)
  let J := g+(j+1)
  have hYpos : 0 < Y := (mul_pos (by positivity : 0 < (2 : ℕ)^R) hx).trans_le hs
  have hprod : 2^P*3^l*(X^2*Y) ≤ 2^(E+3*B)*3^(2*g) := by
    have hXY : (2^R*X)*(3^l*X) ≤ Y*2^(B+E) :=
      mul_le_mul hs he (Nat.zero_le _) hYpos.le
    calc
      _ = (2^R*X)*(3^l*X)*(2^g)^2*Y := by
        rw [show P = R+g*2 by dsimp only [P]; ring, pow_add, pow_mul]
        ring
      _ ≤ Y*2^(B+E)*(2^g)^2*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hXY)
      _ = 2^(B+E)*(2^g*Y)^2 := by ring
      _ ≤ 2^(B+E)*(2^B*3^g)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2)
      _ = _ := by
        rw [mul_pow, ← pow_mul (2 : ℕ) B 2, ← pow_mul (3 : ℕ) g 2,
          ← mul_assoc, ← pow_add]
        rw [show B+E+B*2 = E+3*B by ring, Nat.mul_comm g 2]
  have hPH : P+N = E+S := by dsimp only [P, N, S]; ring
  have hAH : l+A = H := by dsimp only [A, H]; omega
  have hHJ : H+J = 2*g := by dsimp only [H, J]; omega
  have hjoined : (2^(E+S)*3^H)^m ≤ (2^(E+3*B)*3^(2*g))^m*2^W := by
    calc
      _ = (2^P*3^l)^m*(2^N*3^A)^m := by
        rw [← mul_pow, ← hPH, ← hAH, pow_add (2 : ℕ) P N, pow_add (3 : ℕ) l A]
        congr 1
        ac_rfl
      _ ≤ (2^P*3^l)^m*((X^2*Y)^m*U) := Nat.mul_le_mul_left _ h
      _ = (2^P*3^l*(X^2*Y))^m*U := by simp only [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hprod m) hu
  let F := 2^(E*m)*3^(H*m)
  have h3m : 0 < (3 : ℕ)^m := (by decide : 0 < (3 : ℕ)^1).trans_le
    (Nat.pow_le_pow_right (by decide) (show 1 ≤ m from hm))
  have hF : 0 < F := by
    dsimp only [F]
    rw [Nat.mul_comm H m, pow_mul (3 : ℕ) m H]
    exact mul_pos (by positivity) (pow_pos h3m _)
  have hcancel : (2 : ℕ)^(S*m) ≤ 2^((3*B)*m+W)*3^(J*m) := by
    apply Nat.le_of_mul_le_mul_left _ hF
    calc
      _ = (2^(E+S)*3^H)^m := by
        dsimp only [F]
        rw [pow_add (2 : ℕ) E S]
        simp only [mul_pow, pow_mul]
        ac_rfl
      _ ≤ (2^(E+3*B)*3^(2*g))^m*2^W := hjoined
      _ = _ := by
        dsimp only [F]
        rw [← hHJ, pow_add (2 : ℕ) E (3*B), pow_add (3 : ℕ) H J, pow_add (2 : ℕ) ((3*B)*m) W]
        simp only [mul_pow, pow_mul]
        ac_rfl
  have h3 : (3 : ℕ)^200 ≤ 2^317 := by
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  have hpow : (2 : ℕ)^(S*m*200) ≤ 2^(((3*B)*m+W)*200+317*(J*m)) := by
    calc
      _ = (2^(S*m))^200 := pow_mul _ _ _
      _ ≤ (2^((3*B)*m+W)*3^(J*m))^200 := Nat.pow_le_pow_left hcancel 200
      _ = (2^((3*B)*m+W))^200*(3^200)^(J*m) := by rw [mul_pow, pow_right_comm 3 (J*m) 200]
      _ ≤ (2^((3*B)*m+W))^200*(2^317)^(J*m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  calc
    _ = S*m*200 := by dsimp only [S]; ring
    _ ≤ ((3*B)*m+W)*200+317*(J*m) := hexp
    _ = _ := by dsimp only [J]; ring

end SyracuseSparse

/-!
# Small height slopes in two exceptional columns

The future divisor gives a dyadic separation of the two states.
With a fixed bound on the translation order, that separation makes
the triple product cost incompatible with the small height budget.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Under the small height slope, the future divisor separates the two states by a power of two. -/
theorem lower_ratio (g j l B X Y E : ℕ) (hB : 103400*B ≤ 2911*g) (hj : j+l+2 ≤ g)
    (h₁ : 200*(g-j-l-1) < 200*B+117*(g+j+1)) (hxy : X < Y)
    (he : 3^l*X ≤ 2^(B+E)) (hd : 2^(E+j+1) ∣ Y-X) : 2^(g/5)*X ≤ Y := by
  have hbudget : g/5+B ≤ j+l+1 := by omega
  have hY : 2^(E+j+1) ≤ Y :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd).trans (Nat.sub_le _ _)
  have hpow : (2 : ℕ)^(g/5+B) ≤ 2^(j+l+1) :=
    Nat.pow_le_pow_right (by decide) hbudget
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ)^l)
  calc
    _ = 2^(g/5)*(2^l*X) := by ac_rfl
    _ ≤ 2^(g/5)*(3^l*X) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) l))
    _ ≤ 2^(g/5)*2^(B+E) := Nat.mul_le_mul_left _ he
    _ = 2^(g/5+B)*2^E := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ 2^(j+l+1)*2^E := Nat.mul_le_mul_right _ hpow
    _ = 2^l*2^(E+j+1) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hY

/-- The triple cost excludes the small height slope at bounded translation order. -/
theorem slope_clash (H g j l B p : ℕ) (hg : 30 ≤ g) (hp : p ≤ H*g)
    (hB : 103400*B ≤ 2911*g) (hj : 200*(j+1)+317*l < 200*B+117*g) :
    let m := 10*(H+1)
    200*m*(g/5+(j+1)+2*g) ≤ 200*m*(3*B)+317*m*(g+(j+1))+200*(B+p) → False := by
  intro m h
  have hgdiv : g ≤ 6*(g/5) := by omega
  have hBg : 35*B ≤ g := by omega
  have hlin : 200*(3*B)+317*(g+(j+1))+20*g < 200*(g/5+(j+1)+2*g) := by omega
  have hbudget : B+p ≤ (H+1)*g := by rw [Nat.add_mul, one_mul]; omega
  have hW : 200*(B+p) ≤ m*(20*g) := by
    calc
      _ ≤ 200*((H+1)*g) := Nat.mul_le_mul_left _ hbudget
      _ = _ := by dsimp only [m]; ring
  have hupper : m*(200*(g/5+(j+1)+2*g)) ≤ m*(200*(3*B)+317*(g+(j+1))+20*g) := by
    calc
      _ = 200*m*(g/5+(j+1)+2*g) := by ring
      _ ≤ 200*m*(3*B)+317*m*(g+(j+1))+200*(B+p) := h
      _ ≤ 200*m*(3*B)+317*m*(g+(j+1))+m*(20*g) := Nat.add_le_add_left hW _
      _ = _ := by ring
  have hm : 0 < m := by dsimp only [m]; omega
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hlin hm)) hupper

end SyracuseSparse

/-!
# The bounded order estimate from two exceptional columns

A sufficiently small initial height forces an ordered triple at the
preceding mismatch. The first separation uses the future divisor.
The second one uses the preceding ternary divisor.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

open SyracuseSparse

/-- At each fixed order cap, the two-column case forces a fixed positive height slope. -/
theorem bounded_columns (ht : triple_estimate) (H : ℕ) :
    ∃ g₀ : ℕ, ∀ (C : Cycle) (t g : ℕ), 0 < g → g < C.p → Nat.gcd t C.p = g →
      (∀ i, C.X 0 ≤ C.X i) → (C.exceptions t g).card ≤ 2 → C.p ≤ H*g →
      g₀ ≤ g → 2911*g < 103400*C.B := by
  let m := 10*(H+1)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨Q, hQ, htr⟩ := ht m hm
  obtain ⟨N, hN⟩ := ratio_margin Q
  refine ⟨N+5*Q+30, ?_⟩
  intro C t g hg hl hd hmin hcard hp hwide
  by_contra! hB
  obtain ⟨j, l, hj, hex, hc, h₁⟩ := C.two_positions t g hg hl hd hcard (by omega)
  let z := C.p-l-1
  let X := C.X (z+1)
  let Y := C.X (z+1+g)
  let E := C.clock (z+1) l
  let k := C.e z-C.e (z+g)
  let U := 2^k*X
  let A := g-l-(j+2)
  have ha : A+1 = g-l-(j+1) := by unfold A; omega
  obtain ⟨hxy, he, hdv, hpast⟩ := C.two_paths t g j l hg hl hd hj hex hmin
  have hM := upper_margin g j l C.B hj hB hc
  rw [← ha] at hM
  obtain ⟨_, hu, hdt, hcap⟩ := C.ordered_mismatch g l A (by omega) hl
    (by unfold A; omega) hpast hxy hM
  rw [ha] at hu hdt
  have h₀ := C.upper_output g l (by omega) hl
  have hratio : 2^(g/5)*X ≤ Y := lower_ratio g j l C.B X Y E hB hj h₁ hxy he hdv
  have hfirst : Q*X < Y := by
    have hlt : Q < 2^(g/5) :=
      lt_of_le_of_lt (by omega : Q ≤ g/5) (Nat.lt_two_pow_self)
    exact (Nat.mul_lt_mul_of_pos_right hlt (C.hx _)).trans_le hratio
  have hsecond : Q*Y < U :=
    (ratio_pass Q g j l C.B Y hj (hN _ _ _ _ (by omega) hj hB hc) h₀.1).trans hu
  have hprod := htr X Y U (E+j+1) (g-l-(j+1)) k (C.hx _) hfirst hsecond rfl hdv hdt
  exact slope_clash H g j l C.B C.p (by omega) hp hB hc
    (product_cost m X Y U E j l g C.B (g/5) (C.B+C.p) hm (C.hx _) hj
      hratio he h₀.2.1 hcap hprod)

/-- Positive numerator and positive denominator require at least one bit. -/
theorem budget_pos (C : Cycle) : 0 < C.B := by
  by_contra! h
  have hl := C.hlow
  rw [show C.B = 0 by omega, pow_zero] at hl
  have hx := C.hx 0
  have hk := C.hK
  omega

/-- If the order stays below the cap, the period is bounded by a multiple of the budget. -/
theorem bounded_cost (ht : triple_estimate) (H : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), C.feasible t 5 →
      C.order t ≤ H → C.p < R*C.B := by
  obtain ⟨N, hN⟩ := bounded_columns ht H
  refine ⟨(H+1)*(N+36), by positivity, ?_⟩
  intro C t hf ho
  let g := Nat.gcd t C.p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right t C.hp
  have hl : g < C.p := (Nat.le_of_dvd hf.2.1.1 (Nat.gcd_dvd_left _ _)).trans_lt hf.2.1.2
  have hcol := (C.columns_spec t g hg rfl).2.1
  have hcard : (C.exceptions t g).card ≤ 2 := by have := hf.2.2.1; omega
  have hp : C.p ≤ H*g := by
    rw [← show C.order t*g = C.p from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact Nat.mul_le_mul_right _ ho
  have hbound : g < (N+36)*C.B := by
    by_cases h : N ≤ g
    · have hu := hN C t g hg hl rfl hf.1 hcard hp h
      rw [Nat.add_mul]
      omega
    · exact (show g < N+36 by omega).trans_le (Nat.le_mul_of_pos_right _ C.budget_pos)
  calc
    _ ≤ H*g := hp
    _ ≤ (H+1)*g := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ < (H+1)*((N+36)*C.B) := Nat.mul_lt_mul_of_pos_left hbound (by omega)
    _ = _ := (Nat.mul_assoc _ _ _).symm

end SyracuseRotation.Cycle

/-!
# Six changes for sufficiently long integral primitive words

The bounded and unbounded order arguments use the same consequence
of the p-adic subspace theorem. Only the stated arithmetic input
remains as a hypothesis.
-/

set_option autoImplicit false

namespace SyracuseSparse

open SyracuseRotation

/-- A universal linear lower bound on the combined bit budget at every proper shift. -/
theorem five_budget (ht : triple_estimate) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), C.feasible t 5 → C.p < R*C.B := by
  obtain ⟨N, hN⟩ := five_order ht
  obtain ⟨r, hr, h⟩ := Cycle.bounded_cost ht N
  refine ⟨N+1+r, by omega, ?_⟩
  intro C t hf
  rcases le_or_gt (C.order t) N with ho | ho
  · exact (h C t hf ho).trans_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · exact (hN C t hf ho).trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- Exponential denominators at five or fewer changes, conditional on the three-place theorem. -/
theorem six_changes (hs : subspace) :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) →
      (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
      3 ^ w.length < 2 ^ w.sum →
      p₀ ≤ w.length →
      ∀ t : ℕ, 0 < t → t < w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let d := ((Finset.range p).filter (fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
        (d ≤ 5 → 2^p < K^m) ∧ (D ∣ syracuseAffineConstant w → 6 ≤ d) := by
  obtain ⟨R, hR, hr⟩ := five_budget (triples_of_subspace hs)
  obtain ⟨m, p₀, hm, hp₀, hu⟩ := charge_power R hR
  refine ⟨m, p₀, hm, hp₀, ?_⟩
  intro w hpositive hprimitive hgap hlong t ht hl p D K d
  obtain ⟨C, hp, hk, hb, _, hf⟩ :=
    minimum_lap w (ht.trans hl) hpositive hprimitive hgap
  have hc (hd : d ≤ 5) : 2^p < K^m := by
    have hdist : SyracuseLag.distance w t ≤ 5 := by
      rw [SyracuseLag.distance_letters]
      exact hd
    have h := hr C t (hf t 5 ht hl hdist le_rfl)
    rw [hp, hb] at h
    exact hu p K hlong (by rw [← show C.K = K from hk]; exact C.hK) h
  refine ⟨hc, ?_⟩
  intro hdiv
  by_contra! hd
  have hD : 0 < D := Nat.sub_pos_of_lt hgap
  have hone : K = 1 := by
    have heq : Nat.gcd D (syracuseAffineConstant w) = D :=
      Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) hdiv)
    exact (show D / Nat.gcd D (syracuseAffineConstant w) = 1 by rw [heq, Nat.div_self hD])
  have hbad := hc (by omega)
  rw [hone, one_pow] at hbad
  exact (not_le_of_gt hbad) (by positivity : 0 < (2 : ℕ)^p)

end SyracuseSparse

theorem solution :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) →
      (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
      3 ^ w.length < 2 ^ w.sum →
      p₀ ≤ w.length →
      ∀ t : ℕ, 0 < t → t < w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let d := ((Finset.range p).filter (fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
        (d ≤ 5 → 2^p < K^m) ∧ (D ∣ syracuseAffineConstant w → 6 ≤ d) :=
  SyracuseSparse.six_changes SubspaceTheorem.p_adic_subspace_theorem
