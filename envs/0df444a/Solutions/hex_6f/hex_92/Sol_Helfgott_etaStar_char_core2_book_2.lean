-- Prove2me | solution 2 for Helfgott.etaStar_char_core2_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T00:01:15.348952+00:00
-- url     : https://prove2.me/submissions/ae2aa17e-be64-4d0e-ad76-8b63e8cd9335
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Theorems.hex_77.hex_7e.Thm_Helfgott_etaStar_gap_delta_extract_book
import Theorems.hex_8c.hex_37.Thm_Helfgott_etaU_coeff_summable_book
import Theorems.hex_50.hex_ce.Thm_Helfgott_sum_noncoprime_le_book
import Theorems.hex_b1.hex_f7.Thm_Helfgott_cor_7_1_3_book
import Theorems.hex_e0.hex_72.Thm_Helfgott_norm_expTsum_le_of_chars_book
import Theorems.hex_69.hex_e3.Thm_Helfgott_etaStar_char_assembly2_book
import Theorems.hex_0b.hex_90.Thm_Helfgott_etaStar_core2_MDE_bound_v3_book
import Theorems.hex_bb.hex_ec.Thm_Helfgott_norm_fourier_etaU_le_first_book
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Helfgott

/-- etaStar(n/x) = etaU(n/(x/49)) for x ≠ 0. -/
theorem etaStar_div_eq_etaU_div {x : ℝ} (hx0 : x ≠ 0) (n : ℕ) :
    etaStar ((n : ℝ) / x) = etaU ((n : ℝ) / (x / 49)) := by
  rw [show (n : ℝ) / (x / 49) = 49 * ((n : ℝ) / x) by field_simp]
  rfl

/-- ZMod val bridge. -/
theorem zmod_val_bridge (q : ℕ) [NeZero q] (a : ℤ) :
    ((((a : ZMod q).val : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) =
      (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) := by
  have hvalZ : ((a : ZMod q).val : ℤ) = a % q := ZMod.val_intCast (n := q) a
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (n := q))
  have heq : (((a : ZMod q).val : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ)) = -((a / q : ℤ) : ℝ) := by
    rw [show ((a : ZMod q).val : ℝ) = (((a : ZMod q).val : ℤ) : ℝ) by norm_num]
    rw [hvalZ]
    have hem : a % q + (a / q : ℤ) * (q : ℤ) = a := Int.emod_add_ediv_mul a q
    have : (a % q : ℤ) = a - (a / q : ℤ) * (q : ℤ) := by linarith
    rw [this]
    rw [Int.cast_sub, Int.cast_mul]
    field_simp [hq0]
    simp [Nat.cast_id]
  rw [← sub_eq_zero]
  rw [← QuotientAddGroup.mk_sub]
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨-(a / q : ℤ), ?_⟩
  simpa [zsmul_eq_mul, mul_one] using heq.symm

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hcop : IsCoprime a (q : ℤ)) (α : AddCircle (1 : ℝ))
    (hlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49))
    (hhi : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by
  have hx0 : (0 : ℝ) < x := by nlinarith [hx]
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hqpos : 0 < q := by omega
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  set y : ℝ := x / 49 with hydef
  have hy0 : 0 < y := by rw [hydef]; positivity
  have hy1e25 : (1e25 : ℝ) ≤ y := by
    rw [hydef, le_div_iff₀ (by norm_num : (0:ℝ) < 49)]; nlinarith [hx]
  -- Step 1: delta extraction
  obtain ⟨δ, hδeq, hδlo, hδhi⟩ := etaStar_gap_delta_extract_book x hx q a hq hqle α hlo hhi
  -- Step 2: coefficients and summability
  set c : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ) with hcdef
  have hc : Summable fun n => ‖c n‖ := by
    rw [hcdef]; exact etaU_coeff_summable_book hy0
  -- Step 3: K and hK
  set K : ℕ := ⌈2 * Real.log y / Real.log 2⌉₊ + 1 with hKdef
  have hl2 : 0.693 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hK : y ^ 2 ≤ 2 ^ K := by
    have h1 : 2 * Real.log y / Real.log 2 ≤ K := by
      have := Nat.le_ceil (2 * Real.log y / Real.log 2); push_cast [K]; linarith
    have : Real.log (y ^ 2) ≤ Real.log ((2:ℝ) ^ K) := by
      rw [Real.log_pow, Real.log_pow]
      rw [div_le_iff₀ (by linarith)] at h1; push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 this
  -- Step 4: D bound
  have hDval := sum_noncoprime_le_book hy1e25 hq hK
  set D : ℝ := 6.2 * K * Real.log q + 1 with hDdef
  have hD' : ∑' n, ‖c n - coprimePart q c n‖ ≤ D := by
    rw [hDdef]; simpa [hcdef] using hDval
  -- Step 5: b and IsUnit
  set b : ZMod q := (a : ZMod q) with hbdef
  have hb : IsUnit b := by
    rw [hbdef]; exact (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr hcop.symm
  have hzv : ((b.val : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) =
      (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) := by
    rw [hbdef]; exact zmod_val_bridge q a
  -- Step 6: M, E, D numeric bounds
  set M : ℂ := 𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ) with hMdef
  set E : ℝ := (1e-17 + 4.7e6 / Real.sqrt y) * y with hEdef
  have hKupper : (K : ℝ) ≤ 3 * Real.log y + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log y / Real.log 2 by
      have := Real.log_nonneg (show (1 : ℝ) ≤ y by linarith)
      positivity)
    have hlog2 : (2 : ℝ) ≤ 3 * Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hquot : 2 * Real.log y / Real.log 2 ≤ 3 * Real.log y := by
      rw [div_le_iff₀ (by linarith)]
      have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hlog2 hly]
    push_cast [K]
    linarith
  have hδne : -δ ≠ 0 := by
    intro h
    have hδ0 : 0 < |δ| := lt_of_lt_of_le (by positivity) hδlo
    rw [neg_eq_zero] at h
    simp [h] at hδ0
  have hF : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ)‖ ≤ 1 / |δ| := by
    have hδne : -δ ≠ 0 := by
      intro h
      have hδ0 : 0 < |δ| := lt_of_lt_of_le (by positivity) hδlo
      rw [neg_eq_zero] at h
      simp [h] at hδ0
    have h := norm_fourier_etaU_le_first_book hδne
    rwa [abs_neg] at h
  obtain ⟨hMlip, hDlip, hD0, hElip, hE0⟩ :=
    etaStar_core2_MDE_bound_v3_book hy1e25 hq hqle hK hδlo hKupper hF
  have hMdiv : ‖M‖ / q.totient ≤ 0.01125 * y := by rw [hMdef]; exact hMlip
  have hDbd : D ≤ 2e-9 * y := by rw [hDdef]; exact hDlip
  have hEbd : E ≤ (1.4874e-6 + 1e-17) * y := by rw [hEdef]; exact hElip
  -- Step 7: character bound
  have hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖Schar ψ⁻¹.primitiveCharacter c ((δ / y : ℝ) : AddCircle (1 : ℝ)) -
        (if ψ = 1 then M else 0)‖ ≤ E := by
    intro ψ
    set d := ψ⁻¹.conductor with hddef
    haveI : NeZero d := ⟨DirichletCharacter.conductor_ne_zero _⟩
    have hdq : d ∣ q := DirichletCharacter.conductor_dvd_level _
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
    have hdq' : (d:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hdq
    have hδd : |δ| ≤ 4 * 300000 / d := by
      have : 8 * 150000 / (q:ℝ) ≤ 4 * 300000 / (d:ℝ) := by
        rw [div_le_div_iff₀ hq0 hd0]; nlinarith
      linarith
    have key := cor_7_1_3_book hy1e25 (hdq'.trans hqle) (ψ⁻¹.primitiveCharacter)
      (DirichletCharacter.primitiveCharacter_isPrimitive ψ⁻¹) hδd
    have hiff : (ψ = 1) ↔ (d = 1) := by
      rw [← inv_eq_one, DirichletCharacter.eq_one_iff_conductor_eq_one]
    have hif : (if ψ = 1 then M else 0) =
        (if d = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0) := by
      rw [hMdef]
      by_cases h : ψ = 1
      · rw [if_pos h, if_pos (hiff.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
    rw [hif]
    rw [hEdef]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hy0.le)
    have hsd : 1 ≤ Real.sqrt (d:ℝ) := by
      rw [Real.le_sqrt (by norm_num) hd0.le]; exact_mod_cast hd1
    have : 4.7e6 / Real.sqrt (d:ℝ) ≤ 4.7e6 := div_le_self (by norm_num) hsd
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
    have : 4.7e6 / Real.sqrt (d:ℝ) / Real.sqrt y ≤ 4.7e6 / Real.sqrt y :=
      div_le_div_of_nonneg_right this hsy.le
    linarith
  -- Step 8: apply norm_expTsum
  have hkey := norm_expTsum_le_of_chars_book hc (δ / y) hb hD' hchar
  -- Step 9: bridge coordinatedExpSum to expSum c
  have hα : α = (((b.val : ℝ) / (q : ℝ) + δ / y : ℝ) : AddCircle (1 : ℝ)) := by
    have hsum : (((δ / (x / 49) : ℝ)) : AddCircle (1 : ℝ)) + (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) = α := by
      rw [hδeq]; abel
    rw [← hsum, ← hzv, ← AddCircle.coe_add]
    congr 1
    rw [← hydef]; ring
  have hcoord1 : coordinatedExpSum etaStar x α =
      expSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (etaU ((n : ℝ) / (x / 49)) : ℂ)) α := by
    unfold coordinatedExpSum
    congr 2
    ext n
    rw [Complex.ofReal_mul, etaStar_div_eq_etaU_div hxne n]
  have hceq : (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (etaU ((n : ℝ) / (x / 49)) : ℂ)) = c := by
    funext n
    rw [hcdef, ← hydef]
    simp only [Complex.ofReal_mul]
  have hcoord : ‖coordinatedExpSum etaStar x α‖ = ‖expSum c α‖ := by
    rw [hcoord1, hceq]
  -- Step 10: assemble
  have hasm := etaStar_char_assembly2_book x hx y hydef.symm q hq hqle M E D hMdiv hEbd hDbd hD0 hE0 hy0
  rw [hcoord, hα]
  exact hkey.trans hasm
