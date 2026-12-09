-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_2_p05
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T20:01:35.393106+00:00
-- url     : https://prove2.me/submissions/aaa1e7db-f781-495c-a4be-82ac529d0f98

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Theorems.hex_38.hex_83.Thm_RamanujanLostNotebook_PartI_entry_1_7_1_p03
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_2_p05`

Title: U2, V2 dissection component 5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.2, p. 42, eq. (1.9.21).
Follows from: entry_1_7_1_p03 (Entry 1.7.1(iii)) at `t = Real.log q / 2`,
with `exp (log q / 2) = sqrt q` and `exp (log q / 10)^5 = sqrt q`.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((ramanujanTheta ((q : ℂ)) (((q : ℂ) ^ 4))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 2) * (thetaPsi (((q : ℂ) ^ 5))))) = ((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) + 1) * (ch1R (((Real.log q : ℂ) / 2)))) := by
  let t : ℂ := (Real.log q : ℂ)
  let q' : ℝ := Real.sqrt q
  have hq'0 : 0 < q' := Real.sqrt_pos.mpr h0
  have hq'1 : q' < 1 := by
    nlinarith [Real.sq_sqrt h0.le, h1, sq_nonneg (q' - 1)]
  have hq'sq : q' ^ 2 = q := Real.sq_sqrt h0.le
  let t' : ℂ := (Real.log q' : ℂ)
  have ht' : t'.re < 0 := by
    dsimp [t']
    exact Real.log_neg hq'0 hq'1
  have hexp' : Complex.exp t' = (q' : ℂ) := by
    dsimp [t']
    rw [← Complex.ofReal_exp, Real.exp_log hq'0]
  have ht_eq : t = 2 * t' := by
    dsimp [t, t']
    rw [show Real.log q = 2 * Real.log q' by
      rw [← hq'sq, Real.log_pow]; push_cast; ring]
    push_cast
    ring
  have hq'2 : (q' : ℂ) ^ 2 = (q : ℂ) := by
    rw [← hq'sq]; norm_num
  have hq'8 : (q' : ℂ) ^ 8 = (q : ℂ) ^ 4 := by
    rw [show (8:ℕ) = 2*4 by norm_num, pow_mul, hq'2]
  have hq'10 : (q' : ℂ) ^ 10 = (q : ℂ) ^ 5 := by
    rw [show (10:ℕ) = 2*5 by norm_num, pow_mul, hq'2]
  have h713 := entry_1_7_1_p03 t' ht'
  rw [hexp'] at h713
  rw [hq'2, hq'8, hq'10] at h713
  have hx5 : (Complex.exp (t' / 5)) ^ 5 = (q' : ℂ) := by
    rw [← Complex.exp_nat_mul]
    rw [show ((5:ℕ) : ℂ) * (t' / 5) = t' by push_cast; ring]
    exact hexp'
  have hx5' : Complex.exp (t / 5) = (Complex.exp (t' / 5)) ^ 2 := by
    rw [ht_eq]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hx2 : Complex.exp (t / 2) = (q' : ℂ) := by
    rw [ht_eq]
    rw [show 2 * t' / 2 = t' by ring]
    exact hexp'
  have hR2 : ch1R (t / 2) = ch1R t' := by
    rw [ht_eq]
    congr 1
    ring
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact h1
  have hq'c : (q' : ℂ) ≠ 0 := by
    rw [← hexp']; exact Complex.exp_ne_zero _
  have hq'norm : ‖(q' : ℂ)‖ < 1 := by
    rw [← hexp', Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht'
  have hx : Complex.exp (t' / 5) ≠ 0 := Complex.exp_ne_zero _
  have hch : ch1R t' ≠ 0 := by
    rw [p71_ch1R_prod t' ht', hexp']
    apply div_ne_zero
    · apply mul_ne_zero (Complex.exp_ne_zero _)
      apply mul_ne_zero
      · simpa only [pow_one] using
          p71_qPoch_ne _ hq'c hq'norm 1 5 (by norm_num) (by norm_num)
      · exact p71_qPoch_ne _ hq'c hq'norm 4 5 (by norm_num) (by norm_num)
    · apply mul_ne_zero
      · exact p71_qPoch_ne _ hq'c hq'norm 2 5 (by norm_num) (by norm_num)
      · exact p71_qPoch_ne _ hq'c hq'norm 3 5 (by norm_num) (by norm_num)
  have hf : ramanujanTheta (q:ℂ) ((q:ℂ)^4) =
      ch1R t' * (thetaPsi (q:ℂ) + (q':ℂ) * thetaPsi ((q:ℂ)^5)) / Complex.exp (t'/5) := by
    rw [eq_div_iff hx]
    rw [eq_div_iff hch] at h713
    linear_combination -h713
  have hpsi : thetaPsi ((q:ℂ)^5) ≠ 0 := by
    rw [e192_psi_platform]
    exact RNotes.PartII.Chapter04.Entry_4_2_6.psi_ne_zero _ (by
      change ‖(q : ℂ) ^ 5‖ < 1
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqnorm (by norm_num))
  change ramanujanTheta (q:ℂ) ((q:ℂ)^4) / ((Complex.exp (t/5))^2 * thetaPsi ((q:ℂ)^5)) =
    ((thetaPsi (q:ℂ) / (Complex.exp (t/2) * thetaPsi ((q:ℂ)^5))) + 1) * ch1R (t/2)
  rw [hx5', hx2, hR2, hf]
  rw [show ((Complex.exp (t' / 5)) ^ 2) ^ 2 = (Complex.exp (t' / 5)) ^ 4 by ring]
  field_simp [hx, hq'c, hpsi]
  rw [← hx5]
  ring
