-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_3_1_d2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:39:01.72293+00:00
-- url     : https://prove2.me/submissions/69b16d65-9756-47c4-b823-8a68f5e174d0

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c6.hex_5c.Def_RNotes_P2M_PartI_entry_3_3_1_d2_aux
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_3_1_d2`

Title: Cubic radical identity d2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 95.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ((ch03CubicReal q) ≠ 0) ∧
    (ch03CubicConverges ((ch03SignedRoot q) : ℂ)) ∧
    ((q * (((eulerF ((q : ℂ) ^ 3))).re ^ 12)) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 3) * ((q : ℂ) ^ 3) ^ k)) ∧
    (1 / ch03CubicReal q + 4 * ch03CubicReal q ^ 2 = Real.rpow (27 + (eulerF (q : ℂ)).re ^ 12 / (q * (eulerF ((q : ℂ) ^ 3)).re ^ 12)) (1 / 3 : ℝ)) := by
  set r : ℝ := ch03SignedRoot q with hrdef
  have hr0 : 0 < r := by
    rw [hrdef, signed_root_pos hq]
    exact Real.rpow_pos_of_pos hq _
  have hr1 : r < 1 := by
    rw [hrdef, signed_root_pos hq]
    have h := Real.rpow_lt_rpow hq.le hq1 (by norm_num : (0:ℝ) < 1/3)
    simpa using h
  have hcube : r^3 = q := by
    rw [hrdef, signed_root_pos hq]
    have h := Real.rpow_inv_natCast_pow (x := q) (n := 3) hq.le (by norm_num)
    simpa [one_div] using h
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hr0c : (r : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hr0
  have hq_ne_c : (q : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hq
  set u : ℝ := ch03CubicReal q with hu_def
  have hu : ch03Cubic (r : ℂ) = (u : ℂ) := by
    rw [hu_def]
    unfold ch03CubicReal
    rw [hrdef]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact d2_ch03Cubic_im_zero hr0 hr1
  have hGne : ch03Cubic (r : ℂ) ≠ 0 := (entry_3_3_1_d1 (r : ℂ) hrnorm hr0c).1
  have hreal_ne : ch03CubicReal q ≠ 0 := by
    intro h
    apply hGne
    rw [hu, hu_def, h, Complex.ofReal_zero]
  have hconv : ch03CubicConverges ((ch03SignedRoot q) : ℂ) := by
    rw [← hrdef]
    exact (entry_3_3_1_d1 (r : ℂ) hrnorm hr0c).2.1
  have hq3_abs : |q^3| < 1 := by
    rw [abs_of_pos (pow_pos hq 3)]
    exact pow_lt_one₀ hq.le hq1 (by norm_num)
  have hq_abs : |q| < 1 := by
    rw [abs_of_pos hq]; exact hq1
  have hE_q : eulerF (q : ℂ) = ((RNotes.PartI.Chapter02.qPochR q q : ℝ) : ℂ) := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]
    simpa using (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast q q hq_abs).symm
  have hE_q3 : eulerF ((q : ℂ)^3) = ((RNotes.PartI.Chapter02.qPochR (q^3) (q^3) : ℝ) : ℂ) := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]
    have h := (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (q^3) (q^3) hq3_abs).symm
    rw [show ((q^3 : ℝ) : ℂ) = (q:ℂ)^3 by push_cast; ring] at h
    exact h
  have hE1_pos : 0 < RNotes.PartI.Chapter02.qPochR q q :=
    RNotes.PartI.Chapter02.qPochR_pos q q hq_abs hq_abs
  have hE3_pos : 0 < RNotes.PartI.Chapter02.qPochR (q^3) (q^3) :=
    RNotes.PartI.Chapter02.qPochR_pos (q^3) (q^3) hq3_abs hq3_abs
  have hconj3 : q * ((eulerF ((q : ℂ) ^ 3)).re ^ 12) ≠ 0 := by
    apply mul_ne_zero (ne_of_gt hq)
    apply pow_ne_zero
    rw [hE_q3, Complex.ofReal_re]
    exact ne_of_gt hE3_pos
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]; exact hq1
  have hq3norm : ‖((q : ℂ) ^ 3)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hqnorm (by norm_num)
  have hM1 : Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k) := by
    have h := (summable_geometric_of_norm_lt_one (x := (q : ℂ)) hqnorm).mul_left (-(q : ℂ))
    convert Complex.multipliable_one_add_of_summable h using 1
    ext k
    ring
  have hM2 : Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 3) * ((q : ℂ) ^ 3) ^ k) := by
    have h := (summable_geometric_of_norm_lt_one (x := (q : ℂ)^3) hq3norm).mul_left (-((q : ℂ)^3))
    convert Complex.multipliable_one_add_of_summable h using 1
    ext k
    ring
  have hW := d2_W (r : ℂ) hrnorm hr0c
  have hq3c : ((r : ℂ) ^ 3) = (q : ℂ) := by
    calc ((r : ℂ) ^ 3) = ((r^3 : ℝ) : ℂ) := by push_cast; ring
      _ = (q : ℂ) := by rw [hcube]
  have hq9c : ((r : ℂ) ^ 9) = ((q : ℂ) ^ 3) := by
    have h9 : r^9 = q^3 := by rw [show r^9 = (r^3)^3 by ring, hcube]
    calc ((r : ℂ) ^ 9) = ((r^9 : ℝ) : ℂ) := by push_cast; ring
      _ = ((q^3 : ℝ) : ℂ) := by rw [h9]
      _ = ((q : ℂ) ^ 3) := by push_cast; ring
  rw [hq9c, hq3c, hu] at hW
  rw [hE_q, hE_q3] at hW
  have hWu : (1/(u : ℂ) + 4*(u : ℂ)^2) = (((1/u + 4*u^2 : ℝ)) : ℂ) := by
    push_cast
    field_simp [show (u : ℂ) ≠ 0 by exact_mod_cast (by rw [hu_def]; exact hreal_ne)]
  rw [hWu] at hW
  have hW_real : ((1/u + 4*u^2)^3 - 27) * q *
      (RNotes.PartI.Chapter02.qPochR (q^3) (q^3))^12 =
      (RNotes.PartI.Chapter02.qPochR q q)^12 := by
    have h' : ((((1/u + 4*u^2)^3 - 27) * q *
        (RNotes.PartI.Chapter02.qPochR (q^3) (q^3))^12 : ℝ) : ℂ) =
        (((RNotes.PartI.Chapter02.qPochR q q)^12 : ℝ) : ℂ) := by
      push_cast at hW ⊢
      exact hW
    exact Complex.ofReal_inj.mp h'
  have hden : q * (RNotes.PartI.Chapter02.qPochR (q^3) (q^3))^12 ≠ 0 := by
    apply mul_ne_zero (ne_of_gt hq)
    exact pow_ne_zero 12 (ne_of_gt hE3_pos)
  have hWu3 : (1/u + 4*u^2)^3 = 27 +
      (RNotes.PartI.Chapter02.qPochR q q)^12 /
        (q * (RNotes.PartI.Chapter02.qPochR (q^3) (q^3))^12) := by
    have h := hW_real
    field_simp [hden] at h ⊢
    linear_combination h
  have hWu_pos : 0 < 1/u + 4*u^2 := by
    have hu_pos : 0 < u := by
      rw [hu_def]
      exact (cubic_product_real_signs hq hq1).1
    positivity
  have hmain : 1 / ch03CubicReal q + 4 * ch03CubicReal q ^ 2 =
      Real.rpow (27 + (eulerF (q : ℂ)).re ^ 12 /
        (q * (eulerF ((q : ℂ) ^ 3)).re ^ 12)) (1 / 3 : ℝ) := by
    have hE1 : (eulerF (q : ℂ)).re = RNotes.PartI.Chapter02.qPochR q q := by
      rw [hE_q, Complex.ofReal_re]
    have hE3 : (eulerF ((q : ℂ) ^ 3)).re = RNotes.PartI.Chapter02.qPochR (q^3) (q^3) := by
      rw [hE_q3, Complex.ofReal_re]
    rw [hE1, hE3]
    rw [show 1 / ch03CubicReal q + 4 * ch03CubicReal q ^ 2 = 1/u + 4*u^2 by rw [hu_def]]
    rw [← hWu3]
    have h := Real.rpow_inv_natCast_pow (x := (1/u + 4*u^2)^3) (n := 3)
      (by positivity) (by norm_num)
    have h1 : 0 ≤ ((1/u + 4*u^2)^3) ^ ((3:ℝ)⁻¹) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ 1/u + 4*u^2 := le_of_lt hWu_pos
    have heq : ((1/u + 4*u^2)^3) ^ ((3:ℝ)⁻¹) = 1/u + 4*u^2 :=
      (pow_left_inj₀ h1 h2 (by norm_num : (3:ℕ) ≠ 0)).mp h
    simpa [one_div] using heq.symm
  exact ⟨hreal_ne, hconv, hconj3, hM1, hM2, hmain⟩

