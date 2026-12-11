-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_4_1_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:22:57.21698+00:00
-- url     : https://prove2.me/submissions/369e6589-a3bb-4a4d-bc99-f69f5f9168d3

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Theorems.hex_b3.hex_14.Thm_RamanujanLostNotebook_PartI_theorem_3_3_1_b
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
import Theorems.hex_e0.hex_93.Thm_RamanujanLostNotebook_PartI_theorem_3_3_2_a
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_4_1_d`

Title: Special cubic value d.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.1, p. 100, eq. (3.4.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter03.RRThetaBridge (qPochR_cast)
open RNotes.PartI.Chapter02 (qPochR)

set_option maxHeartbeats 1000000

/-- The cubic continued fraction is real at a real point of `(0,1)`. -/
private lemma d_ch03Cubic_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter03.RRThetaBridge (qPochR_cast)
open RNotes.PartI.Chapter02 (qPochR)
set_option maxHeartbeats 1000000
theorem solution  :
    (ch03CubicConverges ((ch03SignedRoot (Real.exp ((-(Real.sqrt 2)) * Real.pi))) : ℂ)) ∧
    (ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) = (-2 + Real.sqrt 6) / 2) := by
  set q : ℝ := Real.exp (-Real.sqrt 2 * Real.pi) with hqdef
  set r : ℝ := Real.exp (-Real.sqrt 2 * Real.pi / 3) with hrdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hr1 : r < 1 := by
    rw [hrdef, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hr2norm : ‖((r : ℂ) ^ 2)‖ < 1 := by
    rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact pow_lt_one₀ hr0.le hr1 (by norm_num)
  -- Convergence of the signed cube root.
  have hroot : ch03SignedRoot q = r := by
    rw [hqdef, hrdef]
    have h := (signed_root_exp (c := Real.sqrt 2 * Real.pi) (by positivity)).1
    convert h using 2 <;> ring
  have hconv : ch03CubicConverges ((ch03SignedRoot (Real.exp ((-(Real.sqrt 2)) * Real.pi))) : ℂ) := by
    rw [show Real.exp ((-(Real.sqrt 2)) * Real.pi) = q by rw [hqdef], hroot]
    exact (entry_3_3_1_a _ hrnorm).1
  refine ⟨hconv, ?_⟩
  -- Realness of the two values.
  have hroot2 : ch03SignedRoot (q ^ 2) = r ^ 2 := by
    rw [hqdef, hrdef]
    have h := (signed_root_exp (c := 2 * Real.sqrt 2 * Real.pi) (by positivity)).1
    have hq2 : (Real.exp (-Real.sqrt 2 * Real.pi)) ^ 2 = Real.exp (-(2 * Real.sqrt 2 * Real.pi)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hq2, h]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hu_eq : ch03CubicReal q = (ch03Cubic (r : ℂ)).re := by
    unfold ch03CubicReal
    rw [hroot]
  have hw_eq : ch03CubicReal (q ^ 2) = (ch03Cubic ((r : ℂ) ^ 2)).re := by
    unfold ch03CubicReal
    rw [hroot2]
    rw [show ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 by push_cast; ring]
  have huC : ch03Cubic (r : ℂ) = (ch03CubicReal q : ℂ) := by
    rw [hu_eq]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact d_ch03Cubic_im_zero hr0 hr1
  have hwC : ch03Cubic ((r : ℂ) ^ 2) = (ch03CubicReal (q ^ 2) : ℂ) := by
    rw [hw_eq]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      have h := d_ch03Cubic_im_zero (pow_pos hr0 2) (pow_lt_one₀ hr0.le hr1 (by norm_num))
      rw [show ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 by push_cast; ring] at h
      exact h
  -- Entry 3.3.1(b): u^2 + 2 w^2 u - w = 0.
  have hb := theorem_3_3_1_b (r : ℂ) hrnorm
  have hbC : ch03Cubic (r : ℂ) ^ 2 + 2 * ch03Cubic ((r : ℂ) ^ 2) ^ 2 * ch03Cubic (r : ℂ) -
      ch03Cubic ((r : ℂ) ^ 2) = 0 := hb.2.2
  rw [huC, hwC] at hbC
  have hbR : ch03CubicReal q ^ 2 + 2 * ch03CubicReal (q ^ 2) ^ 2 * ch03CubicReal q -
      ch03CubicReal (q ^ 2) = 0 := by
    have h := congrArg Complex.re hbC
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im] at h
    norm_num at h
    exact h
  -- Cubic reciprocity at alpha = 1/sqrt 2, beta = sqrt 2.
  have hαβ : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]
  have ha := theorem_3_3_2_a (1 / Real.sqrt 2) (Real.sqrt 2)
    (by positivity) (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)) hαβ
  have hua : ch03CubicReal (Real.exp (-2 * Real.pi * (1 / Real.sqrt 2))) = ch03CubicReal q := by
    rw [hqdef]
    have harg : -2 * Real.pi * (1 / Real.sqrt 2) = -Real.sqrt 2 * Real.pi := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [harg]
  have hwa : ch03CubicReal (Real.exp (-2 * Real.pi * Real.sqrt 2)) = ch03CubicReal (q ^ 2) := by
    rw [hqdef]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have haR : (4 * ch03CubicReal q ^ 2 + 1 / ch03CubicReal q - 3) *
      (4 * ch03CubicReal (q ^ 2) ^ 2 + 1 / ch03CubicReal (q ^ 2) - 3) = 27 := by
    have h := ha.2.2.2.2
    rw [hua, hwa] at h
    exact h
  -- Nonzero and positivity.
  have hu_ne : ch03CubicReal q ≠ 0 := by
    have := (cubic_product_real_signs hq0 hq1).1
    exact ne_of_gt this
  have hu_pos : 0 < ch03CubicReal q := (cubic_product_real_signs hq0 hq1).1
  have hw_ne : ch03CubicReal (q ^ 2) ≠ 0 := by
    have hq20 : 0 < q ^ 2 := pow_pos hq0 2
    have hq21 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    exact ne_of_gt (cubic_product_real_signs hq20 hq21).1
  -- Eliminate w.
  have hWw : 4 * ch03CubicReal (q ^ 2) ^ 2 + 1 / ch03CubicReal (q ^ 2) - 3 =
      (1 - 2 * ch03CubicReal q ^ 3 - 3 * ch03CubicReal q ^ 2) / ch03CubicReal q ^ 2 := by
    have h1 : ch03CubicReal (q ^ 2) = 2 * ch03CubicReal q * ch03CubicReal (q ^ 2) ^ 2 +
        ch03CubicReal q ^ 2 := by nlinarith [hbR]
    have h2 : ch03CubicReal (q ^ 2) ^ 2 =
        (ch03CubicReal (q ^ 2) - ch03CubicReal q ^ 2) / (2 * ch03CubicReal q) := by
      field_simp [hu_ne]
      linarith [hbR]
    have h3 : 1 / ch03CubicReal (q ^ 2) =
        (1 - 2 * ch03CubicReal q * ch03CubicReal (q ^ 2)) / ch03CubicReal q ^ 2 := by
      field_simp [hu_ne, hw_ne]
      linarith [hbR]
    rw [h2, h3]
    field_simp [hu_ne]
    ring
  have hquad : 2 * ch03CubicReal q ^ 2 + 4 * ch03CubicReal q - 1 = 0 := by
    have h := haR
    rw [hWw] at h
    have hu2 : ch03CubicReal q ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    have h' : (4 * ch03CubicReal q ^ 2 + 1 / ch03CubicReal q - 3) *
        (1 - 2 * ch03CubicReal q ^ 3 - 3 * ch03CubicReal q ^ 2) =
        27 * ch03CubicReal q ^ 2 := by
      field_simp [hu2] at h ⊢
      exact h
    have h2 : (4 * ch03CubicReal q ^ 3 + 1 - 3 * ch03CubicReal q) *
        (1 - 2 * ch03CubicReal q ^ 3 - 3 * ch03CubicReal q ^ 2) =
        27 * ch03CubicReal q ^ 3 := by
      have h3 := congrArg (fun x => x * ch03CubicReal q) h'
      field_simp [hu_ne] at h3
      linarith [h3]
    have hneg : -4 * ch03CubicReal q ^ 4 + 2 * ch03CubicReal q ^ 3 - 3 * ch03CubicReal q ^ 2 -
        ch03CubicReal q - 1 < 0 := by
      have h1 : 0 < ch03CubicReal q ^ 2 := pow_pos hu_pos 2
      have h2 : 0 < 4 * ch03CubicReal q ^ 2 - 2 * ch03CubicReal q + 3 := by
        nlinarith [sq_nonneg (ch03CubicReal q - 1/4)]
      have h3 : 0 < ch03CubicReal q ^ 2 * (4 * ch03CubicReal q ^ 2 - 2 * ch03CubicReal q + 3) :=
        mul_pos h1 h2
      nlinarith
    have hfac : (2 * ch03CubicReal q ^ 2 + 4 * ch03CubicReal q - 1) *
        (-4 * ch03CubicReal q ^ 4 + 2 * ch03CubicReal q ^ 3 - 3 * ch03CubicReal q ^ 2 -
          ch03CubicReal q - 1) = 0 := by
      ring_nf
      ring_nf at h2
      linarith [h2]
    have hne : -4 * ch03CubicReal q ^ 4 + 2 * ch03CubicReal q ^ 3 - 3 * ch03CubicReal q ^ 2 -
        ch03CubicReal q - 1 ≠ 0 := ne_of_lt hneg
    exact (mul_eq_zero.mp hfac).resolve_right hne
  -- Root selection.
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hu_val : ch03CubicReal q = (-2 + Real.sqrt 6) / 2 := by
    nlinarith [hquad, hu_pos, hs, hs_pos]
  rw [hqdef] at hu_val
  exact hu_val
