-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_7_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:06.9429+00:00
-- url     : https://prove2.me/submissions/23bb0935-d881-42f9-afc1-4383fb914aeb

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_87.hex_ef.Def_RamanujanLostNotebook_PartI_ch15_ch15V15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0d.hex_6f.Def_RNotes_PartI_Chapter15_Entry_15_7_1_Real
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_7_4`

Title: Differential equation on the increasing order-15 branch.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.7.4, p. 350, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15 Set Filter intervalIntegral
open scoped Topology BigOperators
open RNotes.PartI.Chapter15.Entry1571Real
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period (eulerDisk643)

private theorem m1574_abs_pow_lt {x : ℝ} (hx : |x| < 1)
    {d : ℕ} (hd : 0 < d) : |x ^ d| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) hx (by omega)

private theorem m1574_complexEuler {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) =
      (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
  have hm := (RNotes.PartI.Chapter02.qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    _ = ∏' n : ℕ, Complex.ofRealHom (1 - x * x ^ n) := by
      unfold qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_pow]
    _ = _ := hm.symm

private theorem m1574_f_eq_real {x : ℝ} (hx : |x| < 1) :
    f x = RNotes.PartI.Chapter02.qPochR x x := by
  unfold f
  rw [m1574_complexEuler hx, Complex.ofReal_re]

private theorem m1574_complex_f_eq {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) = (f x : ℂ) := by
  rw [m1574_complexEuler hx, m1574_f_eq_real hx]

private theorem m1574_disk_cast {x : ℝ} (hx : |x| < 1) :
    eulerDisk643 (x : ℂ) = (f x : ℂ) := by
  rw [← m1574_complex_f_eq hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor, pow_succ, mul_comm]

private theorem m1574_square_derivative {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) :
    (deriv vNat x) ^ 2 = J x ^ 2 * P (vNat x) := by
  have ha : |x| < 1 := by
    simpa [abs_of_pos hx] using hx1
  have hc : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hc0 : (x : ℂ) ≠ 0 := by
    exact_mod_cast hx.ne'
  have h := RNotes.PartI.Chapter15.Entry1571Modular.squared_nome
    (x : ℂ) hc hc0
  try dsimp only at h
  simp only [← Complex.ofReal_pow] at h
  rw [m1574_disk_cast ha,
    m1574_disk_cast (m1574_abs_pow_lt ha (by decide : 0 < 3)),
    m1574_disk_cast (m1574_abs_pow_lt ha (by decide : 0 < 5)),
    m1574_disk_cast (m1574_abs_pow_lt ha (by decide : 0 < 15))] at h
  have hreal (d : ℕ) (hd : 0 < d) :
      RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum
          d d (x : ℂ) = (M d x : ℂ) := by
    unfold M
    apply Complex.ext
    · simp
    · have hsum :=
        RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm_summable
          d d hd hd hc
      have hweighted :
          ((x : ℂ) *
            RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum
              d d (x : ℂ)).im = 0 := by
        rw [RNotes.PartI.Chapter02.ProductDerivative.mul_movingLambertSum
          d d hd]
        have h' := Complex.hasSum_im hsum.hasSum
        have hterm (n : ℕ) :
            (RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
              d d (x : ℂ) n).im = 0 := by
          have ht :
              RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
                  d d (x : ℂ) n = (term x (d * (n + 1)) : ℂ) := by
            unfold RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
              term
            rw [show d + d * n = d * (n + 1) by ring]
            push_cast <;> rfl
          rw [ht, Complex.ofReal_im]
        have ht :
            (fun n =>
              (RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
                d d (x : ℂ) n).im) = fun _ : ℕ => (0 : ℝ) :=
          funext hterm
        rw [ht] at h'
        exact h'.unique hasSum_zero
      have hmul :
          x *
            (RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum
              d d (x : ℂ)).im = 0 := by
        simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] using hweighted
      simpa only [Complex.ofReal_im] using
        (mul_eq_zero.mp hmul).resolve_left hx.ne'
  rw [hreal 1 (by decide), hreal 15 (by decide),
    hreal 3 (by decide), hreal 5 (by decide)] at h
  have hr :
      (vNat x * D x) ^ 2 = (x * J x) ^ 2 * P (vNat x) := by
    unfold vNat D J P
    exact_mod_cast h
  rw [(v_hasDerivAt hx hx1).deriv]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
  calc
    x ^ 2 * (vNat x * D x / x) ^ 2 = (vNat x * D x) ^ 2 := by
      field_simp [hx.ne'] <;> ring
    _ = (x * J x) ^ 2 * P (vNat x) := hr
    _ = x ^ 2 * (J x ^ 2 * P (vNat x)) := by ring

private theorem m1574_P_pos {x : ℝ}
    (hx : 0 < x) (hxq : x < qStar) :
    0 < P (vNat x) := by
  have hx1 := hxq.trans qStar_lt_one
  have h := m1574_square_derivative hx hx1
  have hd := deriv_pos_on_branch hx hxq
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J x)) hn
  linarith only [h, hm, pow_pos hd 2]

private lemma m1574_positive_square_eq {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  have hf : (a - b) * (a + b) = 0 := by
    nlinarith only [h]
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private theorem m1574_branch_deriv {t : ℝ}
    (ht : 0 < t) (htq : t < qStar) :
    HasDerivAt vNat (J t * Real.sqrt (P (vNat t))) t := by
  have ht1 := htq.trans qStar_lt_one
  have hp := m1574_P_pos ht htq
  have hsq :
      (deriv vNat t) ^ 2 =
        (J t * Real.sqrt (P (vNat t))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp.le, m1574_square_derivative ht ht1]
  have he := m1574_positive_square_eq
    (deriv_pos_on_branch ht htq)
    (mul_pos (J_pos ht ht1) (Real.sqrt_pos.2 hp)) hsq
  rw [← he]
  exact (v_hasDerivAt ht ht1).differentiableAt.hasDerivAt

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15 Set Filter intervalIntegral
open scoped Topology BigOperators
open RNotes.PartI.Chapter15.Entry1571Real
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period (eulerDisk643)
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 15)) :
    HasDerivAt ch15V15 (ch15F q * ch15F (q ^ 3) * ch15F (q ^ 5) * ch15F (q ^ 15) * Real.sqrt (1 - 10 * ch15V15 q - 13 * ch15V15 q ^ 2 + 10 * ch15V15 q ^ 3 + ch15V15 q ^ 4)) q := by
  have hf : ch15F = RNotes.PartI.Chapter15.f := by
    funext x
    unfold ch15F eulerF qPochInf RNotes.PartI.Chapter15.f
    congr 1
  have hv : ch15V15 = RNotes.PartI.Chapter15.Entry1571Real.vNat := by
    funext x
    simp only [ch15V15, RNotes.PartI.Chapter15.Entry1571Real.vNat, hf]
  rw [hv, hf]
  simpa only [RNotes.PartI.Chapter15.Entry1571Real.J,
    RNotes.PartI.Chapter15.Entry1571Real.P] using
    m1574_branch_deriv hq0
      (show q < RNotes.PartI.Chapter15.Entry1571Real.qStar from hq1)
