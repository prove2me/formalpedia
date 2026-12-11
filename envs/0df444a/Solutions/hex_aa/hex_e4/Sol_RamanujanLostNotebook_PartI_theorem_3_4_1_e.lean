-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_4_1_e
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:24:33.688324+00:00
-- url     : https://prove2.me/submissions/b10e7f96-f269-43a5-8a13-dd9fed3087e1

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
import Theorems.hex_a6.hex_15.Thm_RamanujanLostNotebook_PartI_theorem_3_4_1_d
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Theorems.hex_22.hex_51.Thm_RamanujanLostNotebook_PartI_theorem_3_3_1_c
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_4_1_e`

Title: Special cubic value e.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.1, p. 100, eq. (3.4.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

set_option maxHeartbeats 1000000

/-- Entry 3.3.1(b) at `q = r`: `1/G(r) = ψ(r)/(r ψ(r^9)) - 1`. -/
lemma entry_3_3_1_b_aux (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    1 / ch03Cubic r = thetaPsi r / (r * thetaPsi (r ^ 9)) - 1 := by
  have hn : ∀ k : ℕ, 0 < k → ‖r^k‖ < 1 := fun k hk => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by omega)
  have hG : ch03Cubic r = r * (RNotes.qPochhammerInfinity (r^3) (r^6) /
      RNotes.qPochhammerInfinity (r^9) (r^18) ^ 3) := by
    rw [ch03Cubic_eq r hr]; unfold H
    rw [show (r^3)^2 = r^6 by ring, show (r^3)^3 = r^9 by ring, show (r^3)^6 = r^18 by ring]
  have hf : RNotes.ramanujanTheta (r^3) (r^6) =
      RNotes.qPochhammerInfinity (-r^3) (r^9) * RNotes.qPochhammerInfinity (-r^6) (r^9) *
        RNotes.qPochhammerInfinity (r^9) (r^9) := by
    rw [RNotes.ramanujanTheta_eq_thetaProduct (r^3) (r^6) (pow_ne_zero 3 hr0)
      (pow_ne_zero 6 hr0) (by rw [show r^3 * r^6 = r^9 by ring]; exact hn 9 (by norm_num))]
    simp only [RNotes.ramanujanThetaProduct]
    rw [show r^3 * r^6 = r^9 by ring]
  have hE9 := RNotes.qPochhammerInfinity_even_odd (r^9) (r^9) (hn 9 (by norm_num))
  rw [show (r^9)^2 = r^18 by ring, show r^9 * r^9 = r^18 by ring] at hE9
  have hpsi9 : thetaPsi (r^9) = RNotes.qPochhammerInfinity (r^18) (r^18) *
      RNotes.qPochhammerInfinity (-r^9) (r^9) := by
    rw [b331_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct _ (hn 9 (by norm_num))]
    rw [show (r^9)^2 = r^18 by ring]
  have hM := b331_qpi_mod3 (-r^3) (r^3) (hn 3 (by norm_num))
  rw [show -r^3 * (r^3)^2 = -r^9 by ring, show -r^3 * r^3 = -r^6 by ring,
    show (r^3)^3 = r^9 by ring] at hM
  have hE1 := b331_euler (r^3) (hn 3 (by norm_num))
  rw [show (r^3)^2 = r^6 by ring] at hE1
  have hE3 := b331_euler (r^9) (hn 9 (by norm_num))
  rw [show (r^9)^2 = r^18 by ring] at hE3
  have hEne := b331_qpi_ne_zero (r^18) (r^18) (hn 18 (by norm_num)) (hn 18 (by norm_num))
  have hCne := left_ne_zero_of_mul_eq_one hE3
  have hFne := right_ne_zero_of_mul_eq_one hE1
  have h1' : RNotes.qPochhammerInfinity (-r^3) (r^9) * RNotes.qPochhammerInfinity (-r^6) (r^9) *
      RNotes.qPochhammerInfinity (-r^9) (r^9) * RNotes.qPochhammerInfinity (r^3) (r^6) = 1 := by
    rw [← hM]; exact hE1
  set A := RNotes.qPochhammerInfinity (-r^3) (r^9)
  set B := RNotes.qPochhammerInfinity (-r^6) (r^9)
  set C := RNotes.qPochhammerInfinity (-r^9) (r^9)
  set D := RNotes.qPochhammerInfinity (r^9) (r^18)
  set E := RNotes.qPochhammerInfinity (r^18) (r^18)
  set F := RNotes.qPochhammerInfinity (r^3) (r^6)
  have key : A * B * F = D := by linear_combination D * h1' - A * B * F * hE3
  have hden : r * (E * C) ≠ 0 := mul_ne_zero hr0 (mul_ne_zero hEne hCne)
  rw [hG, b331_psi_dissection r hr0 hr, hf, hE9, hpsi9]
  have hR : (A * B * (D * E) + r * (E * C)) / (r * (E * C)) - 1 =
      A * B * (D * E) / (r * (E * C)) := by
    rw [add_div, div_self hden]; ring
  rw [hR, ← mul_div_assoc, one_div_div, div_eq_div_iff (mul_ne_zero hr0 hFne) hden]
  linear_combination r * E * D * D * hE3 - r * E * D * key

/-- The cubic continued fraction is real at a real point of `(0,1)`. -/
private lemma e_ch03Cubic_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- (3.3.26) with `α = β = 1`. -/
lemma cubic_reciprocity_one :
    (1 + ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi))) ^ 2 = 3 / 2 := by
  have h := theorem_3_4_1_d.2
  rw [h]
  have hs : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

/-- (3.3.5): the cubic modular relation. -/
lemma cubic_modular_relation (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch03CubicReal q ^ 3 =
      ch03CubicReal (q^3) * (1 - ch03CubicReal (q^3) + ch03CubicReal (q^3)^2) /
        (1 + 2 * ch03CubicReal (q^3) + 4 * ch03CubicReal (q^3)^2) := by
  set r : ℝ := ch03SignedRoot q with hrdef
  have hr0 : 0 < r := by
    rw [hrdef, signed_root_pos hq0]
    exact Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := by
    rw [hrdef, signed_root_pos hq0]
    have h := Real.rpow_lt_rpow hq0.le hq1 (by norm_num : (0:ℝ) < 1/3)
    simpa using h
  have hcube : r^3 = q := by
    rw [hrdef, signed_root_pos hq0]
    have h := Real.rpow_inv_natCast_pow (x := q) (n := 3) hq0.le (by norm_num)
    simpa [one_div] using h
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hrootq3 : ch03SignedRoot (q^3) = q := by
    rw [signed_root_pos (pow_pos hq0 3)]
    set a : ℝ := (q^3) ^ (1/3:ℝ) with hadef
    have ha0 : 0 ≤ a := by rw [hadef]; exact Real.rpow_nonneg (pow_pos hq0 3).le _
    have h1 : a^3 = q^3 := by
      rw [hadef]
      have h := Real.rpow_inv_natCast_pow (x := q^3) (n := 3) (pow_pos hq0 3).le (by norm_num)
      simpa [one_div] using h
    have hpos : 0 < a^2 + a*q + q^2 := by nlinarith [sq_nonneg a, sq_nonneg q, hq0]
    have hfac : (a - q) * (a^2 + a*q + q^2) = 0 := by nlinarith [h1]
    have : a = q := by
      have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      linarith
    exact this
  have h4 := (theorem_3_3_1_c (r : ℂ) hrnorm).2.2.2
  rw [show ((r : ℂ)^3) = (q : ℂ) by
    rw [← Complex.ofReal_pow]
    exact congrArg (fun x : ℝ => (x : ℂ)) hcube] at h4
  have hu : ch03Cubic (r : ℂ) = (ch03CubicReal q : ℂ) := by
    unfold ch03CubicReal
    rw [hrdef]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact e_ch03Cubic_im_zero hr0 hr1
  have hw : ch03Cubic (q : ℂ) = (ch03CubicReal (q^3) : ℂ) := by
    unfold ch03CubicReal
    rw [hrootq3]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact e_ch03Cubic_im_zero hq0 hq1
  have h4' : (ch03CubicReal q : ℂ)^3 = (ch03CubicReal (q^3) : ℂ) *
      (1 - (ch03CubicReal (q^3) : ℂ) + (ch03CubicReal (q^3) : ℂ)^2) /
      (1 + 2 * (ch03CubicReal (q^3) : ℂ) + 4 * (ch03CubicReal (q^3) : ℂ)^2) := by
    rw [← hu, ← hw]
    exact h4
  have h4'' : Complex.ofReal ((ch03CubicReal q)^3) =
      Complex.ofReal (ch03CubicReal (q^3) * (1 - ch03CubicReal (q^3) + ch03CubicReal (q^3)^2) /
        (1 + 2 * ch03CubicReal (q^3) + 4 * ch03CubicReal (q^3)^2)) := by
    rw [Complex.ofReal_pow]
    push_cast
    exact h4'
  exact Complex.ofReal_inj.mp h4''

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 1000000
theorem solution  :
    (ch03CubicConverges ((ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) / 3))) : ℂ)) ∧
    (ch03CubicConverges ((ch03SignedRoot (Real.exp ((-(Real.sqrt 2)) * Real.pi))) : ℂ)) ∧
    (ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi / 3)) ^ 3 = ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) / 2) := by
  -- The two cube roots.
  have hroot1 : ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) / 3)) =
      Real.exp (-Real.sqrt 2 * Real.pi / 9) := by
    have hc : 0 < Real.sqrt 2 * Real.pi / 3 := by positivity
    have h := (signed_root_exp (c := Real.sqrt 2 * Real.pi / 3) hc).1
    have harg : ((-(Real.sqrt 2)) * Real.pi) / 3 = -(Real.sqrt 2 * Real.pi / 3) := by ring
    have hval : -(Real.sqrt 2 * Real.pi / 3) / 3 = -Real.sqrt 2 * Real.pi / 9 := by ring
    rw [harg, h, hval]
  have hroot2 : ch03SignedRoot (Real.exp ((-(Real.sqrt 2)) * Real.pi)) =
      Real.exp (-Real.sqrt 2 * Real.pi / 3) := by
    have hc : 0 < Real.sqrt 2 * Real.pi := by positivity
    have h := (signed_root_exp (c := Real.sqrt 2 * Real.pi) hc).1
    have harg : (-(Real.sqrt 2)) * Real.pi = -(Real.sqrt 2 * Real.pi) := by ring
    have hval : -(Real.sqrt 2 * Real.pi) / 3 = -Real.sqrt 2 * Real.pi / 3 := by ring
    rw [harg, h, hval]
  -- Convergence of both.
  have hconv1 : ch03CubicConverges ((ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) / 3))) : ℂ) := by
    rw [hroot1]
    have hnorm : ‖(Real.exp (-Real.sqrt 2 * Real.pi / 9) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.sqrt 2 * Real.pi / 9 := by positivity
      linarith
    exact (entry_3_3_1_a _ hnorm).1
  have hconv2 : ch03CubicConverges ((ch03SignedRoot (Real.exp ((-(Real.sqrt 2)) * Real.pi))) : ℂ) := by
    rw [hroot2]
    have hnorm : ‖(Real.exp (-Real.sqrt 2 * Real.pi / 3) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.sqrt 2 * Real.pi / 3 := by positivity
      linarith
    exact (entry_3_3_1_a _ hnorm).1
  refine ⟨hconv1, hconv2, ?_⟩
  -- Main relation.
  set q : ℝ := Real.exp (-Real.sqrt 2 * Real.pi / 3) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    have : 0 < Real.sqrt 2 * Real.pi / 3 := by positivity
    linarith
  have hq3 : q^3 = Real.exp (-Real.sqrt 2 * Real.pi) := by
    rw [hqdef, ← Real.exp_nat_mul]
    congr 1
    ring
  have hmod := cubic_modular_relation q hq0 hq1
  rw [hq3] at hmod
  -- Value of G(e^{-sqrt 2 pi}).
  have hA : ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) = -1 + Real.sqrt (3/2) := by
    have h := cubic_reciprocity_one
    have hpos : 0 < ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) := by
      have hlt : Real.exp (-Real.sqrt 2 * Real.pi) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : 0 < Real.sqrt 2 * Real.pi := by positivity
        linarith
      exact (cubic_product_real_signs (t := Real.exp (-Real.sqrt 2 * Real.pi)) (by positivity) hlt).1
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2), Real.sqrt_nonneg (3/2)]
  -- The fraction simplifies to 1/2.
  have hfrac : (1 - ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) +
        ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi))^2) /
        (1 + 2 * ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) +
          4 * ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi))^2) = 1/2 := by
    rw [hA]
    have hs : (Real.sqrt (3/2))^2 = 3/2 := Real.sq_sqrt (by norm_num)
    have hs_nonneg : 0 ≤ Real.sqrt (3/2) := Real.sqrt_nonneg _
    have hnum : 1 - (-1 + Real.sqrt (3/2)) + (-1 + Real.sqrt (3/2))^2 =
        9/2 - 3*Real.sqrt (3/2) := by
      rw [show (-1 + Real.sqrt (3/2))^2 = 1 - 2*Real.sqrt (3/2) + (Real.sqrt (3/2))^2 by ring]
      rw [hs]
      ring
    have hden : 1 + 2 * (-1 + Real.sqrt (3/2)) + 4 * (-1 + Real.sqrt (3/2))^2 =
        9 - 6*Real.sqrt (3/2) := by
      rw [show (-1 + Real.sqrt (3/2))^2 = 1 - 2*Real.sqrt (3/2) + (Real.sqrt (3/2))^2 by ring]
      rw [hs]
      ring
    rw [hnum, hden]
    have hden_ne : 9 - 6*Real.sqrt (3/2) ≠ 0 := by
      nlinarith [hs, hs_nonneg]
    rw [div_eq_iff hden_ne]
    ring
  calc
    ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi / 3)) ^ 3
        = ch03CubicReal q ^ 3 := by rw [hqdef]
    _ = ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) *
          (1 - ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) +
            ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi))^2) /
          (1 + 2 * ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) +
            4 * ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi))^2) := hmod
    _ = ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) * (1/2) := by
      rw [mul_div_assoc, hfrac]
    _ = ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi)) / 2 := by ring
