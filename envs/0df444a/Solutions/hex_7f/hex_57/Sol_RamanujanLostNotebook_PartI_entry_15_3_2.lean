-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:54.378092+00:00
-- url     : https://prove2.me/submissions/553c23f5-6b1f-4627-9514-e00466ddf842

import Definitions.hex_eb.hex_22.Def_RamanujanLostNotebook_PartI_ch15_ch15Psi
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_2a.hex_ec.Def_RNotes_PartI_Chapter15_Entry_15_3_2
import Mathlib
import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_3_2`

Title: A logarithmic antiderivative of a theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.3.2, p. 331, eq. (15.3.3).
Follows from: NOT from the rnote theorem. `RNotes.PartI.Chapter15.Entry_15_3_2.entry_15_3_2` proves the statement def `RNotes.PartI.Chapter15.entry_15_3_2`, which only asserts `∃ F, HasDerivAt F c q ∧ F q = v` (with `c` the derivative value and `v` the logarithmic expression), and it is proved by the affine witness `F x = c * (x - q) + v`. That statement is vacuous and says nothing about the explicit function. The node asks for `HasDerivAt` of the explicit
logarithmic expression in `ch15U`, which rnote does not prove; it needs a new proof.
Difference: rnote `psi`/`u` (Chapter 15 statement layer) versus platform `ch15Psi`/`ch15U`: same formulas up to cast placement (rnote casts `q ^ 5`, platform raises `(q : ℂ)` to the power).
Difference: the derivative value is written `(8/5) * psi q ^ 5 / (psi (q ^ 5) * q)` in rnote and `(8 / 5) * ch15Psi q ^ 5 / (q * ch15Psi (q ^ 5))` in the node.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

/-! The real RR derivative transport below is copied from the pinned Chapter 14
proof (with its original product R), to avoid referring to private declarations
across modules. No existing theorem is modified. -/
open RNotes RNotes.PartI.Chapter14
open Filter Set MeasureTheory
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)

noncomputable section

private abbrev ER := RNotes.PartI.Chapter02.T1RRAnalytic.E
private abbrev UR := RNotes.PartI.Chapter02.T1RRAnalytic.unit
private abbrev FC := RNotes.PartI.Chapter03.F
private abbrev CC := RNotes.PartI.Chapter03.C
private abbrev fm := RNotes.PartI.Chapter03.fm

private theorem disk (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1

private theorem pow_disk (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (n : ℕ) (hn : n ≠ 0) : t^n < 1 :=
  pow_lt_one₀ h0.le h1 hn

private theorem ER_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < ER t :=
  RNotes.PartI.Chapter02.T1RRAnalytic.E_pos t h0 h1

private theorem ER_cast (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (ER t : ℂ) = fm (t : ℂ) :=
  RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t
    (by simpa [abs_of_pos h0] using h1)

private theorem ER5_cast (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (ER (t^5) : ℂ) = fm ((t : ℂ)^5) := by
  simpa only [Complex.ofReal_pow] using
    ER_cast (t^5) (pow_pos h0 5) (pow_disk t h0 h1 5 (by decide))

private theorem FC_eq_UR (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    FC (t : ℂ) = (UR t : ℂ) := by
  calc
    FC (t : ℂ) = RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (t : ℂ) :=
      RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC (t : ℂ) (disk t h0 h1)
    _ = (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR t : ℂ) :=
      (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t
        (by simpa [abs_of_pos h0] using h1)).symm
    _ = (UR t : ℂ) := rfl

private theorem R_eq_FC (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    R t = Real.rpow t (1/5) * (FC (t : ℂ)).re := by
  have h := RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC
    (t : ℂ) (disk t h0 h1)
  calc
    R t = Real.rpow t (1/5) *
        (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (t : ℂ)).re := rfl
    _ = _ := congrArg (fun z : ℂ => Real.rpow t (1/5) * z.re) h.symm

private theorem R_eq_old (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    R t = RNotes.PartI.Chapter02.R t := by
  rw [R_eq_FC t h0 h1, FC_eq_UR t h0 h1, Complex.ofReal_re]
  change t^((1:ℝ)/5) * RNotes.PartI.Chapter02.T1RRAnalytic.unit t =
    RNotes.PartI.Chapter02.R t
  exact (RNotes.PartI.Chapter02.T1RRAnalytic.R_product t h0 h1).symm

private theorem R_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < R t := by
  rw [R_eq_old t h0 h1]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos t h0 h1

/-- Real form of the integrand; the coercion to the source complex
integrand is checked separately, including its value at one. -/
private def J (t : ℝ) : ℝ :=
  ER t ^ 5 / (ER (t^5) * t)

private theorem J_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < J t :=
  div_pos (pow_pos (ER_pos t h0 h1) 5)
    (mul_pos (ER_pos (t^5) (pow_pos h0 5)
      (pow_disk t h0 h1 5 (by decide))) h0)

/-! ## Transport the already proved RR differential identity. -/

private theorem FC_hasDerivAt_real (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun x : ℝ => (FC (x : ℂ)).re)
      ((ER t ^ 5 / ER (t^5) - 1) * UR t / (5*t)) t := by
  have ht := disk t h0 h1
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨c', hc, hc'⟩ :=
    RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 (t : ℂ) ht
  have hF0 := RNotes.PartI.Chapter03.RRConvergentBridge.F_ne_zero_disk
    (t : ℂ) ht
  have hC0 : CC (t : ℂ) ≠ 0 := by
    change (1 : ℂ) / FC (t : ℂ) ≠ 0
    exact div_ne_zero one_ne_zero hF0
  have hFC (z : ℂ) : FC z = (CC z)⁻¹ := by
    simp only [RNotes.PartI.Chapter03.C, one_div, inv_inv]
  let f' : ℂ := -c' / CC (t : ℂ)^2
  have hd : HasDerivAt FC f' (t : ℂ) := by
    have hh := hc.inv hC0
    have he : FC = (fun z : ℂ => (CC z)⁻¹) := funext hFC
    rw [he]
    exact hh
  have hlog : 5*(t : ℂ)*f' =
      (fm (t : ℂ)^5/fm ((t : ℂ)^5)-1)*FC (t : ℂ) := by
    calc
      _ = -((5*(t : ℂ)*c')/CC (t : ℂ)^2) := by dsimp [f']; ring
      _ = -(((1-fm (t : ℂ)^5/fm ((t : ℂ)^5))*CC (t : ℂ))/
          CC (t : ℂ)^2) := by rw [hc']
      _ = _ := by
        rw [hFC (t : ℂ)]
        field_simp [hC0] <;> ring
  have hcoef : f' =
      (((ER t ^ 5 / ER (t^5)-1)*UR t/(5*t) : ℝ) : ℂ) := by
    push_cast
    rw [ER_cast t h0 h1, ER5_cast t h0 h1, ← FC_eq_UR t h0 h1]
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) ht0)).2
    linear_combination hlog
  rw [hcoef] at hd
  simpa only [Complex.ofReal_re] using hd.real_of_complex

private theorem R_hasDerivAt (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt R (R t * J t / 5) t := by
  have hu := FC_hasDerivAt_real t h0 h1
  have hr : HasDerivAt (fun x : ℝ => Real.rpow x (1/5))
      (Real.rpow t (1/5)/(5*t)) t := by
    change HasDerivAt (fun x : ℝ => x^((1:ℝ)/5))
      (t^((1:ℝ)/5)/(5*t)) t
    have hh := Real.hasDerivAt_rpow_const (x := t) (p := (1:ℝ)/5)
      (Or.inl h0.ne')
    have he : ((1:ℝ)/5) * t^((1:ℝ)/5-1) =
        t^((1:ℝ)/5)/(5*t) := by
      rw [Real.rpow_sub h0, Real.rpow_one]
      ring
    rw [he] at hh
    exact hh
  have hh := hr.mul hu
  change HasDerivAt
    (fun x : ℝ => Real.rpow x (1/5)*(FC (x : ℂ)).re)
    (Real.rpow t (1/5)/(5*t)*(FC (t : ℂ)).re +
      Real.rpow t (1/5)*((ER t^5/ER (t^5)-1)*UR t/(5*t))) t at hh
  have hcoef :
      Real.rpow t (1/5)/(5*t)*(FC (t : ℂ)).re +
        Real.rpow t (1/5)*((ER t^5/ER (t^5)-1)*UR t/(5*t)) =
        R t * J t / 5 := by
    rw [R_eq_FC t h0 h1, FC_eq_UR t h0 h1, Complex.ofReal_re]
    unfold J
    have he5 := (ER_pos (t^5) (pow_pos h0 5)
      (pow_disk t h0 h1 5 (by decide))).ne'
    field_simp [h0.ne', he5] <;> ring
  rw [hcoef] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
    with x hx
  exact R_eq_FC x hx.1 hx.2

private def etaRatio (t : ℝ) : ℝ :=
  ER t ^ 5 / ER (t ^ 5)

private theorem etaRatio_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < etaRatio t :=
  div_pos (pow_pos (ER_pos t h0 h1) 5)
    (ER_pos (t ^ 5) (pow_pos h0 5) (pow_disk t h0 h1 5 (by decide)))

private theorem R_deriv_eta (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt R (R t * etaRatio t / (5 * t)) t := by
  have hh := R_hasDerivAt t h0 h1
  have he : R t * J t / 5 = R t * etaRatio t / (5 * t) := by
    unfold J etaRatio
    field_simp [h0.ne', (ER_pos (t ^ 5) (pow_pos h0 5)
      (pow_disk t h0 h1 5 (by decide))).ne'] <;> ring
  rw [he] at hh
  exact hh

private theorem U_eq_R : ch15U = R := rfl

private theorem psi_product_real (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ch15Psi t = ER (t ^ 2) ^ 2 / ER t := by
  have hE := ER_cast t h0 h1
  have hE2 : (ER (t ^ 2) : ℂ) = fm ((t : ℂ) ^ 2) := by
    simpa only [Complex.ofReal_pow] using
      ER_cast (t ^ 2) (pow_pos h0 2) (pow_disk t h0 h1 2 (by decide))
  have hmul := RNotes.qPochhammerInfinity_mul_neg (t : ℂ) (t : ℂ) (disk t h0 h1)
  change fm (t : ℂ) * qPochhammerInfinity (-(t : ℂ)) (t : ℂ) =
    fm ((t : ℂ) ^ 2) at hmul
  rw [← hE, ← hE2] at hmul
  have hn : (ER t : ℂ) ≠ 0 := by
    exact_mod_cast (ER_pos t h0 h1).ne'
  have hneg : qPochhammerInfinity (-(t : ℂ)) (t : ℂ) =
      ((ER (t ^ 2) / ER t : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    apply (eq_div_iff hn).2
    simpa only [mul_comm] using hmul
  have hh := RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct
    (t : ℂ) (disk t h0 h1)
  change thetaPsi (t : ℂ) = fm ((t : ℂ) ^ 2) *
    qPochhammerInfinity (-(t : ℂ)) (t : ℂ) at hh
  rw [← hE2, hneg, ← Complex.ofReal_mul] at hh
  unfold ch15Psi
  rw [hh, Complex.ofReal_re]
  ring

/-- Degree-two relation, in the quotient form needed for differentiation. -/
private theorem degree_two_quotient (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    R t ^ 2 / R (t ^ 2) =
      (1 - R t * R (t ^ 2) ^ 2) / (1 + R t * R (t ^ 2) ^ 2) := by
  have ht2 := pow_disk t h0 h1 2 (by decide)
  have hu := R_pos t h0 h1
  have hv := R_pos (t ^ 2) (pow_pos h0 2) ht2
  have hh := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a t h0 h1
  rw [← R_eq_old t h0 h1, ← R_eq_old (t ^ 2) (pow_pos h0 2) ht2] at hh
  let u := R t
  let v := R (t ^ 2)
  let k := u * v ^ 2
  change (v - u ^ 2) / (v + u ^ 2) = k at hh
  have hcross := (div_eq_iff (add_pos hv (pow_pos hu 2)).ne').1 hh
  have hkp : 0 < 1 + k := by dsimp only [k]; positivity
  change u ^ 2 / v = (1 - k) / (1 + k)
  apply (div_eq_div_iff hv.ne' hkp.ne').2
  linear_combination -hcross

private theorem etaRatio_psi (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch15Psi q ^ 5 / ch15Psi (q ^ 5) =
      etaRatio (q ^ 2) ^ 2 / etaRatio q := by
  have h5 := pow_disk q h0 h1 5 (by decide)
  have h2 := pow_disk q h0 h1 2 (by decide)
  have h10 := pow_disk (q ^ 2) (pow_pos h0 2) h2 5 (by decide)
  rw [psi_product_real q h0 h1, psi_product_real (q ^ 5) (pow_pos h0 5) h5]
  unfold etaRatio
  rw [show (q ^ (5 : ℕ)) ^ (2 : ℕ) = (q ^ (2 : ℕ)) ^ (5 : ℕ) by ring]
  field_simp [(ER_pos q h0 h1).ne',
    (ER_pos (q ^ 2) (pow_pos h0 2) h2).ne',
    (ER_pos (q ^ 5) (pow_pos h0 5) h5).ne',
    (ER_pos ((q ^ 2) ^ 5) (pow_pos (pow_pos h0 2) 5) h10).ne'] <;> ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter14
open Filter Set MeasureTheory
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun t : ℝ => Real.log (ch15U t ^ 2 * ch15U (t ^ 2) ^ 3) +
      Real.sqrt 5 * Real.log ((1 + (Real.sqrt 5 - 2) * ch15U t * ch15U (t ^ 2) ^ 2) /
        (1 - (Real.sqrt 5 + 2) * ch15U t * ch15U (t ^ 2) ^ 2)))
      ((8 / 5 : ℝ) * ch15Psi q ^ 5 / (q * ch15Psi (q ^ 5))) q := by
  let U : ℝ → ℝ := R
  let V : ℝ → ℝ := fun t => R (t ^ 2)
  let K : ℝ → ℝ := fun t => U t * V t ^ 2
  let u : ℝ := U q
  let v : ℝ := V q
  let k : ℝ := u * v ^ 2
  let a : ℝ := etaRatio q
  let b : ℝ := etaRatio (q ^ 2)
  let du : ℝ := u * a / (5 * q)
  let dv : ℝ := v * (2 * b) / (5 * q)
  let dk : ℝ := k * (a + 4 * b) / (5 * q)
  have hq2 := pow_disk q hq0 hq1 2 (by decide)
  have hu : 0 < u := R_pos q hq0 hq1
  have hv : 0 < v := R_pos (q ^ 2) (pow_pos hq0 2) hq2
  have ha : 0 < a := etaRatio_pos q hq0 hq1
  have hb : 0 < b := etaRatio_pos (q ^ 2) (pow_pos hq0 2) hq2
  have hk : 0 < k := by dsimp only [k]; positivity
  have hk1 : k < 1 := by
    change R q * R (q ^ 2) ^ 2 < 1
    rw [R_eq_old q hq0 hq1, R_eq_old (q ^ 2) (pow_pos hq0 2) hq2]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q hq0 hq1
  have hkp : 0 < 1 + k := by positivity
  have hU : HasDerivAt U du q := R_deriv_eta q hq0 hq1
  have hV : HasDerivAt V dv q := by
    have hd := (R_deriv_eta (q ^ 2) (pow_pos hq0 2) hq2).comp
      (h := fun t : ℝ => t ^ (2 : ℕ)) q
      (hasDerivAt_pow 2 q)
    change HasDerivAt V (v * b / (5 * q ^ 2) * ((2 : ℝ) * q ^ (2 - 1 : ℕ))) q at hd
    have hc : v * b / (5 * q ^ 2) * ((2 : ℝ) * q ^ (2 - 1 : ℕ)) = dv := by
      dsimp only [dv]
      norm_num <;> field_simp [hq0.ne'] <;> ring
    rw [hc] at hd
    exact hd
  have hK : HasDerivAt K dk q := by
    have hd := hU.mul (hV.pow 2)
    change HasDerivAt K (du * v ^ 2 + u * ((2 : ℝ) * v ^ (2 - 1 : ℕ) * dv)) q at hd
    have hc : du * v ^ 2 + u * ((2 : ℝ) * v ^ (2 - 1 : ℕ) * dv) = dk := by
      dsimp only [du, dv, dk, k]
      norm_num <;> ring
    rw [hc] at hd
    exact hd
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 q := hasDerivAt_const q 1
  have hl : HasDerivAt (fun t => U t ^ 2 / V t)
      (2 * (a - b) * (u ^ 2 / v) / (5 * q)) q := by
    have hd := (hU.pow 2).div hV hv.ne'
    change HasDerivAt (fun t => U t ^ 2 / V t)
      ((((2 : ℝ) * u ^ (2 - 1 : ℕ) * du) * v - u ^ 2 * dv) / v ^ 2) q at hd
    have hc : (((2 : ℝ) * u ^ (2 - 1 : ℕ) * du) * v - u ^ 2 * dv) / v ^ 2 =
        2 * (a - b) * (u ^ 2 / v) / (5 * q) := by
      dsimp only [du, dv]
      norm_num <;> field_simp [hq0.ne', hv.ne'] <;> ring
    rw [hc] at hd
    exact hd
  have hr : HasDerivAt (fun t => (1 - K t) / (1 + K t))
      (-2 * dk / (1 + k) ^ 2) q := by
    have hd := (hconst.sub hK).div (hconst.add hK) hkp.ne'
    change HasDerivAt (fun t => (1 - K t) / (1 + K t))
      (((0 - dk) * (1 + k) - (1 - k) * (0 + dk)) / (1 + k) ^ 2) q at hd
    have hc : ((0 - dk) * (1 + k) - (1 - k) * (0 + dk)) / (1 + k) ^ 2 =
        -2 * dk / (1 + k) ^ 2 := by ring
    rw [hc] at hd
    exact hd
  have hr' : HasDerivAt (fun t => U t ^ 2 / V t)
      (-2 * dk / (1 + k) ^ 2) q := by
    apply hr.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show q ∈ Ioo (0 : ℝ) 1 from ⟨hq0, hq1⟩)] with t ht
    exact degree_two_quotient t ht.1 ht.2
  have he := hl.unique hr'
  have hratio : u ^ 2 / v = (1 - k) / (1 + k) :=
    degree_two_quotient q hq0 hq1
  rw [hratio] at he
  have heL : 2 * (a - b) * ((1 - k) / (1 + k)) / (5 * q) =
      (2 * (a - b) * (1 - k) * (1 + k)) / (5 * q * (1 + k) ^ 2) := by
    field_simp [hq0.ne', hkp.ne'] <;> ring
  have heR : -2 * dk / (1 + k) ^ 2 =
      (-2 * k * (a + 4 * b)) / (5 * q * (1 + k) ^ 2) := by
    dsimp only [dk]
    field_simp [hq0.ne', hkp.ne'] <;> ring
  rw [heL, heR] at he
  have heN : 2 * (a - b) * (1 - k) * (1 + k) = -2 * k * (a + 4 * b) := by
    have hh := congrArg (fun x : ℝ => x * (5 * q * (1 + k) ^ 2)) he
    have hn : 5 * q * (1 + k) ^ 2 ≠ 0 := by positivity
    simpa only [div_mul_cancel₀ _ hn] using hh
  let D : ℝ := 1 - 4 * k - k ^ 2
  let H : ℝ := 1 + k - k ^ 2
  have hrel : a * H = b * D := by
    dsimp only [H, D]
    linear_combination heN / 2
  have hH : 0 < H := by
    dsimp only [H]
    nlinarith only [mul_pos hk (sub_pos.mpr hk1)]
  have hD : 0 < D := by
    by_contra! hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hb.le hn
    linarith only [hrel, hbad, mul_pos ha hH]
  let s : ℝ := Real.sqrt 5
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let p : ℝ := 1 + (s - 2) * k
  let m : ℝ := 1 - (s + 2) * k
  have hfactor : p * m = D := by
    dsimp only [p, m, D]
    linear_combination -(k ^ 2) * hs
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hfactor
    exact hD.ne' hfactor.symm
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfactor
    exact hD.ne' hfactor.symm
  have hfirst : HasDerivAt (fun t => Real.log (U t ^ 2 * V t ^ 3))
      ((2 * a + 6 * b) / (5 * q)) q := by
    have hd := ((hU.pow 2).mul (hV.pow 3)).log
      (mul_ne_zero (pow_ne_zero 2 hu.ne') (pow_ne_zero 3 hv.ne'))
    change HasDerivAt (fun t => Real.log (U t ^ 2 * V t ^ 3))
      (((2 : ℝ) * u ^ (2 - 1 : ℕ) * du * v ^ 3 +
        u ^ 2 * ((3 : ℝ) * v ^ (3 - 1 : ℕ) * dv)) / (u ^ 2 * v ^ 3)) q at hd
    have hc : ((2 : ℝ) * u ^ (2 - 1 : ℕ) * du * v ^ 3 +
        u ^ 2 * ((3 : ℝ) * v ^ (3 - 1 : ℕ) * dv)) / (u ^ 2 * v ^ 3) =
        (2 * a + 6 * b) / (5 * q) := by
      dsimp only [du, dv]
      norm_num <;> field_simp [hq0.ne', hu.ne', hv.ne'] <;> ring
    rw [hc] at hd
    exact hd
  have hp : HasDerivAt (fun t => 1 + (s - 2) * K t) ((s - 2) * dk) q := by
    exact (hK.const_mul (s - 2)).const_add 1
  have hm : HasDerivAt (fun t => 1 - (s + 2) * K t) (0 - (s + 2) * dk) q :=
    hconst.sub (hK.const_mul (s + 2))
  have hsecond : HasDerivAt (fun t =>
      Real.log ((1 + (s - 2) * K t) / (1 - (s + 2) * K t)))
      (2 * s * dk / D) q := by
    have hd := (hp.div hm hm0).log (div_ne_zero hp0 hm0)
    change HasDerivAt (fun t =>
      Real.log ((1 + (s - 2) * K t) / (1 - (s + 2) * K t)))
      ((((s - 2) * dk * m - p * (0 - (s + 2) * dk)) / m ^ 2) / (p / m)) q at hd
    have hc : (((s - 2) * dk * m - p * (0 - (s + 2) * dk)) / m ^ 2) / (p / m) =
        2 * s * dk / D := by
      rw [← hfactor]
      field_simp [hp0, hm0]
      dsimp only [p, m]
      ring
    rw [hc] at hd
    exact hd
  have hd := hfirst.add (hsecond.const_mul s)
  have hcoef : (2 * a + 6 * b) / (5 * q) + s * (2 * s * dk / D) =
      (8 / 5 : ℝ) * ch15Psi q ^ 5 / (q * ch15Psi (q ^ 5)) := by
    have hsimp : s * (2 * s * dk / D) = 10 * dk / D := by
      calc
        _ = s ^ 2 * (2 * dk / D) := by ring
        _ = _ := by rw [hs]; ring
    have halg : (2 * a + 6 * b) * D * a + 10 * k * (a + 4 * b) * a =
        8 * b ^ 2 * D := by
      dsimp only [D, H] at hrel ⊢
      linear_combination (2 * a + 8 * b) * hrel
    have hpsi : ch15Psi q ^ 5 / ch15Psi (q ^ 5) = b ^ 2 / a :=
      etaRatio_psi q hq0 hq1
    calc
      _ = ((2 * a + 6 * b) * D * a + 10 * k * (a + 4 * b) * a) /
          (5 * q * D * a) := by
        rw [hsimp]
        dsimp only [dk]
        field_simp [hq0.ne', ha.ne', hD.ne'] <;> ring
      _ = (8 / 5 : ℝ) * (b ^ 2 / a) / q := by
        rw [halg]
        field_simp [hq0.ne', ha.ne', hD.ne'] <;> ring
      _ = _ := by rw [← hpsi]; ring
  rw [hcoef] at hd
  change HasDerivAt
    (fun t : ℝ => Real.log (U t ^ 2 * V t ^ 3) +
      s * Real.log ((1 + (s - 2) * K t) / (1 - (s + 2) * K t)))
    ((8 / 5 : ℝ) * ch15Psi q ^ 5 / (q * ch15Psi (q ^ 5))) q at hd
  rw [U_eq_R]
  simp only [U, V, K, s, mul_assoc] at hd ⊢
  exact hd
