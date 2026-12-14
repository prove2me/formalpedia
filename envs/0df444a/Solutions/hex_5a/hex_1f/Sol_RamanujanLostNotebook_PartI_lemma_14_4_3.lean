-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_14_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:40.681724+00:00
-- url     : https://prove2.me/submissions/dd8b4dc0-b7b0-4638-a8aa-7ed979ab5fc7

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_15.hex_f1.Def_RNotes_P2M_PartI_lemma_14_4_2_aux
import Theorems.hex_7f.hex_92.Thm_RamanujanLostNotebook_PartI_entry_14_4_1
import Definitions.hex_85.hex_b1.Def_RNotes_PartI_Chapter14_Entry_14_4_1
import Definitions.hex_f8.hex_d0.Def_RNotes_PartI_Chapter14_Entry_14_4_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_14_4_3`

Title: Transformation between the two endpoint integrals.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.4.3, p. 324, eq. (14.4.6).
Follows from: `lemma_14_4_2` pointwise transformation plus the change of variables
`t = exp(-2a)` on both integrals and `a = pi^2/b` on the first.
-/
open scoped BigOperators
open MeasureTheory Set
namespace RamanujanLostNotebook.PartI

private noncomputable def e1443E (x : ℝ) : ℝ := (eulerF (x : ℂ)).re

private noncomputable def e1443h (a : ℝ) : ℝ :=
  e1443E (Real.exp (-2*a))^5 / e1443E (Real.exp (-2*a/5)) * Real.exp (-2*a/5)

private lemma e1443_eulerF_eq (q : ℂ) : eulerF q = RNotes.eulerFunction q := by
  rfl

private lemma e1443_E_eq (x : ℝ) (hx : |x| < 1) :
    e1443E x = RNotes.PartI.Chapter02.qPochR x x := by
  simp [e1443E, e1442_eulerF_real x hx]

private lemma e1443_E_pos (x : ℝ) (hx : |x| < 1) : 0 < e1443E x := by
  rw [e1443_E_eq x hx]
  exact RNotes.PartI.Chapter02.qPochR_pos _ _ hx hx

private lemma e1443_re_quot_expr (b c : ℝ) :
    (((b : ℂ)^5 / (c : ℂ))).re = b^5 / c := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma e1443_re_quot (x z : ℝ) (hx : |x| < 1) (hz : |z| < 1) :
    (eulerF (x : ℂ)^5 / eulerF (z : ℂ)).re = e1443E x^5 / e1443E z := by
  rw [e1442_eulerF_real x hx, e1442_eulerF_real z hz, e1443_E_eq x hx, e1443_E_eq z hz]
  exact e1443_re_quot_expr (RNotes.PartI.Chapter02.qPochR x x) (RNotes.PartI.Chapter02.qPochR z z)

private lemma e1443_re_ratio_mul_log (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (eulerF (x : ℂ)^5 / eulerF ((x : ℂ)^5) * (Real.log x : ℂ)).re =
      e1443E x^5 / e1443E (x^5) * Real.log x := by
  rw [Complex.mul_re]
  have hx : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have hx50 : 0 < x^5 := pow_pos hx0 5
  have hx51 : x^5 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have hx5 : |x^5| < 1 := by rw [abs_of_pos hx50]; exact hx51
  have hz : (eulerF (x : ℂ)^5 / eulerF ((x : ℂ)^5)).im = 0 := by
    rw [← Complex.ofReal_pow, e1442_eulerF_real x hx, e1442_eulerF_real (x^5) hx5,
      ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_im]
  rw [hz]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Complex.ofReal_pow, e1443_re_quot x (x^5) hx hx5]

private lemma e1443_re_rhs_expr (a b c d e : ℝ) :
    ((a : ℂ) * (b : ℂ)^5 / (c : ℂ) * (d : ℂ) * (e : ℂ)).re = a * b^5 / c * d * e := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma e1443_re_rhs (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    ((Real.sqrt 5 : ℂ) * eulerF (y : ℂ)^5 / eulerF (Real.rpow y (1/5:ℝ) : ℂ) *
      (Real.rpow y (1/5:ℝ) : ℂ) * (Real.log y : ℂ)).re =
      Real.sqrt 5 * (e1443E y^5 / e1443E (Real.rpow y (1/5:ℝ))) *
        Real.rpow y (1/5:ℝ) * Real.log y := by
  have hy : |y| < 1 := by rw [abs_of_pos hy0]; exact hy1
  have hyr : |Real.rpow y (1/5:ℝ)| < 1 := by
    have hpos : 0 < Real.rpow y (1/5:ℝ) := Real.rpow_pos_of_pos hy0 _
    rw [abs_of_pos hpos]
    exact Real.rpow_lt_one hy0.le hy1 (by norm_num)
  rw [e1442_eulerF_real y hy, e1442_eulerF_real (Real.rpow y (1/5:ℝ)) hyr,
      e1443_E_eq y hy, e1443_E_eq (Real.rpow y (1/5:ℝ)) hyr]
  rw [e1443_re_rhs_expr (Real.sqrt 5) (RNotes.PartI.Chapter02.qPochR y y)
      (RNotes.PartI.Chapter02.qPochR (Real.rpow y (1/5:ℝ)) (Real.rpow y (1/5:ℝ)))
      (Real.rpow y (1/5:ℝ)) (Real.log y)]
  ring

private lemma e1443_point (b : ℝ) (hb : 0 < b) :
    e1443E (Real.exp (-2*b))^5 / e1443E (Real.exp (-10*b)) =
      Real.sqrt 5 * e1443h (Real.pi^2/b) * (Real.pi^2/b^2) := by
  have hb' : 0 < Real.pi^2 / b := div_pos (pow_pos Real.pi_pos 2) hb
  have hprod' : (Real.pi^2 / b) * b = Real.pi^2 := by field_simp [hb.ne']
  have hmain := e1442_main (Real.pi^2/b) b hb' hb hprod'
  have hx0 : 0 < Real.exp (-2*b) := Real.exp_pos _
  have hx1 : Real.exp (-2*b) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hy0 : 0 < Real.exp (-2*(Real.pi^2/b)) := Real.exp_pos _
  have hy1 : Real.exp (-2*(Real.pi^2/b)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h2 : 0 < 2*(Real.pi^2/b) := by positivity
    linarith
  have hre := congrArg Complex.re hmain
  rw [e1443_re_ratio_mul_log (Real.exp (-2*b)) hx0 hx1,
      e1443_re_rhs (Real.exp (-2*(Real.pi^2/b))) hy0 hy1] at hre
  have hxpow : (Real.exp (-2*b))^5 = Real.exp (-10*b) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hyrpow : Real.rpow (Real.exp (-2*(Real.pi^2/b))) (1/5:ℝ) =
      Real.exp (-2*(Real.pi^2/b)/5) := by
    calc Real.rpow (Real.exp (-2*(Real.pi^2/b))) (1/5:ℝ)
        = Real.exp (Real.log (Real.exp (-2*(Real.pi^2/b))) * (1/5:ℝ)) :=
          Real.rpow_def_of_pos hy0 (1/5:ℝ)
      _ = Real.exp (-2*(Real.pi^2/b)/5) := by rw [Real.log_exp]; congr 1; ring
  rw [Real.log_exp, Real.log_exp, hxpow, hyrpow] at hre
  have hBne : e1443E (Real.exp (-2*(Real.pi^2/b)/5)) ≠ 0 := by
    have hpos : 0 < e1443E (Real.exp (-2*(Real.pi^2/b)/5)) := e1443_E_pos _ (by
      have harg : -2*(Real.pi^2/b)/5 = -2*(Real.pi^2/b/5) := by ring
      rw [harg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith [hb'])
    exact hpos.ne'
  have hkey : e1443E (Real.exp (-2*b))^5 / e1443E (Real.exp (-10*b)) * (-2*b) =
      (Real.sqrt 5 * e1443h (Real.pi^2/b) * (Real.pi^2/b^2)) * (-2*b) := by
    rw [hre]
    simp only [e1443h]
    field_simp [hb.ne', hBne] <;> ring
  have hneg : (-2*b) ≠ 0 := mul_ne_zero (by norm_num) hb.ne'
  exact mul_right_cancel₀ hneg hkey

-- Pointwise identities for the substitution `t = exp(-2a)`.

private lemma e1443_point_L (a : ℝ) (ha : 0 < a) :
    |(-2 * Real.exp (-2*a))| •
      ((eulerF ((Real.exp (-2*a) : ℂ))).re^5 /
        ((eulerF (((Real.exp (-2*a) : ℂ))^5)).re * Real.exp (-2*a))) =
    2 * (e1443E (Real.exp (-2*a))^5 / e1443E (Real.exp (-10*a))) := by
  have hexp : ((Real.exp (-2*a) : ℂ))^5 = ((Real.exp (-10*a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 1
    ring
  have hE : (eulerF (Real.exp (-10*a) : ℂ)).re ≠ 0 := by
    have hpos : 0 < e1443E (Real.exp (-10*a)) := e1443_E_pos _ (by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith)
    exact hpos.ne'
  have he : Real.exp (-2*a) ≠ 0 := Real.exp_ne_zero _
  have habs : |(-2 * Real.exp (-2*a))| = 2 * Real.exp (-2*a) := by
    rw [abs_of_neg]
    · ring
    · linarith [Real.exp_pos (-2*a)]
  rw [smul_eq_mul, hexp, habs]
  dsimp only [e1443E]
  field_simp [he, hE] <;> ring_nf

private lemma e1443_point_R (a : ℝ) (ha : 0 < a) :
    |(-2 * Real.exp (-2*a))| •
      ((eulerF ((Real.exp (-2*a) : ℂ))).re^5 /
        ((eulerF (Real.rpow (Real.exp (-2*a)) (1/5:ℝ) : ℂ)).re *
          Real.rpow (Real.exp (-2*a)) (4/5:ℝ))) =
    2 * e1443h a := by
  have hx0 : 0 < Real.exp (-2*a) := Real.exp_pos _
  have hr1 : Real.rpow (Real.exp (-2*a)) (1/5:ℝ) = Real.exp (-2*a/5) := by
    calc Real.rpow (Real.exp (-2*a)) (1/5:ℝ)
        = Real.exp (Real.log (Real.exp (-2*a)) * (1/5:ℝ)) :=
          Real.rpow_def_of_pos hx0 (1/5:ℝ)
      _ = Real.exp (-2*a/5) := by rw [Real.log_exp]; congr 1; ring
  have hr4 : Real.rpow (Real.exp (-2*a)) (4/5:ℝ) = Real.exp (-8*a/5) := by
    calc Real.rpow (Real.exp (-2*a)) (4/5:ℝ)
        = Real.exp (Real.log (Real.exp (-2*a)) * (4/5:ℝ)) :=
          Real.rpow_def_of_pos hx0 (4/5:ℝ)
      _ = Real.exp (-8*a/5) := by rw [Real.log_exp]; congr 1; ring
  have hE : (eulerF (Real.exp (-2*a/5) : ℂ)).re ≠ 0 := by
    have hpos : 0 < e1443E (Real.exp (-2*a/5)) := e1443_E_pos _ (by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith)
    exact hpos.ne'
  have he1 : Real.exp (-2*a) ≠ 0 := Real.exp_ne_zero _
  have he3 : Real.exp (-8*a/5) ≠ 0 := Real.exp_ne_zero _
  have habs : |(-2 * Real.exp (-2*a))| = 2 * Real.exp (-2*a) := by
    rw [abs_of_neg]
    · ring
    · linarith [Real.exp_pos (-2*a)]
  have heq : Real.exp (-2*a) = Real.exp (-2*a/5) * Real.exp (-8*a/5) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [smul_eq_mul, hr1, hr4, habs]
  dsimp only [e1443h, e1443E]
  set E1 : ℝ := (eulerF (Real.exp (-2*a) : ℂ)).re with hE1def
  set E2 : ℝ := (eulerF (Real.exp (-2*a/5) : ℂ)).re with hE2def
  have hE2ne : E2 ≠ 0 := by rw [hE2def]; exact hE
  rw [heq]
  field_simp [he1, he3, hE2ne] <;> ring

private lemma e1443_point_inv (b : ℝ) (hb : 0 < b) :
    |(-(Real.pi^2 / b^2))| •
      (e1443h (Real.pi^2 / (Real.pi^2/b)) * (Real.pi^2 / (Real.pi^2/b)^2)) =
    e1443h b := by
  have hb2 : b^2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hpi : Real.pi^2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hb' : Real.pi^2 / (Real.pi^2/b) = b := by field_simp [hb.ne', hpi]
  have habs : |-(Real.pi^2 / b^2)| = Real.pi^2 / b^2 := by
    rw [abs_of_neg]
    · ring
    · have hpos : 0 < Real.pi^2 / b^2 := div_pos (pow_pos Real.pi_pos 2) (pow_pos hb 2)
      linarith
  rw [smul_eq_mul, hb', habs]
  field_simp [hb2, hpi] <;> ring

-- Images and derivatives for the substitutions.

private lemma e1443_exp_image_Ioi (α : ℝ) :
    (fun a : ℝ => Real.exp (-2*a)) '' Set.Ioi α =
      Set.Ioo 0 (Real.exp (-2*α)) := by
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : α < a := ha
    exact ⟨Real.exp_pos _, by rw [Real.exp_lt_exp]; linarith⟩
  · intro ht
    refine ⟨-Real.log t / 2, ?_, ?_⟩
    · change α < -Real.log t / 2
      have h1 : Real.log t < Real.log (Real.exp (-2*α)) := Real.log_lt_log ht.1 ht.2
      rw [Real.log_exp] at h1
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith [h1]
    · change Real.exp (-2 * (-Real.log t / 2)) = t
      rw [show -2 * (-Real.log t / 2) = Real.log t by ring, Real.exp_log ht.1]

private lemma e1443_exp_image_Ioo (β : ℝ) :
    (fun a : ℝ => Real.exp (-2*a)) '' Set.Ioo 0 β =
      Set.Ioo (Real.exp (-2*β)) 1 := by
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha1 : 0 < a := ha.1
    have ha2 : a < β := ha.2
    constructor
    · rw [Real.exp_lt_exp]
      linarith
    · rw [Real.exp_lt_one_iff]
      linarith
  · intro ht
    refine ⟨-Real.log t / 2, ?_, ?_⟩
    · constructor
      · have h1 : Real.log t < Real.log 1 :=
          Real.log_lt_log (lt_trans (Real.exp_pos _) ht.1) ht.2
        rw [Real.log_one] at h1
        rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        linarith [h1]
      · have h1 : Real.log (Real.exp (-2*β)) < Real.log t :=
          Real.log_lt_log (Real.exp_pos _) ht.1
        rw [Real.log_exp] at h1
        rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
        linarith [h1]
    · change Real.exp (-2 * (-Real.log t / 2)) = t
      rw [show -2 * (-Real.log t / 2) = Real.log t by ring,
          Real.exp_log (lt_trans (Real.exp_pos _) ht.1)]

private lemma e1443_inv_image (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hprod : α * β = Real.pi^2) :
    (fun a : ℝ => Real.pi^2 / a) '' Set.Ioo 0 β = Set.Ioi α := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hb : α = Real.pi^2 / β := by
      rw [eq_div_iff hβ.ne']
      exact hprod
    rw [hb]
    change Real.pi^2 / β < Real.pi^2 / a
    exact div_lt_div_of_pos_left (pow_pos Real.pi_pos 2) ha.1 ha.2
  · intro hb
    have hb0 : 0 < b := lt_trans hα hb
    refine ⟨Real.pi^2 / b, ?_, ?_⟩
    · constructor
      · exact div_pos (pow_pos Real.pi_pos 2) hb0
      · rw [div_lt_iff₀ hb0]
        calc Real.pi^2 = α * β := hprod.symm
          _ < b * β := mul_lt_mul_of_pos_right hb hβ
          _ = β * b := by ring
    · field_simp [hb0.ne', Real.pi_ne_zero]

private lemma e1443_hasDeriv_exp (a : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun a : ℝ => Real.exp (-2*a)) (-2 * Real.exp (-2*a)) s a := by
  have h1 : HasDerivAt (fun a : ℝ => -2*a) (-2) a := by
    simpa using (hasDerivAt_id a).const_mul (-2 : ℝ)
  have h : HasDerivAt (fun a : ℝ => Real.exp (-2*a)) (Real.exp (-2*a) * -2) a :=
    (Real.hasDerivAt_exp (-2*a)).comp a h1
  rw [show Real.exp (-2 * a) * -2 = -2 * Real.exp (-2 * a) by ring] at h
  exact h.hasDerivWithinAt

private lemma e1443_hasDeriv_inv (a : ℝ) (ha : a ≠ 0) (s : Set ℝ) :
    HasDerivWithinAt (fun a : ℝ => Real.pi^2 / a) (-(Real.pi^2 / a^2)) s a := by
  have h0 : HasDerivAt (fun a : ℝ => Real.pi^2) 0 a := hasDerivAt_const a _
  have h : HasDerivAt (fun a : ℝ => Real.pi^2 / a)
      ((0 * a - Real.pi^2 * 1) / a^2) a := h0.div (hasDerivAt_id a) ha
  have hval : (0 * a - Real.pi^2 * 1) / a^2 = -(Real.pi^2 / a^2) := by
    rw [zero_mul, mul_one, zero_sub, neg_div]
  rw [hval] at h
  exact h.hasDerivWithinAt

private lemma e1443_inj_exp (s : Set ℝ) :
    Set.InjOn (fun a : ℝ => Real.exp (-2*a)) s := by
  intro a _ b _ h
  have h' : -2*a = -2*b := Real.exp_injective h
  linarith

private lemma e1443_inj_inv (s : Set ℝ) (hs : 0 ∉ s) :
    Set.InjOn (fun a : ℝ => Real.pi^2 / a) s := by
  intro a ha b hb h
  have ha0 : a ≠ 0 := fun h' => hs (h' ▸ ha)
  have hb0 : b ≠ 0 := fun h' => hs (h' ▸ hb)
  have hpi : Real.pi^2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have h' : Real.pi^2 * b = Real.pi^2 * a := by
    rw [div_eq_div_iff ha0 hb0] at h
    linarith [h]
  exact (mul_left_cancel₀ hpi h').symm

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hprod : α * β = Real.pi ^ 2) :
    let q := Real.exp (-2 * α)
    let Q := Real.exp (-2 * β)
    (∀ t : ℝ, t ∈ Set.Ioo Q 1 →
      (eulerF ((t : ℂ) ^ 5)).re * t ≠ 0) ∧
    (∀ t : ℝ, t ∈ Set.Ioo 0 q →
      (eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
        Real.rpow t (4 / 5 : ℝ) ≠ 0) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF ((t : ℂ) ^ 5)).re * t))
      (Set.Ioo Q 1) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
            Real.rpow t (4 / 5 : ℝ)))
      (Set.Ioo 0 q) ∧
    (∫ t in Set.Ioo Q 1,
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF ((t : ℂ) ^ 5)).re * t)) =
      Real.sqrt 5 *
        ∫ t in Set.Ioo 0 q,
          (eulerF (t : ℂ)).re ^ 5 /
            ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
              Real.rpow t (4 / 5 : ℝ)) := by
  dsimp only
  set q : ℝ := Real.exp (-2 * α) with hqdef
  set Q : ℝ := Real.exp (-2 * β) with hQdef
  have hq0 : 0 < q := by rw [hqdef]; exact Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    linarith
  have hQ0 : 0 < Q := by rw [hQdef]; exact Real.exp_pos _
  have hQ1 : Q < 1 := by
    rw [hQdef, Real.exp_lt_one_iff]
    linarith
  let F : ℝ → ℝ := fun t => (eulerF (t : ℂ)).re ^ 5 / ((eulerF ((t : ℂ) ^ 5)).re * t)
  let G : ℝ → ℝ := fun t => (eulerF (t : ℂ)).re ^ 5 /
    ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re * Real.rpow t (4 / 5 : ℝ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := (entry_14_4_1 Q hQ0 hQ1).2.2.1 t ht
    exact mul_ne_zero h1 (lt_trans hQ0 ht.1).ne'
  · intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 hq1
    have hr0 : 0 < Real.rpow t (1 / 5 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have hr1 : Real.rpow t (1 / 5 : ℝ) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
    have hrabs : |Real.rpow t (1 / 5 : ℝ)| < 1 := by rw [abs_of_pos hr0]; exact hr1
    have hpos : 0 < RNotes.PartI.Chapter02.qPochR (Real.rpow t (1 / 5 : ℝ))
        (Real.rpow t (1 / 5 : ℝ)) :=
      RNotes.PartI.Chapter02.qPochR_pos _ _ hrabs hrabs
    have hre : (eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re =
        RNotes.PartI.Chapter02.qPochR (Real.rpow t (1 / 5 : ℝ))
          (Real.rpow t (1 / 5 : ℝ)) := by
      rw [e1442_eulerF_real _ hrabs]
      simp
    have hr4 : 0 < Real.rpow t (4 / 5 : ℝ) := Real.rpow_pos_of_pos ht0 _
    rw [hre]
    exact mul_ne_zero hpos.ne' hr4.ne'
  · exact (entry_14_4_1 Q hQ0 hQ1).2.2.2.1
  · have h := (RNotes.PartI.Chapter14.Entry_14_4_2.entry_14_4_2_real_conditions
      q hq0.le hq1).2.1
    simpa only [e1443_eulerF_eq] using h
  · -- the identity
    have hL1 : (∫ t in Set.Ioo Q 1, F t) =
        ∫ a in Set.Ioo 0 β, 2 * (e1443E (Real.exp (-2*a))^5 / e1443E (Real.exp (-10*a))) := by
      have himg : (fun a : ℝ => Real.exp (-2*a)) '' Set.Ioo 0 β = Set.Ioo Q 1 := by
        rw [hQdef]
        exact e1443_exp_image_Ioo β
      have hd : ∀ a ∈ Set.Ioo 0 β,
          HasDerivWithinAt (fun a : ℝ => Real.exp (-2*a)) (-2 * Real.exp (-2*a)) (Set.Ioo 0 β) a :=
        fun a _ => e1443_hasDeriv_exp a _
      have hi : Set.InjOn (fun a : ℝ => Real.exp (-2*a)) (Set.Ioo 0 β) := e1443_inj_exp _
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioo hd hi F
      rw [himg] at h
      rw [h]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact e1443_point_L a ha.1
    have hL2 : (∫ a in Set.Ioo 0 β,
        2 * (e1443E (Real.exp (-2*a))^5 / e1443E (Real.exp (-10*a)))) =
        2 * Real.sqrt 5 * ∫ a in Set.Ioo 0 β,
          e1443h (Real.pi^2/a) * (Real.pi^2/a^2) := by
      rw [MeasureTheory.integral_const_mul]
      have hpt : (∫ a in Set.Ioo 0 β,
          e1443E (Real.exp (-2*a))^5 / e1443E (Real.exp (-10*a))) =
          Real.sqrt 5 * ∫ a in Set.Ioo 0 β,
            e1443h (Real.pi^2/a) * (Real.pi^2/a^2) := by
        rw [← MeasureTheory.integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro a ha
        simpa only [mul_assoc] using e1443_point a ha.1
      rw [hpt]
      ring
    have hL3 : (∫ a in Set.Ioo 0 β,
        e1443h (Real.pi^2/a) * (Real.pi^2/a^2)) =
        ∫ b in Set.Ioi α, e1443h b := by
      have himg : (fun a : ℝ => Real.pi^2 / a) '' Set.Ioo 0 β = Set.Ioi α :=
        e1443_inv_image α β hα hβ hprod
      have hd : ∀ a ∈ Set.Ioo 0 β,
          HasDerivWithinAt (fun a : ℝ => Real.pi^2 / a) (-(Real.pi^2 / a^2)) (Set.Ioo 0 β) a :=
        fun a ha => e1443_hasDeriv_inv a ha.1.ne' _
      have hi : Set.InjOn (fun a : ℝ => Real.pi^2 / a) (Set.Ioo 0 β) :=
        e1443_inj_inv _ (by intro h; exact (lt_irrefl 0) h.1)
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi
        (fun y : ℝ => e1443h y)
      rw [himg] at h
      rw [h]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change e1443h (Real.pi^2/a) * (Real.pi^2/a^2) =
        |-(Real.pi^2/a^2)| • e1443h (Real.pi^2/a)
      have habs : |-(Real.pi^2 / a^2)| = Real.pi^2 / a^2 := by
        rw [abs_of_neg]
        · ring
        · have hpos : 0 < Real.pi^2 / a^2 :=
            div_pos (pow_pos Real.pi_pos 2) (pow_pos ha.1 2)
          linarith
      rw [smul_eq_mul, habs]
      ring
    have hL : (∫ t in Set.Ioo Q 1, F t) =
        2 * Real.sqrt 5 * ∫ a in Set.Ioi α, e1443h a := by
      rw [hL1, hL2, hL3]
    have hR : (∫ t in Set.Ioo 0 q, G t) = 2 * ∫ a in Set.Ioi α, e1443h a := by
      have himg : (fun a : ℝ => Real.exp (-2*a)) '' Set.Ioi α = Set.Ioo 0 q := by
        rw [hqdef]
        exact e1443_exp_image_Ioi α
      have hd : ∀ a ∈ Set.Ioi α,
          HasDerivWithinAt (fun a : ℝ => Real.exp (-2*a)) (-2 * Real.exp (-2*a)) (Set.Ioi α) a :=
        fun a _ => e1443_hasDeriv_exp a _
      have hi : Set.InjOn (fun a : ℝ => Real.exp (-2*a)) (Set.Ioi α) := e1443_inj_exp _
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hd hi G
      rw [himg] at h
      rw [h]
      rw [← MeasureTheory.integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      exact e1443_point_R a (lt_trans hα ha)
    rw [hL, hR]
    ring

