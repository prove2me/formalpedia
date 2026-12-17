-- Prove2me | solution 1 for TeleDriving.AsymRich.appD_case_iii_unique_root
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:50:55.850109+00:00
-- url     : https://prove2.me/submissions/45cf8905-ac90-4fd2-ad44-a045548ba5e5

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymRich

noncomputable def Gf (c a : ℝ) (w : ℝ) : ℝ := c - a - w ^ 2 - a / w

lemma Gf_sc (c a : ℝ) (ha : 0 ≤ a) : StrictConcaveOn ℝ (Set.Ioi 0) (Gf c a) := by
  have h1 : StrictConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => w ^ (2:ℤ)) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => a • w ^ (-1:ℤ)) :=
    (convexOn_zpow (-1)).smul ha
  have h3 := (h1.add_convexOn h2).neg
  have h4 := h3.add_const (c - a)
  have e : Gf c a = (-((fun w : ℝ => w ^ (2:ℤ)) + fun w : ℝ => a • w ^ (-1:ℤ)) + fun _ => c - a) := by
    funext w
    simp only [Gf, Pi.add_apply, Pi.neg_apply, smul_eq_mul, zpow_neg, zpow_one]
    rw [div_eq_mul_inv]; norm_num; ring
  rw [e]; exact h4


lemma rho_cmp (s lam : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (q : ℝ) (hq : 0 < q) (w : ℝ) (hw : 0 < w)
    (hw2 : w ^ 2 = (m : ℝ) + 1 - q) :
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔
        0 < Gf ((m : ℝ) + 1) (lam * s) w) ∧
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q = 1 ↔
        Gf ((m : ℝ) + 1) (lam * s) w = 0) := by
  have hsq : Real.sqrt ((m : ℝ) - q + 1) = w := by
    rw [show (m : ℝ) - q + 1 = w ^ 2 by linarith]
    exact Real.sqrt_sq hw.le
  have hr : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = (lam * s + lam * s / w) / q := by
    unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
    rw [hsq]
    have : s / w + s ≠ 0 := by positivity
    field_simp
    ring
  have hG : Gf ((m : ℝ) + 1) (lam * s) w = q - (lam * s + lam * s / w) := by
    unfold Gf; linarith
  rw [hr, hG]
  constructor
  · rw [div_lt_one hq]; constructor <;> intro h <;> linarith
  · rw [div_eq_one_iff_eq hq.ne']; constructor <;> intro h <;> linarith


lemma conc3 {D : Set ℝ} {G : ℝ → ℝ} (hG : StrictConcaveOn ℝ D G) {x y z : ℝ}
    (hx : x ∈ D) (hz : z ∈ D) (hxy : x < y) (hyz : y < z) :
    ((z-y)/(z-x)) * G x + ((y-x)/(z-x)) * G z < G y := by
  have key := hG.2
  have n1 : z - x ≠ 0 := by intro h'; linarith
  have := key hx hz (ne_of_lt (hxy.trans hyz)) (a := (z-y)/(z-x)) (b := (y-x)/(z-x))
    (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
  have e : ((z-y)/(z-x)) • x + ((y-x)/(z-x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at this
  simpa [smul_eq_mul] using this

theorem main (s lam : ℝ) (hs : 0 < s) (hlam : 0 < lam) (m : ℕ)
    (hm : 2 * lam * s < m) :
    ∃ q3 : ℝ, lam * s ≤ q3 ∧ q3 ≤ m ∧ TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q3 = 1 ∧
      (∀ q : ℝ, lam * s ≤ q → q ≤ m → TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q = 1 → q = q3) ∧
      ∀ q ∈ Set.Ioc (0 : ℝ) m, (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔ q3 < q) := by
  set a := lam * s with ha
  have hapos : 0 < a := mul_pos hlam hs
  have hm' : 2 * a < (m : ℝ) := by rw [ha]; linarith
  have hpos : 0 < (m : ℝ) + 1 - a := by linarith
  set W : ℝ := Real.sqrt ((m : ℝ) + 1 - a) with hW
  have hWpos : 0 < W := Real.sqrt_pos.2 hpos
  have hW2 : W ^ 2 = (m : ℝ) + 1 - a := Real.sq_sqrt hpos.le
  have hG1 : 0 < Gf ((m : ℝ) + 1) a 1 := by unfold Gf; norm_num; linarith
  have hGW : Gf ((m : ℝ) + 1) a W < 0 := by
    unfold Gf; rw [hW2]; have : 0 < a / W := by positivity
    linarith
  have h1W : 1 ≤ W := by
    rw [hW]; apply Real.le_sqrt_of_sq_le; linarith
  have hcont : ContinuousOn (Gf ((m : ℝ) + 1) a) (Set.Ioi 0) := by
    unfold Gf
    apply ContinuousOn.sub
    · fun_prop
    · exact ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => ne_of_gt hx)
  obtain ⟨w3, hw3, hw3z⟩ := intermediate_value_Icc' h1W
    (hcont.mono (fun x hx => lt_of_lt_of_le one_pos hx.1)) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hGW.le, hG1.le⟩)
  have hw3p : 0 < w3 := by linarith [hw3.1]
  have hw31 : 1 < w3 := lt_of_le_of_ne hw3.1 (by rintro rfl; linarith)
  have hsc := Gf_sc ((m : ℝ) + 1) a hapos.le
  have hup : ∀ w : ℝ, w3 < w → Gf ((m : ℝ) + 1) a w < 0 := by
    intro w hw
    by_contra hc
    push_neg at hc
    have := conc3 hsc (x := 1) (y := w3) (z := w) (by norm_num) (by simpa using (hw3p.trans hw)) hw31 hw
    have h1 : 0 < ((w - w3) / (w - 1)) * Gf ((m : ℝ) + 1) a 1 := by
      apply mul_pos (div_pos (by linarith) (by linarith)) hG1
    have h2 : 0 ≤ ((w3 - 1) / (w - 1)) * Gf ((m : ℝ) + 1) a w :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hc
    rw [hw3z] at this
    linarith
  have hlow : ∀ w : ℝ, 1 ≤ w → w < w3 → 0 < Gf ((m : ℝ) + 1) a w := by
    intro w hw1 hw
    rcases eq_or_lt_of_le hw1 with h | h
    · rw [← h]; exact hG1
    · have := conc3 hsc (x := 1) (y := w) (z := w3) (by norm_num) (by simpa using hw3p) h hw
      have h1 : 0 < ((w3 - w) / (w3 - 1)) * Gf ((m : ℝ) + 1) a 1 := by
        apply mul_pos (div_pos (by linarith) (by linarith)) hG1
      rw [hw3z] at this
      linarith
  have hq3 : a ≤ (m : ℝ) + 1 - w3 ^ 2 := by
    have : w3 ^ 2 ≤ W ^ 2 := by nlinarith [hw3.2]
    rw [hW2] at this; linarith
  refine ⟨(m : ℝ) + 1 - w3 ^ 2, hq3, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · exact ((rho_cmp s lam m hs hlam _ (by linarith) w3 hw3p (by ring)).2).2 hw3z
  · intro q hq1 hqm hr
    have hq0 : 0 < q := lt_of_lt_of_le (mul_pos hlam hs) hq1
    have hwp : 0 < Real.sqrt ((m : ℝ) + 1 - q) := Real.sqrt_pos.2 (by linarith)
    have hw2' : Real.sqrt ((m : ℝ) + 1 - q) ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith)
    have hz := ((rho_cmp s lam m hs hlam q hq0 _ hwp hw2').2).1 hr
    set w := Real.sqrt ((m : ℝ) + 1 - q)
    rcases lt_trichotomy w w3 with h | h | h
    · have hw1 : 1 ≤ w := by nlinarith
      have := hlow w hw1 h; linarith
    · rw [h] at hw2'; linarith
    · have := hup w h; linarith
  · intro q hq
    have hq0 : 0 < q := hq.1
    have hwp : 0 < Real.sqrt ((m : ℝ) + 1 - q) := Real.sqrt_pos.2 (by linarith [hq.2])
    have hw2' : Real.sqrt ((m : ℝ) + 1 - q) ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith [hq.2])
    rw [(rho_cmp s lam m hs hlam q hq0 _ hwp hw2').1]
    set w := Real.sqrt ((m : ℝ) + 1 - q)
    have hw1 : 1 ≤ w := by nlinarith [hq.2]
    constructor
    · intro hg
      by_contra hn
      push_neg at hn
      have : w3 ≤ w := by nlinarith
      rcases eq_or_lt_of_le this with h | h
      · rw [← h, hw3z] at hg; exact lt_irrefl _ hg
      · have := hup w h; linarith
    · intro hl
      apply hlow w hw1
      nlinarith

end TeleDriving.AsymRich

theorem solution (s lam : ℝ) (hs : 0 < s) (hlam : 0 < lam) (m : ℕ)
    (hm : 2 * lam * s < m) :
    ∃ q3 : ℝ, lam * s ≤ q3 ∧ q3 ≤ m ∧ TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q3 = 1 ∧
      (∀ q : ℝ, lam * s ≤ q → q ≤ m → TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q = 1 → q = q3) ∧
      ∀ q ∈ Set.Ioc (0 : ℝ) m, (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔ q3 < q) :=
  TeleDriving.AsymRich.main s lam hs hlam m hm
