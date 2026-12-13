-- Prove2me | solution 1 for LongShortSI.lemma_EC_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T20:08:15.113641+00:00
-- url     : https://prove2.me/submissions/fe428168-c6ba-4eb7-953b-b64f1bed04e2

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_eb.hex_fe.Thm_LongShortSI_lemma_EC_1

open scoped NNReal
open LongShortSI

namespace LongShortSI.EC2Aux

lemma nonneg_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Nonneg (pair x y) := by
  intro i; cases i <;> assumption

lemma resp2_eq_q2EC2 {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)} (h2b : Stage2bOptimal a d resp2)
    {I w2 : Product → ℝ} (hI : Nonneg I) (hw2 : Nonneg w2) :
    resp2 I w2 = q2EC2 a d I w2 := by
  have h1 := lemma_EC_1 a d ha hd0 hd1 I w2 hI hw2
  have h2 := h2b I hI w2 hw2
  have hle1 := h1.2.1 (resp2 I w2) h2.1
  have hle2 := h2.2 (q2EC2 a d I w2) h1.1
  exact h1.2.2 (resp2 I w2) h2.1 (le_antisymm hle1 hle2)

/-! ### Coordinate-free 2-variable representation of `q2EC2` and supplier payoff -/

def Acoeff (a d Ii : ℝ) : ℝ := a * (1 - d) - 2 * (1 - d ^ 2) * Ii

def Bcoeff (a d Ii Ij : ℝ) : ℝ := a - 2 * (Ii + d * Ij)

noncomputable def q2Gen (a d Ii Ij p w : ℝ) : ℝ :=
  if p ≤ Acoeff a d Ii + d * w ∧ w ≤ Acoeff a d Ij + d * p then
    (Acoeff a d Ii - p + d * w) / (2 * (1 - d ^ 2))
  else if p ≤ Bcoeff a d Ii Ij ∧ Acoeff a d Ij + d * p < w then
    (Bcoeff a d Ii Ij - p) / 2
  else 0

noncomputable def uGen (a d Ii Ij p w : ℝ) : ℝ := p * q2Gen a d Ii Ij p w

noncomputable def f1Gen (a d Ii p w : ℝ) : ℝ :=
  p * (Acoeff a d Ii - p + d * w) / (2 * (1 - d ^ 2))

noncomputable def f2Gen (a d Ii Ij p : ℝ) : ℝ :=
  p * (Bcoeff a d Ii Ij - p) / 2

lemma q2EC2_A_eq (a d : ℝ) (I : Product → ℝ) (wA wB : ℝ) :
    q2EC2 a d I (pair wA wB) .A = q2Gen a d (I .A) (I .B) wA wB := by
  simp only [q2EC2, q2Gen, pair, Product.other, wbar2, what2, Acoeff, Bcoeff]
  congr 1; ring_nf

lemma q2EC2_B_eq (a d : ℝ) (I : Product → ℝ) (wA wB : ℝ) :
    q2EC2 a d I (pair wA wB) .B = q2Gen a d (I .B) (I .A) wB wA := by
  simp only [q2EC2, q2Gen, pair, Product.other, wbar2, what2, Acoeff, Bcoeff]
  congr 1; ring_nf

lemma A_add_dA_eq (a d Ii Ij : ℝ) :
    Acoeff a d Ii + d * Acoeff a d Ij = (1 - d ^ 2) * Bcoeff a d Ii Ij := by
  unfold Acoeff Bcoeff; ring

lemma f2Gen_sub_f1Gen (a d Ii Ij p w : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    f2Gen a d Ii Ij p - f1Gen a d Ii p w =
      p * d * (Acoeff a d Ij + d * p - w) / (2 * (1 - d ^ 2)) := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  unfold f2Gen f1Gen Acoeff Bcoeff
  field_simp; ring

lemma q2Gen_nonneg {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    0 ≤ q2Gen a d Ii Ij p w := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  unfold q2Gen
  split_ifs with h1 h2
  · exact div_nonneg (by linarith [h1.1]) (by linarith)
  · linarith [h2.1]
  · exact le_rfl

lemma q2Gen_eq_zero_of_B_le {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hB : Bcoeff a d Ii Ij ≤ 0) :
    q2Gen a d Ii Ij p w = 0 := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  unfold q2Gen
  split_ifs with h1 h2
  · have hsum : (Acoeff a d Ii + d * w - p) + d * (Acoeff a d Ij + d * p - w) =
        (1 - d ^ 2) * (Bcoeff a d Ii Ij - p) := by
      have := A_add_dA_eq a d Ii Ij; linarith
    have hnonpos : (1 - d ^ 2) * (Bcoeff a d Ii Ij - p) ≤ 0 := by nlinarith
    have h1nn : 0 ≤ Acoeff a d Ii + d * w - p := by linarith [h1.1]
    have h2nn : 0 ≤ d * (Acoeff a d Ij + d * p - w) := mul_nonneg hd0 (by linarith [h1.2])
    have h0 : Acoeff a d Ii - p + d * w = 0 := by linarith
    rw [h0, zero_div]
  · have h0 : Bcoeff a d Ii Ij - p = 0 := by linarith [h2.1]
    rw [h0, zero_div]
  · rfl

lemma q2Gen_eq_zero_of_A_add_le {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hA : Acoeff a d Ii + d * w ≤ 0) :
    q2Gen a d Ii Ij p w = 0 := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  unfold q2Gen
  split_ifs with h1 h2
  · have h0 : Acoeff a d Ii - p + d * w = 0 := by linarith [h1.1]
    rw [h0, zero_div]
  · have hB : Bcoeff a d Ii Ij ≤ 0 := by
      have hsum := A_add_dA_eq a d Ii Ij
      have hdle : d * (Acoeff a d Ij + d * p) ≤ d * w := mul_le_mul_of_nonneg_left h2.2.le hd0
      have : (1 - d ^ 2) * Bcoeff a d Ii Ij ≤ 0 := by nlinarith [sq_nonneg d]
      nlinarith
    have h0 : Bcoeff a d Ii Ij - p = 0 := by linarith [h2.1]
    rw [h0, zero_div]
  · rfl

lemma uGen_pos_imp {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hp : 0 ≤ p)
    (hpos : 0 < uGen a d Ii Ij p w) :
    0 < p ∧ p < Acoeff a d Ii + d * w ∧ p < Bcoeff a d Ii Ij ∧
    uGen a d Ii Ij p w ≤ f1Gen a d Ii p w ∧ uGen a d Ii Ij p w ≤ f2Gen a d Ii Ij p := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hdiff := f2Gen_sub_f1Gen a d Ii Ij p w hd0 hd1
  have hppos : 0 < p := by
    by_contra h
    have hp0 : p = 0 := le_antisymm (not_lt.mp h) hp
    subst hp0; simp [uGen] at hpos
  unfold uGen q2Gen at hpos ⊢
  split_ifs at hpos ⊢ with h1 h2
  · have hEq : p * ((Acoeff a d Ii - p + d * w) / (2 * (1 - d ^ 2))) = f1Gen a d Ii p w := by
      unfold f1Gen; ring
    rw [hEq] at hpos ⊢
    have hAp : p < Acoeff a d Ii + d * w := by
      unfold f1Gen at hpos
      have : 0 < p * (Acoeff a d Ii - p + d * w) := by
        by_contra hc; push Not at hc
        linarith [div_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ 2 * (1 - d ^ 2) by linarith)]
      nlinarith
    have hge : 0 ≤ p * d * (Acoeff a d Ij + d * p - w) / (2 * (1 - d ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg hp hd0) (by linarith [h1.2])) (by linarith)
    have hBp : p < Bcoeff a d Ii Ij := by
      have hsum := A_add_dA_eq a d Ii Ij
      have : (1 - d ^ 2) * (Bcoeff a d Ii Ij - p) =
          (Acoeff a d Ii + d * w - p) + d * (Acoeff a d Ij + d * p - w) := by linarith
      have : 0 ≤ d * (Acoeff a d Ij + d * p - w) := mul_nonneg hd0 (by linarith [h1.2])
      nlinarith
    exact ⟨hppos, hAp, hBp, le_rfl, by linarith⟩
  · have hEq : p * ((Bcoeff a d Ii Ij - p) / 2) = f2Gen a d Ii Ij p := by
      unfold f2Gen; ring
    rw [hEq] at hpos ⊢
    have hBp : p < Bcoeff a d Ii Ij := by
      unfold f2Gen at hpos; nlinarith
    have hle : p * d * (Acoeff a d Ij + d * p - w) / (2 * (1 - d ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hd0) (by linarith [h2.2]))
        (by linarith)
    have hf1pos : 0 < f1Gen a d Ii p w := by linarith
    have hAp : p < Acoeff a d Ii + d * w := by
      unfold f1Gen at hf1pos
      have : 0 < p * (Acoeff a d Ii - p + d * w) := by
        by_contra hc; push Not at hc
        linarith [div_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ 2 * (1 - d ^ 2) by linarith)]
      nlinarith
    exact ⟨hppos, hAp, hBp, by linarith, le_rfl⟩
  · exfalso; linarith

/-- When `A_j + d * p ≤ w` and `p < B_i`, `uGen p w = f2Gen p`. -/
lemma uGen_eq_f2_of_ge {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hpB : p ≤ Bcoeff a d Ii Ij) (hc : Acoeff a d Ij + d * p ≤ w) :
    uGen a d Ii Ij p w = f2Gen a d Ii Ij p := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  unfold uGen q2Gen
  by_cases hlt : Acoeff a d Ij + d * p < w
  · rw [if_neg (fun h => not_lt.mpr h.2 hlt), if_pos ⟨hpB, hlt⟩]; unfold f2Gen; ring
  · have hweq : w = Acoeff a d Ij + d * p := by linarith
    have hsum := A_add_dA_eq a d Ii Ij
    have hc1 : p ≤ Acoeff a d Ii + d * w := by
      have : Acoeff a d Ii + d * w - p = (1 - d ^ 2) * (Bcoeff a d Ii Ij - p) := by
        rw [hweq]; linarith
      nlinarith
    rw [if_pos ⟨hc1, by linarith⟩]
    have hdiff := f2Gen_sub_f1Gen a d Ii Ij p w hd0 hd1
    have h0 : Acoeff a d Ij + d * p - w = 0 := by linarith
    rw [h0, mul_zero, zero_div] at hdiff
    have hf1 : p * ((Acoeff a d Ii - p + d * w) / (2 * (1 - d ^ 2))) = f1Gen a d Ii p w := by
      unfold f1Gen; ring
    linarith

lemma uGen_max_branch1 {a d Ii Ij w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hAw : 0 < Acoeff a d Ii + d * w)
    (hc : w ≤ Acoeff a d Ij + d * ((Acoeff a d Ii + d * w) / 2)) :
    let p1 := (Acoeff a d Ii + d * w) / 2
    0 < p1 ∧ 0 < uGen a d Ii Ij p1 w ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p w ≤ uGen a d Ii Ij p1 w) ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p w = uGen a d Ii Ij p1 w → p = p1) := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  set p1 := (Acoeff a d Ii + d * w) / 2 with hp1_def
  have hp1_pos : 0 < p1 := by rw [hp1_def]; linarith
  have hU1 : uGen a d Ii Ij p1 w = f1Gen a d Ii p1 w := by
    unfold uGen q2Gen f1Gen
    rw [if_pos ⟨by rw [hp1_def]; linarith, hc⟩]; ring
  have hF1_pos : 0 < f1Gen a d Ii p1 w := by
    unfold f1Gen
    apply div_pos _ (by linarith)
    have : Acoeff a d Ii - p1 + d * w = p1 := by rw [hp1_def]; ring
    rw [this]; exact mul_pos hp1_pos hp1_pos
  have hquad : ∀ p, f1Gen a d Ii p1 w - f1Gen a d Ii p w = (p - p1) ^ 2 / (2 * (1 - d ^ 2)) := by
    intro p; unfold f1Gen; rw [hp1_def]; field_simp; ring
  refine ⟨hp1_pos, hU1 ▸ hF1_pos, fun p hp => ?_, fun p hp heq => ?_⟩
  · by_cases hpos : 0 < uGen a d Ii Ij p w
    · have hle := (uGen_pos_imp hd0 hd1 hp hpos).2.2.2.1
      have hsq : 0 ≤ (p - p1) ^ 2 / (2 * (1 - d ^ 2)) := div_nonneg (sq_nonneg _) (by linarith)
      linarith [hquad p]
    · linarith
  · have hpos : 0 < uGen a d Ii Ij p w := by linarith
    have hle := (uGen_pos_imp hd0 hd1 hp hpos).2.2.2.1
    have hsq : (p - p1) ^ 2 / (2 * (1 - d ^ 2)) ≤ 0 := by linarith [hquad p]
    have hsq0 : (p - p1) ^ 2 = 0 := by
      have : (p - p1) ^ 2 ≤ 0 := by
        rcases div_nonpos_iff.mp hsq with ⟨_, h⟩ | ⟨h, _⟩
        · linarith
        · exact h
      linarith [sq_nonneg (p - p1)]
    linarith [sq_eq_zero_iff.mp hsq0]

lemma uGen_max_branch2 {a d Ii Ij w : ℝ} (hdpos : 0 < d) (hd1 : d < 1)
    (hAw : 0 < Acoeff a d Ii + d * w)
    (hlo : Acoeff a d Ij + d * ((Acoeff a d Ii + d * w) / 2) ≤ w)
    (hhi : w < Acoeff a d Ij + d * (Bcoeff a d Ii Ij / 2)) :
    let pk := (w - Acoeff a d Ij) / d
    0 < pk ∧ 0 < uGen a d Ii Ij pk w ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p w ≤ uGen a d Ii Ij pk w) ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p w = uGen a d Ii Ij pk w → p = pk) := by
  have hd0 : 0 ≤ d := hdpos.le
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  set pk := (w - Acoeff a d Ij) / d with hpk_def
  have hwk : w = Acoeff a d Ij + d * pk := by
    rw [hpk_def]; field_simp [hdpos.ne']; ring
  have hp1_le_pk : (Acoeff a d Ii + d * w) / 2 ≤ pk := by
    rw [hpk_def, le_div_iff₀ hdpos]; linarith
  have hpk_lt_p2 : pk < Bcoeff a d Ii Ij / 2 := by
    rw [hpk_def, div_lt_iff₀ hdpos]; linarith
  have hpk_pos : 0 < pk := by linarith
  have hB_pos : 0 < Bcoeff a d Ii Ij := by linarith
  have hc1 : pk ≤ Acoeff a d Ii + d * w := by
    have hsum := A_add_dA_eq a d Ii Ij
    have : Acoeff a d Ii + d * w - pk = (1 - d ^ 2) * (Bcoeff a d Ii Ij - pk) := by
      rw [hwk]; linarith
    nlinarith
  have hU_f1 : uGen a d Ii Ij pk w = f1Gen a d Ii pk w := by
    unfold uGen q2Gen f1Gen
    rw [if_pos ⟨hc1, by linarith⟩]; ring
  have hU_f2 : uGen a d Ii Ij pk w = f2Gen a d Ii Ij pk :=
    uGen_eq_f2_of_ge hd0 hd1 (by linarith) (by linarith)
  have hU_pos : 0 < uGen a d Ii Ij pk w := by
    rw [hU_f2]; unfold f2Gen; nlinarith
  have hstrict : ∀ p, 0 ≤ p → p ≠ pk → uGen a d Ii Ij p w < uGen a d Ii Ij pk w := by
    intro p hp hne
    by_cases hpos : 0 < uGen a d Ii Ij p w
    · have hle := uGen_pos_imp hd0 hd1 hp hpos
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt2 : f2Gen a d Ii Ij p < f2Gen a d Ii Ij pk := by
          have : f2Gen a d Ii Ij pk - f2Gen a d Ii Ij p =
              (pk - p) * (Bcoeff a d Ii Ij - pk - p) / 2 := by unfold f2Gen; ring
          have : 0 < (pk - p) * (Bcoeff a d Ii Ij - pk - p) / 2 := by nlinarith
          linarith
        linarith
      · have hlt1 : f1Gen a d Ii p w < f1Gen a d Ii pk w := by
          have : f1Gen a d Ii pk w - f1Gen a d Ii p w =
              (p - pk) * (p + pk - (Acoeff a d Ii + d * w)) / (2 * (1 - d ^ 2)) := by
            unfold f1Gen; ring
          have : 0 < (p - pk) * (p + pk - (Acoeff a d Ii + d * w)) / (2 * (1 - d ^ 2)) := by
            apply div_pos _ (by linarith); nlinarith
          linarith
        linarith
    · linarith
  refine ⟨hpk_pos, hU_pos, fun p hp => ?_, fun p hp heq => ?_⟩
  · by_cases hEq : p = pk
    · rw [hEq]
    · exact (hstrict p hp hEq).le
  · by_contra hne; linarith [hstrict p hp hne]

lemma uGen_max_branch3 {a d Ii Ij w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hB : 0 < Bcoeff a d Ii Ij)
    (hc : Acoeff a d Ij + d * (Bcoeff a d Ii Ij / 2) ≤ w) :
    let p2 := Bcoeff a d Ii Ij / 2
    0 < p2 ∧ 0 < uGen a d Ii Ij p2 w ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p w ≤ uGen a d Ii Ij p2 w) ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p w = uGen a d Ii Ij p2 w → p = p2) := by
  set p2 := Bcoeff a d Ii Ij / 2 with hp2_def
  have hp2_pos : 0 < p2 := by rw [hp2_def]; linarith
  have hU2 : uGen a d Ii Ij p2 w = f2Gen a d Ii Ij p2 :=
    uGen_eq_f2_of_ge hd0 hd1 (by rw [hp2_def]; linarith) hc
  have hF2_pos : 0 < f2Gen a d Ii Ij p2 := by unfold f2Gen; rw [hp2_def]; nlinarith
  have hquad : ∀ p, f2Gen a d Ii Ij p2 - f2Gen a d Ii Ij p = (p - p2) ^ 2 / 2 := by
    intro p; unfold f2Gen; rw [hp2_def]; ring
  refine ⟨hp2_pos, hU2 ▸ hF2_pos, fun p hp => ?_, fun p hp heq => ?_⟩
  · by_cases hpos : 0 < uGen a d Ii Ij p w
    · have hle := (uGen_pos_imp hd0 hd1 hp hpos).2.2.2.2
      linarith [hquad p, sq_nonneg (p - p2)]
    · linarith
  · have hpos : 0 < uGen a d Ii Ij p w := by linarith
    have hle := (uGen_pos_imp hd0 hd1 hp hpos).2.2.2.2
    have hsq0 : (p - p2) ^ 2 = 0 := by nlinarith [hquad p, sq_nonneg (p - p2)]
    linarith [sq_eq_zero_iff.mp hsq0]

/-- Standalone interior FOC lemma: if `p` is a best response to `w` with `p < A_i + d w`
and `w < A_j + d p`, then `p = (A_i + d w) / 2`. -/
lemma uGen_interior_FOC {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hpA : p < Acoeff a d Ii + d * w) (hwA : w < Acoeff a d Ij + d * p)
    (hopt : ∀ z, 0 ≤ z → uGen a d Ii Ij z w ≤ uGen a d Ii Ij p w) :
    p = (Acoeff a d Ii + d * w) / 2 := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hAw : 0 < Acoeff a d Ii + d * w := by linarith
  have hc : w ≤ Acoeff a d Ij + d * ((Acoeff a d Ii + d * w) / 2) := by
    by_contra hlt; push Not at hlt
    have hdpos : 0 < d := by
      by_contra hd; have hd0' : d = 0 := le_antisymm (not_lt.mp hd) hd0
      subst hd0'; linarith
    have hp1_lt : (Acoeff a d Ii + d * w) / 2 < p := by
      have : d * ((Acoeff a d Ii + d * w) / 2) < d * p := by linarith
      exact lt_of_mul_lt_mul_left this hd0
    set pmid := max ((Acoeff a d Ii + d * w) / 2) ((w - Acoeff a d Ij) / d)
    have hpmid_lt : pmid < p := max_lt hp1_lt (by rw [div_lt_iff₀ hdpos]; linarith)
    have hpmid_ge1 : (Acoeff a d Ii + d * w) / 2 ≤ pmid := le_max_left _ _
    have hpmid_nn : 0 ≤ pmid := le_trans (by linarith) hpmid_ge1
    have hc1' : pmid ≤ Acoeff a d Ii + d * w := by linarith
    have hc2' : w ≤ Acoeff a d Ij + d * pmid := by
      have := (div_le_iff₀ hdpos).mp (le_max_right ((Acoeff a d Ii + d * w) / 2) ((w - Acoeff a d Ij) / d))
      linarith
    have hU_pmid : uGen a d Ii Ij pmid w = f1Gen a d Ii pmid w := by
      unfold uGen q2Gen f1Gen; rw [if_pos ⟨hc1', hc2'⟩]; ring
    have hU_p : uGen a d Ii Ij p w = f1Gen a d Ii p w := by
      unfold uGen q2Gen f1Gen; rw [if_pos ⟨hpA.le, hwA.le⟩]; ring
    have hf1_gt : f1Gen a d Ii p w < f1Gen a d Ii pmid w := by
      have hsub : f1Gen a d Ii pmid w - f1Gen a d Ii p w =
          (p - pmid) * (p + pmid - (Acoeff a d Ii + d * w)) / (2 * (1 - d ^ 2)) := by
        unfold f1Gen; ring
      have hnum : 0 < (p - pmid) * (p + pmid - (Acoeff a d Ii + d * w)) :=
        mul_pos (by linarith) (by linarith)
      have hpos : 0 < (p - pmid) * (p + pmid - (Acoeff a d Ii + d * w)) / (2 * (1 - d ^ 2)) :=
        div_pos hnum (by linarith)
      linarith
    linarith [hopt pmid hpmid_nn]
  have hbr := uGen_max_branch1 hd0 hd1 hAw hc
  exact hbr.2.2.2 p hp (le_antisymm (hbr.2.2.1 p hp) (hopt _ hbr.1.le))

/-- Standalone helper: if `A_i + d w > 0` and `B_i > 0`, any best response yields positive payoff. -/
lemma uGen_pos_of_A_B {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hAw : 0 < Acoeff a d Ii + d * w) (hB : 0 < Bcoeff a d Ii Ij)
    (hopt : ∀ z, 0 ≤ z → uGen a d Ii Ij z w ≤ uGen a d Ii Ij p w) :
    0 < uGen a d Ii Ij p w := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  set z0 := min ((Acoeff a d Ii + d * w) / 2) (Bcoeff a d Ii Ij / 2)
  have hz0_pos : 0 < z0 := lt_min (by linarith) (by linarith)
  have hz0_le1 : z0 ≤ (Acoeff a d Ii + d * w) / 2 := min_le_left _ _
  have hz0_le2 : z0 ≤ Bcoeff a d Ii Ij / 2 := min_le_right _ _
  have hUz0 : 0 < uGen a d Ii Ij z0 w := by
    unfold uGen q2Gen
    split_ifs with hc1 hc2
    · exact mul_pos hz0_pos (div_pos (by linarith) (by linarith))
    · exact mul_pos hz0_pos (by linarith)
    · exfalso
      by_cases hwle : w ≤ Acoeff a d Ij + d * z0
      · exact hc1 ⟨by linarith, hwle⟩
      · exact hc2 ⟨by linarith, not_le.mp hwle⟩
  exact lt_of_lt_of_le hUz0 (hopt z0 hz0_pos.le)

/-! ### Algebraic threshold relations -/

lemma Ibar_lt_iff {a d Ii Ij : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Ii < Ibar a d Ij ↔ 0 < 2 * Acoeff a d Ii + d * Acoeff a d Ij := by
  have h1d : 0 < 1 + d := by linarith
  have h1md : 0 < 1 - d := by linarith
  unfold Ibar Acoeff
  have hId : 2 * (a * (1 - d) - 2 * (1 - d ^ 2) * Ii) +
      d * (a * (1 - d) - 2 * (1 - d ^ 2) * Ij) =
      4 * (1 - d ^ 2) * ((a * (2 + d) / (1 + d) - 2 * d * Ij) / 4 - Ii) := by
    field_simp [h1d.ne']; ring
  rw [hId]
  have hpos : 0 < 4 * (1 - d ^ 2) := by nlinarith
  constructor <;> intro h <;> nlinarith

lemma Ihat_lt_iff {a d Ii Ij : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Ij < Ihat a d Ii ↔ 0 < Acoeff a d Ij + d * (Bcoeff a d Ii Ij / 2) := by
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  unfold Ihat Acoeff Bcoeff
  have hId : (a * (1 - d) - 2 * (1 - d ^ 2) * Ij) + d * ((a - 2 * (Ii + d * Ij)) / 2) =
      (2 - d ^ 2) * ((a * (2 - d) - 2 * d * Ii) / (2 * (2 - d ^ 2)) - Ij) := by
    field_simp [h2d2.ne']; ring
  rw [hId]
  constructor <;> intro h <;> nlinarith

lemma Ihat_sub_Ibar (a d Ii : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Ihat a d Ii - Ibar a d Ii =
      d ^ 3 * (a - 2 * (1 + d) * Ii) / (4 * (1 + d) * (2 - d ^ 2)) := by
  have h1d : 1 + d ≠ 0 := by linarith
  have h2d2 : 2 - d ^ 2 ≠ 0 := by nlinarith
  unfold Ihat Ibar
  field_simp; ring

lemma Acoeff_pos_iff {a d Ii : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    0 < Acoeff a d Ii ↔ Ii < a / (2 * (1 + d)) := by
  have h1d : 0 < 1 + d := by linarith
  have h1md : 0 < 1 - d := by linarith
  unfold Acoeff
  have hId : a * (1 - d) - 2 * (1 - d ^ 2) * Ii = 2 * (1 - d ^ 2) * (a / (2 * (1 + d)) - Ii) := by
    field_simp [h1d.ne']; ring
  rw [hId]
  have hpos : 0 < 2 * (1 - d ^ 2) := by nlinarith
  constructor <;> intro h <;> nlinarith

lemma w2FOC_eq_coeff (a d Ii Ij : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    w2FOC a d Ii Ij = (2 * Acoeff a d Ii + d * Acoeff a d Ij) / (4 - d ^ 2) := by
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold w2FOC Acoeff
  field_simp; ring

lemma w2FOC_br_rel (a d Ii Ij : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (Acoeff a d Ii + d * w2FOC a d Ij Ii) / 2 = w2FOC a d Ii Ij := by
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  rw [w2FOC_eq_coeff a d Ii Ij hd0 hd1, w2FOC_eq_coeff a d Ij Ii hd0 hd1]
  field_simp; ring

/-! ### Helper to package Nash equilibrium + uniqueness for a given inventory vector `I` -/

lemma stage2Payoff_eq_uGen {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)} (h2b : Stage2bOptimal a d resp2)
    {I : Product → ℝ} (hI : Nonneg I) (xA xB : ℝ≥0) :
    stage2Payoff resp2 I .A xA xB = uGen a d (I .A) (I .B) (xA : ℝ) (xB : ℝ) ∧
    stage2Payoff resp2 I .B xA xB = uGen a d (I .B) (I .A) (xB : ℝ) (xA : ℝ) := by
  have hreq := resp2_eq_q2EC2 ha hd0 hd1 h2b hI
    (nonneg_pair (NNReal.coe_nonneg xA) (NNReal.coe_nonneg xB))
  unfold stage2Payoff uGen
  rw [hreq]
  refine ⟨?_, ?_⟩
  · simp only [pair]; rw [q2EC2_A_eq]
  · simp only [pair]; rw [q2EC2_B_eq]

/-- Asymmetric core lemma: handles Region 2 for product `i` (with opponent `j`). -/
lemma region2_nash_and_unique {a d Ii Ij : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (h1 : Ii < Ibar a d Ij) (h2 : Ibar a d Ii ≤ Ij) (h3 : Ij < Ihat a d Ii) :
    let wi := (1 - d) * (2 * (1 + d) * Ij - a) / d
    0 < d ∧ 0 < wi ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p 0 ≤ uGen a d Ii Ij wi 0) ∧
    (∀ q, 0 ≤ q → uGen a d Ij Ii q wi ≤ uGen a d Ij Ii 0 wi) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∀ p, 0 ≤ p → uGen a d Ii Ij p y ≤ uGen a d Ii Ij x y) →
      (∀ q, 0 ≤ q → uGen a d Ij Ii q x ≤ uGen a d Ij Ii y x) →
      q2Gen a d Ii Ij x y = q2Gen a d Ii Ij wi 0 ∧
      q2Gen a d Ij Ii y x = q2Gen a d Ij Ii 0 wi ∧
      uGen a d Ii Ij x y = uGen a d Ii Ij wi 0 ∧
      uGen a d Ij Ii y x = uGen a d Ij Ii 0 wi) := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hdpos : 0 < d := by
    by_contra h; have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
    subst hd0'
    have hEq := Ihat_sub_Ibar a 0 Ii le_rfl (by norm_num)
    simp at hEq; linarith
  have hA1 : 0 < 2 * Acoeff a d Ii + d * Acoeff a d Ij := (Ibar_lt_iff hd0 hd1).mp h1
  have hA2 : 2 * Acoeff a d Ij + d * Acoeff a d Ii ≤ 0 := by
    by_contra hc; push Not at hc
    exact not_lt.mpr h2 ((Ibar_lt_iff hd0 hd1).mpr hc)
  have hIhat : 0 < Acoeff a d Ij + d * (Bcoeff a d Ii Ij / 2) := (Ihat_lt_iff hd0 hd1).mp h3
  have hAi_pos : 0 < Acoeff a d Ii := by
    have : 0 < (4 - d ^ 2) * Acoeff a d Ii := by nlinarith
    nlinarith
  have hAj_neg : Acoeff a d Ij < 0 := by nlinarith
  have hBi_pos : 0 < Bcoeff a d Ii Ij := by
    have : 0 < d * (Bcoeff a d Ii Ij / 2) := by linarith
    nlinarith
  have hBj_pos : 0 < Bcoeff a d Ij Ii := by
    have hIlt : Ii < a / (2 * (1 + d)) := (Acoeff_pos_iff hd0 hd1).mp hAi_pos
    have h3' : Ij * (2 * (2 - d ^ 2)) < a * (2 - d) - 2 * d * Ii := by
      unfold Ihat at h3; exact (lt_div_iff₀ (by linarith)).mp h3
    have hId : (2 - d ^ 2) * Bcoeff a d Ij Ii =
        (a * (2 - d) - 2 * d * Ii - 2 * (2 - d ^ 2) * Ij) +
          d * (1 - d) * (a - 2 * (1 + d) * Ii) := by
      unfold Bcoeff; ring
    have hpos1 : 0 < a - 2 * (1 + d) * Ii := by
      have := (lt_div_iff₀ (show 0 < 2 * (1 + d) by linarith)).mp hIlt; linarith
    have hpos2 : 0 < d * (1 - d) * (a - 2 * (1 + d) * Ii) :=
      mul_pos (mul_pos hdpos (by linarith)) hpos1
    nlinarith
  set wi := (1 - d) * (2 * (1 + d) * Ij - a) / d with hwi_def
  have hwi_eq : wi = (0 - Acoeff a d Ij) / d := by
    rw [hwi_def]; unfold Acoeff; field_simp [hdpos.ne']; ring
  have hwi_pos : 0 < wi := by rw [hwi_eq]; exact div_pos (by linarith) hdpos
  have hAj_dwi : Acoeff a d Ij + d * wi = 0 := by
    rw [hwi_eq]; field_simp [hdpos.ne']; ring
  have hbr_i := uGen_max_branch2 (a := a) (d := d) (Ii := Ii) (Ij := Ij) (w := 0) hdpos hd1
    (by linarith) (by linarith) (by linarith)
  rw [← hwi_eq] at hbr_i
  have hbr_j : ∀ q, 0 ≤ q → uGen a d Ij Ii q wi ≤ uGen a d Ij Ii 0 wi := by
    intro q hq
    have hq0 := q2Gen_eq_zero_of_A_add_le (a := a) (d := d) (Ii := Ij) (Ij := Ii) (w := wi)
      hd0 hd1 hq (by linarith)
    have h00 := q2Gen_eq_zero_of_A_add_le (a := a) (d := d) (Ii := Ij) (Ij := Ii) (w := wi)
      hd0 hd1 le_rfl (by linarith)
    simp only [uGen, hq0, h00, mul_zero, le_rfl]
  refine ⟨hdpos, hwi_pos, hbr_i.2.2.1, hbr_j, ?_⟩
  intro x y hx hy hnx hny
  have hwi_lt_p2 : wi < Bcoeff a d Ii Ij / 2 := by
    rw [hwi_eq, div_lt_iff₀ hdpos]; linarith
  have hUwi_f2 : uGen a d Ii Ij wi y = f2Gen a d Ii Ij wi :=
    uGen_eq_f2_of_ge hd0 hd1 (by linarith) (by linarith)
  have hUwi_pos : 0 < uGen a d Ii Ij wi y := by
    rw [hUwi_f2]; unfold f2Gen; nlinarith
  have hux_pos : 0 < uGen a d Ii Ij x y := lt_of_lt_of_le hUwi_pos (hnx wi hwi_pos.le)
  -- x ≥ wi
  have hx_ge_wi : wi ≤ x := by
    by_contra hlt; push Not at hlt
    have hle := (uGen_pos_imp hd0 hd1 hx hux_pos).2.2.2.2
    have hlt2 : f2Gen a d Ii Ij x < f2Gen a d Ii Ij wi := by
      have : f2Gen a d Ii Ij wi - f2Gen a d Ii Ij x =
          (wi - x) * (Bcoeff a d Ii Ij - wi - x) / 2 := by unfold f2Gen; ring
      have : 0 < (wi - x) * (Bcoeff a d Ii Ij - wi - x) / 2 := by nlinarith
      linarith
    linarith [hnx wi hwi_pos.le]
  -- u_j(y, x) = 0
  have huy_zero : uGen a d Ij Ii y x = 0 := by
    by_contra hne
    have huy_nn : 0 ≤ uGen a d Ij Ii y x := mul_nonneg hy (q2Gen_nonneg hd0 hd1)
    have huy_pos : 0 < uGen a d Ij Ii y x := lt_of_le_of_ne huy_nn (Ne.symm hne)
    have hix := uGen_pos_imp hd0 hd1 hx hux_pos
    have hjy := uGen_pos_imp hd0 hd1 hy huy_pos
    have hx_eq := uGen_interior_FOC hd0 hd1 hx hix.2.1 hjy.2.1 hnx
    have hy_eq := uGen_interior_FOC hd0 hd1 hy hjy.2.1 hix.2.1 hny
    have hsys : (4 - d ^ 2) * y = 2 * Acoeff a d Ij + d * Acoeff a d Ii := by
      have h1' : 2 * x - d * y = Acoeff a d Ii := by linarith
      have h2' : 2 * y - d * x = Acoeff a d Ij := by linarith
      calc (4 - d ^ 2) * y = 2 * (2 * y - d * x) + d * (2 * x - d * y) := by ring
      _ = 2 * Acoeff a d Ij + d * Acoeff a d Ii := by rw [h1', h2']
    have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
    nlinarith [hjy.1]
  -- x ≤ wi
  have hx_le_wi : x ≤ wi := by
    by_contra hgt; push Not at hgt
    have hAj_x_pos : 0 < Acoeff a d Ij + d * x := by nlinarith
    have hpos := uGen_pos_of_A_B hd0 hd1 hAj_x_pos hBj_pos hny
    linarith
  have hx_eq_wi : x = wi := le_antisymm hx_le_wi hx_ge_wi
  subst hx_eq_wi
  have hU0 : uGen a d Ii Ij wi 0 = f2Gen a d Ii Ij wi :=
    uGen_eq_f2_of_ge hd0 hd1 (by linarith) (by linarith)
  have hqi_eq : q2Gen a d Ii Ij wi y = q2Gen a d Ii Ij wi 0 := by
    have hUeq : uGen a d Ii Ij wi y = uGen a d Ii Ij wi 0 := by linarith
    unfold uGen at hUeq
    exact mul_left_cancel₀ hwi_pos.ne' hUeq
  have hqj_eq : q2Gen a d Ij Ii y wi = q2Gen a d Ij Ii 0 wi := by
    rw [q2Gen_eq_zero_of_A_add_le (w := wi) hd0 hd1 hy (by linarith),
      q2Gen_eq_zero_of_A_add_le (w := wi) hd0 hd1 le_rfl (by linarith)]
  refine ⟨hqi_eq, hqj_eq, ?_, ?_⟩
  · unfold uGen; rw [hqi_eq]
  · unfold uGen; rw [hqj_eq, q2Gen_eq_zero_of_A_add_le (w := wi) hd0 hd1 le_rfl (by linarith)]; ring

/-- Asymmetric core lemma: handles Region 3 for product `i` (with opponent `j`). -/
lemma region3_nash_and_unique {a d Ii Ij : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (h2 : Ihat a d Ii ≤ Ij) (h3 : 2 * d * Ij < a - 2 * Ii) :
    let wi := (a - 2 * (Ii + d * Ij)) / 2
    Ibar a d Ii ≤ Ij ∧ 0 < wi ∧
    (∀ p, 0 ≤ p → uGen a d Ii Ij p 0 ≤ uGen a d Ii Ij wi 0) ∧
    (∀ q, 0 ≤ q → uGen a d Ij Ii q wi ≤ uGen a d Ij Ii 0 wi) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∀ p, 0 ≤ p → uGen a d Ii Ij p y ≤ uGen a d Ii Ij x y) →
      (∀ q, 0 ≤ q → uGen a d Ij Ii q x ≤ uGen a d Ij Ii y x) →
      q2Gen a d Ii Ij x y = q2Gen a d Ii Ij wi 0 ∧
      q2Gen a d Ij Ii y x = q2Gen a d Ij Ii 0 wi ∧
      uGen a d Ii Ij x y = uGen a d Ii Ij wi 0 ∧
      uGen a d Ij Ii y x = uGen a d Ij Ii 0 wi) := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hBi_pos : 0 < Bcoeff a d Ii Ij := by unfold Bcoeff; linarith
  have hAj_c : Acoeff a d Ij + d * (Bcoeff a d Ii Ij / 2) ≤ 0 := by
    by_contra hc; push Not at hc
    exact not_lt.mpr h2 ((Ihat_lt_iff hd0 hd1).mpr hc)
  have hIi_lt : Ii < a / (2 * (1 + d)) := by
    rw [lt_div_iff₀ (show 0 < 2 * (1 + d) by linarith)]
    rcases eq_or_lt_of_le hd0 with rfl | hdpos
    · linarith
    · have h2' : a * (2 - d) - 2 * d * Ii ≤ Ij * (2 * (2 - d ^ 2)) := by
        unfold Ihat at h2; exact (div_le_iff₀ (by linarith)).mp h2
      have hmul : d * (a * (2 - d) - 2 * d * Ii) < (2 - d ^ 2) * (a - 2 * Ii) := by nlinarith
      have : 2 * (1 - d) * (a - 2 * (1 + d) * Ii) =
          (2 - d ^ 2) * (a - 2 * Ii) - d * (a * (2 - d) - 2 * d * Ii) := by ring
      have : 0 < 2 * (1 - d) * (a - 2 * (1 + d) * Ii) := by linarith
      nlinarith
  have hIbar_le : Ibar a d Ii ≤ Ij := by
    have hsub := Ihat_sub_Ibar a d Ii hd0 hd1
    have hpos : 0 < a - 2 * (1 + d) * Ii := by
      have := (lt_div_iff₀ (show 0 < 2 * (1 + d) by linarith)).mp hIi_lt; linarith
    have hnn : 0 ≤ Ihat a d Ii - Ibar a d Ii := by
      rw [hsub]
      exact div_nonneg (mul_nonneg (pow_nonneg hd0 3) hpos.le) (by nlinarith)
    linarith
  set wi := Bcoeff a d Ii Ij / 2 with hwi_def
  have hbr_i := uGen_max_branch3 (a := a) (d := d) (Ii := Ii) (Ij := Ij) (w := 0) hd0 hd1 hBi_pos hAj_c
  have hbr_j : ∀ q, 0 ≤ q → uGen a d Ij Ii q wi ≤ uGen a d Ij Ii 0 wi := by
    intro q hq
    have hq0 := q2Gen_eq_zero_of_A_add_le (a := a) (d := d) (Ii := Ij) (Ij := Ii) (w := wi)
      hd0 hd1 hq hAj_c
    have h00 := q2Gen_eq_zero_of_A_add_le (a := a) (d := d) (Ii := Ij) (Ij := Ii) (w := wi)
      hd0 hd1 le_rfl hAj_c
    simp only [uGen, hq0, h00, mul_zero, le_rfl]
  refine ⟨hIbar_le, hbr_i.1, hbr_i.2.2.1, hbr_j, ?_⟩
  intro x y hx hy hnx _hny
  have hbr_iy := uGen_max_branch3 (a := a) (d := d) (Ii := Ii) (Ij := Ij) (w := y) hd0 hd1 hBi_pos
    (le_trans hAj_c hy)
  have hx_eq : x = wi := hbr_iy.2.2.2 x hx (le_antisymm (hbr_iy.2.2.1 x hx) (hnx wi hbr_iy.1.le))
  subst hx_eq
  have hU_y : uGen a d Ii Ij wi y = f2Gen a d Ii Ij wi :=
    uGen_eq_f2_of_ge hd0 hd1 (by rw [hwi_def]; linarith) (le_trans hAj_c hy)
  have hU_0 : uGen a d Ii Ij wi 0 = f2Gen a d Ii Ij wi :=
    uGen_eq_f2_of_ge hd0 hd1 (by rw [hwi_def]; linarith) hAj_c
  have hqi_eq : q2Gen a d Ii Ij wi y = q2Gen a d Ii Ij wi 0 := by
    have : uGen a d Ii Ij wi y = uGen a d Ii Ij wi 0 := by linarith
    unfold uGen at this; exact mul_left_cancel₀ hbr_i.1.ne' this
  have hqj_eq : q2Gen a d Ij Ii y wi = q2Gen a d Ij Ii 0 wi := by
    rw [q2Gen_eq_zero_of_A_add_le (w := wi) hd0 hd1 hy hAj_c,
      q2Gen_eq_zero_of_A_add_le (w := wi) hd0 hd1 le_rfl hAj_c]
  refine ⟨hqi_eq, hqj_eq, ?_, ?_⟩
  · unfold uGen; rw [hqi_eq, hwi_def]; rfl
  · unfold uGen; rw [hqj_eq, q2Gen_eq_zero_of_A_add_le (w := wi) hd0 hd1 le_rfl hAj_c]; ring

/-- Helper for Region 1: if `Ii < Ibar Ij`, `Ij < Ibar Ii`, `B_j > 0`, and `w` is a best response
of `j` to `p`, then `A_i + d * w > 0`. -/
lemma region1_A_add_pos {a d Ii Ij p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hi : Ii < Ibar a d Ij) (hj : Ij < Ibar a d Ii) (hBj : 0 < Bcoeff a d Ij Ii)
    (hopt : ∀ q, 0 ≤ q → uGen a d Ij Ii q p ≤ uGen a d Ij Ii w p) :
    0 < Acoeff a d Ii + d * w := by
  by_cases hAi_pos : 0 < Acoeff a d Ii
  · nlinarith
  · push Not at hAi_pos
    have h1' : 0 < 2 * Acoeff a d Ii + d * Acoeff a d Ij := (Ibar_lt_iff hd0 hd1).mp hi
    have hAj_pos : 0 < Acoeff a d Ij := by nlinarith
    have hIj_lt : Ij < a / (2 * (1 + d)) := (Acoeff_pos_iff hd0 hd1).mp hAj_pos
    have hIbar_le_Ihat : Ibar a d Ij ≤ Ihat a d Ij := by
      have hsub := Ihat_sub_Ibar a d Ij hd0 hd1
      have hpos : 0 < a - 2 * (1 + d) * Ij := by
        have := (lt_div_iff₀ (show 0 < 2 * (1 + d) by linarith)).mp hIj_lt; linarith
      have : 0 ≤ Ihat a d Ij - Ibar a d Ij := by
        rw [hsub]; exact div_nonneg (mul_nonneg (pow_nonneg hd0 3) hpos.le) (by nlinarith)
      linarith
    have hIi_lt_Ihat : Ii < Ihat a d Ij := lt_of_lt_of_le hi hIbar_le_Ihat
    have hIhat_pos : 0 < Acoeff a d Ii + d * (Bcoeff a d Ij Ii / 2) := (Ihat_lt_iff hd0 hd1).mp hIi_lt_Ihat
    have hAj_p : 0 < Acoeff a d Ij + d * p := by nlinarith
    have hpos_mid : 0 < Acoeff a d Ii + d * ((Acoeff a d Ij + d * p) / 2) := by
      have hsqp : 0 ≤ d ^ 2 * p := mul_nonneg (sq_nonneg d) hp
      have hId : 2 * (Acoeff a d Ii + d * ((Acoeff a d Ij + d * p) / 2)) =
          (2 * Acoeff a d Ii + d * Acoeff a d Ij) + d ^ 2 * p := by ring
      linarith
    by_cases hc1 : p ≤ Acoeff a d Ii + d * ((Acoeff a d Ij + d * p) / 2)
    · have hbr := uGen_max_branch1 hd0 hd1 hAj_p hc1
      have hw_eq : w = (Acoeff a d Ij + d * p) / 2 :=
        hbr.2.2.2 w hw (le_antisymm (hbr.2.2.1 w hw) (hopt _ hbr.1.le))
      rw [hw_eq]; exact hpos_mid
    · push Not at hc1
      by_cases hc2 : p < Acoeff a d Ii + d * (Bcoeff a d Ij Ii / 2)
      · have hdpos : 0 < d := by
          by_contra hd; have hd0' : d = 0 := le_antisymm (not_lt.mp hd) hd0
          subst hd0'; linarith
        have hbr := uGen_max_branch2 hdpos hd1 hAj_p hc1.le hc2
        have hw_eq : w = (p - Acoeff a d Ii) / d :=
          hbr.2.2.2 w hw (le_antisymm (hbr.2.2.1 w hw) (hopt _ hbr.1.le))
        have hdw : d * w = p - Acoeff a d Ii := by rw [hw_eq]; field_simp [hdpos.ne']
        linarith
      · push Not at hc2
        have hbr := uGen_max_branch3 hd0 hd1 hBj hc2
        have hw_eq : w = Bcoeff a d Ij Ii / 2 :=
          hbr.2.2.2 w hw (le_antisymm (hbr.2.2.1 w hw) (hopt _ hbr.1.le))
        rw [hw_eq]; exact hIhat_pos

/-- Region 1 core lemma: both `I_A < Ibar I_B` and `I_B < Ibar I_A`. -/
lemma region1_nash_and_unique {a d IA IB : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hA : IA < Ibar a d IB) (hB : IB < Ibar a d IA) :
    let wA := w2FOC a d IA IB
    let wB := w2FOC a d IB IA
    0 < wA ∧ 0 < wB ∧
    (∀ p, 0 ≤ p → uGen a d IA IB p wB ≤ uGen a d IA IB wA wB) ∧
    (∀ q, 0 ≤ q → uGen a d IB IA q wA ≤ uGen a d IB IA wB wA) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∀ p, 0 ≤ p → uGen a d IA IB p y ≤ uGen a d IA IB x y) →
      (∀ q, 0 ≤ q → uGen a d IB IA q x ≤ uGen a d IB IA y x) →
      x = wA ∧ y = wB) := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have hAA : 0 < 2 * Acoeff a d IA + d * Acoeff a d IB := (Ibar_lt_iff hd0 hd1).mp hA
  have hBB : 0 < 2 * Acoeff a d IB + d * Acoeff a d IA := (Ibar_lt_iff hd0 hd1).mp hB
  set wA := w2FOC a d IA IB with hwA_def
  set wB := w2FOC a d IB IA with hwB_def
  have hwA_pos : 0 < wA := by rw [hwA_def, w2FOC_eq_coeff a d IA IB hd0 hd1]; exact div_pos hAA h4d2
  have hwB_pos : 0 < wB := by rw [hwB_def, w2FOC_eq_coeff a d IB IA hd0 hd1]; exact div_pos hBB h4d2
  have hrelA : (Acoeff a d IA + d * wB) / 2 = wA := w2FOC_br_rel a d IA IB hd0 hd1
  have hrelB : (Acoeff a d IB + d * wA) / 2 = wB := w2FOC_br_rel a d IB IA hd0 hd1
  have hAA_wB : 0 < Acoeff a d IA + d * wB := by linarith
  have hBB_wA : 0 < Acoeff a d IB + d * wA := by linarith
  have hcA : wB ≤ Acoeff a d IB + d * ((Acoeff a d IA + d * wB) / 2) := by
    rw [hrelA]; linarith
  have hcB : wA ≤ Acoeff a d IA + d * ((Acoeff a d IB + d * wA) / 2) := by
    rw [hrelB]; linarith
  have hbrA := uGen_max_branch1 (a := a) (d := d) (Ii := IA) (Ij := IB) (w := wB) hd0 hd1
    hAA_wB hcA
  have hbrB := uGen_max_branch1 (a := a) (d := d) (Ii := IB) (Ij := IA) (w := wA) hd0 hd1
    hBB_wA hcB
  rw [hrelA] at hbrA
  rw [hrelB] at hbrB
  refine ⟨hwA_pos, hwB_pos, hbrA.2.2.1, hbrB.2.2.1, ?_⟩
  intro x y hx hy hnx hny
  have hAeq : Acoeff a d IA = 2 * wA - d * wB := by linarith
  have hBeq : Acoeff a d IB = 2 * wB - d * wA := by linarith
  have hBA_pos : 0 < Bcoeff a d IA IB := by
    have hsum := A_add_dA_eq a d IA IB
    have hId : (1 - d ^ 2) * Bcoeff a d IA IB = (2 - d ^ 2) * wA + d * wB := by
      rw [← hsum, hAeq, hBeq]; ring
    have hpos : 0 < (2 - d ^ 2) * wA + d * wB :=
      add_pos_of_pos_of_nonneg (mul_pos (by nlinarith) hwA_pos) (mul_nonneg hd0 hwB_pos.le)
    exact pos_of_mul_pos_right (hId ▸ hpos) h1d2.le
  have hBB_pos : 0 < Bcoeff a d IB IA := by
    have hsum := A_add_dA_eq a d IB IA
    have hId : (1 - d ^ 2) * Bcoeff a d IB IA = (2 - d ^ 2) * wB + d * wA := by
      rw [← hsum, hAeq, hBeq]; ring
    have hpos : 0 < (2 - d ^ 2) * wB + d * wA :=
      add_pos_of_pos_of_nonneg (mul_pos (by nlinarith) hwB_pos) (mul_nonneg hd0 hwA_pos.le)
    exact pos_of_mul_pos_right (hId ▸ hpos) h1d2.le
  have hAA_y : 0 < Acoeff a d IA + d * y := region1_A_add_pos hd0 hd1 hx hy hA hB hBB_pos hny
  have hBB_x : 0 < Acoeff a d IB + d * x := region1_A_add_pos hd0 hd1 hy hx hB hA hBA_pos hnx
  have hux_pos : 0 < uGen a d IA IB x y := uGen_pos_of_A_B hd0 hd1 hAA_y hBA_pos hnx
  have huy_pos : 0 < uGen a d IB IA y x := uGen_pos_of_A_B hd0 hd1 hBB_x hBB_pos hny
  have hix := uGen_pos_imp hd0 hd1 hx hux_pos
  have hjy := uGen_pos_imp hd0 hd1 hy huy_pos
  have hx_eq := uGen_interior_FOC hd0 hd1 hx hix.2.1 hjy.2.1 hnx
  have hy_eq := uGen_interior_FOC hd0 hd1 hy hjy.2.1 hix.2.1 hny
  have hd1' : 2 * x - d * y - (2 * wA - d * wB) = 0 := by linarith
  have hd2' : 2 * y - d * x - (2 * wB - d * wA) = 0 := by linarith
  have hsysA : (4 - d ^ 2) * (x - wA) = 0 := by
    calc (4 - d ^ 2) * (x - wA) =
        2 * (2 * x - d * y - (2 * wA - d * wB)) + d * (2 * y - d * x - (2 * wB - d * wA)) := by ring
    _ = 0 := by rw [hd1', hd2']; ring
  have hsysB : (4 - d ^ 2) * (y - wB) = 0 := by
    calc (4 - d ^ 2) * (y - wB) =
        2 * (2 * y - d * x - (2 * wB - d * wA)) + d * (2 * x - d * y - (2 * wA - d * wB)) := by ring
    _ = 0 := by rw [hd1', hd2']; ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hsysA).resolve_left h4d2.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp hsysB).resolve_left h4d2.ne')⟩

/-- Helper for Case 6: if `I_i < a/(2(1+d))` and `I_i` fails all 3 branches of `wEC4`, then
`B_i ≤ 0` and `B_j ≤ 0`. -/
lemma dead_region_B_le {a d Ii Ij : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hIi_lt : Ii < a / (2 * (1 + d)))
    (hnot1 : ¬ (Ii < Ibar a d Ij ∧ Ij < Ibar a d Ii))
    (hnot2 : ¬ (Ii < Ibar a d Ij ∧ Ibar a d Ii ≤ Ij ∧ Ij < Ihat a d Ii))
    (hnot3 : ¬ (Ii < Ibar a d Ij ∧ Ihat a d Ii ≤ Ij ∧ 2 * d * Ij < a - 2 * Ii)) :
    Bcoeff a d Ii Ij ≤ 0 ∧ Bcoeff a d Ij Ii ≤ 0 := by
  have h1d : 0 < 1 + d := by linarith
  have h2 : 2 * (1 + d) * Ii < a := by
    have := (lt_div_iff₀ (show 0 < 2 * (1 + d) by linarith)).mp hIi_lt; linarith
  have hBi : Bcoeff a d Ii Ij ≤ 0 := by
    by_cases hlt : Ii < Ibar a d Ij
    · have hge1 : Ibar a d Ii ≤ Ij := by
        by_contra hc; exact hnot1 ⟨hlt, not_le.mp hc⟩
      have hge2 : Ihat a d Ii ≤ Ij := by
        by_contra hc; exact hnot2 ⟨hlt, hge1, not_le.mp hc⟩
      have hge3 : a - 2 * Ii ≤ 2 * d * Ij := by
        by_contra hc; exact hnot3 ⟨hlt, hge2, not_le.mp hc⟩
      unfold Bcoeff; linarith
    · push Not at hlt
      unfold Ibar at hlt
      have h1 : a * (2 + d) / (1 + d) - 2 * d * Ij ≤ 4 * Ii := by linarith
      have h3 : a - 2 * Ii < a * (2 + d) / (1 + d) - 4 * Ii := by
        have : a * (2 + d) / (1 + d) - 4 * Ii - (a - 2 * Ii) =
            (a - 2 * (1 + d) * Ii) / (1 + d) := by field_simp [h1d.ne']; ring
        have : 0 < (a - 2 * (1 + d) * Ii) / (1 + d) := div_pos (by linarith) h1d
        linarith
      unfold Bcoeff; linarith
  have hBj : Bcoeff a d Ij Ii ≤ 0 := by
    unfold Bcoeff at hBi ⊢
    have hdj : 2 * d * Ii < 2 * d * Ij := by linarith
    have hlt_ij : Ii < Ij := by
      by_contra hc; push Not at hc
      have : 2 * d * Ij ≤ 2 * d * Ii := mul_le_mul_of_nonneg_left hc (by linarith)
      linarith
    nlinarith
  exact ⟨hBi, hBj⟩

lemma wEC4_A (a d : ℝ) (I : Product → ℝ) :
    wEC4 a d I .A =
      if I .A < Ibar a d (I .B) ∧ I .B < Ibar a d (I .A) then w2FOC a d (I .A) (I .B)
      else if I .A < Ibar a d (I .B) ∧ Ibar a d (I .A) ≤ I .B ∧ I .B < Ihat a d (I .A) then
        (1 - d) * (2 * (1 + d) * I .B - a) / d
      else if I .A < Ibar a d (I .B) ∧ Ihat a d (I .A) ≤ I .B ∧ 2 * d * I .B < a - 2 * I .A then
        (a - 2 * (I .A + d * I .B)) / 2
      else 0 := rfl

lemma wEC4_B (a d : ℝ) (I : Product → ℝ) :
    wEC4 a d I .B =
      if I .B < Ibar a d (I .A) ∧ I .A < Ibar a d (I .B) then w2FOC a d (I .B) (I .A)
      else if I .B < Ibar a d (I .A) ∧ Ibar a d (I .B) ≤ I .A ∧ I .A < Ihat a d (I .B) then
        (1 - d) * (2 * (1 + d) * I .A - a) / d
      else if I .B < Ibar a d (I .A) ∧ Ihat a d (I .B) ≤ I .A ∧ 2 * d * I .A < a - 2 * I .B then
        (a - 2 * (I .B + d * I .A)) / 2
      else 0 := rfl

end LongShortSI.EC2Aux

theorem solution (a d : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)) (h2b : Stage2bOptimal a d resp2) :
    (Ibar a d (a / (2 * (1 + d))) = a / (2 * (1 + d)) ∧
      Ihat a d (a / (2 * (1 + d))) = a / (2 * (1 + d)) ∧
      2 * d * (a / (2 * (1 + d))) = a - 2 * (a / (2 * (1 + d)))) ∧
    (∀ I, Nonneg I → (∀ i, a / (2 * (1 + d)) ≤ I i) →
      ∀ w2, Nonneg w2 → ∀ i, resp2 I w2 i = 0) ∧
    (∀ I, Nonneg I → (∃ i, I i < a / (2 * (1 + d))) →
      0 ≤ wEC4 a d I .A ∧ 0 ≤ wEC4 a d I .B ∧
      CompetingChains.Cournot.IsPureNash (stage2Payoff resp2 I .A) (stage2Payoff resp2 I .B)
        (wEC4 a d I .A).toNNReal (wEC4 a d I .B).toNNReal ∧
      ∀ xA xB : ℝ≥0,
        CompetingChains.Cournot.IsPureNash (stage2Payoff resp2 I .A) (stage2Payoff resp2 I .B)
          xA xB →
        resp2 I (pair (xA : ℝ) (xB : ℝ)) = resp2 I (pair (wEC4 a d I .A) (wEC4 a d I .B)) ∧
        ∀ i, stage2Payoff resp2 I i xA xB =
          stage2Payoff resp2 I i (wEC4 a d I .A).toNNReal (wEC4 a d I .B).toNNReal) := by
  open LongShortSI.EC2Aux in
  have h1d : (1 : ℝ) + d ≠ 0 := by linarith
  have h2d2 : (2 : ℝ) - d ^ 2 ≠ 0 := by nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Ibar; field_simp; ring
  · unfold Ihat; field_simp; ring
  · field_simp; ring
  · -- Part 2: If I_i ≥ a / (2 * (1 + d)) for both i, resp2 I w2 i = 0
    intro I hI hIge w2 hw2 i
    rw [resp2_eq_q2EC2 ha hd0 hd1 h2b hI hw2]
    have hw2_pair : w2 = pair (w2 .A) (w2 .B) := by funext k; cases k <;> rfl
    rw [hw2_pair]
    have hB : ∀ k, Bcoeff a d (I k) (I k.other) ≤ 0 := by
      intro k
      have hk1 := (div_le_iff₀ (show 0 < 2 * (1 + d) by linarith)).mp (hIge k)
      have hk2 := (div_le_iff₀ (show 0 < 2 * (1 + d) by linarith)).mp (hIge k.other)
      unfold Bcoeff; nlinarith
    cases i
    · rw [q2EC2_A_eq]; exact q2Gen_eq_zero_of_B_le hd0 hd1 (hw2 .A) (hB .A)
    · rw [q2EC2_B_eq]; exact q2Gen_eq_zero_of_B_le hd0 hd1 (hw2 .B) (hB .B)
  · -- Part 3: I_i < a / (2 * (1 + d)) for some i
    intro I hI hEx
    have hNash_iff : ∀ xA xB : ℝ≥0,
        CompetingChains.Cournot.IsPureNash (stage2Payoff resp2 I .A) (stage2Payoff resp2 I .B) xA xB ↔
        (∀ p, 0 ≤ p → uGen a d (I .A) (I .B) p (xB : ℝ) ≤ uGen a d (I .A) (I .B) (xA : ℝ) (xB : ℝ)) ∧
        (∀ q, 0 ≤ q → uGen a d (I .B) (I .A) q (xA : ℝ) ≤ uGen a d (I .B) (I .A) (xB : ℝ) (xA : ℝ)) := by
      intro xA xB
      unfold CompetingChains.Cournot.IsPureNash
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, fun q hq => ?_⟩
        · have := h1 p.toNNReal
          rw [(stage2Payoff_eq_uGen ha hd0 hd1 h2b hI p.toNNReal xB).1,
            (stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA xB).1, Real.coe_toNNReal p hp] at this
          exact this
        · have := h2 q.toNNReal
          rw [(stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA q.toNNReal).2,
            (stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA xB).2, Real.coe_toNNReal q hq] at this
          exact this
      · rintro ⟨h1, h2⟩
        refine ⟨fun yA => ?_, fun yB => ?_⟩
        · rw [(stage2Payoff_eq_uGen ha hd0 hd1 h2b hI yA xB).1,
            (stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA xB).1]
          exact h1 (yA : ℝ) (NNReal.coe_nonneg _)
        · rw [(stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA yB).2,
            (stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA xB).2]
          exact h2 (yB : ℝ) (NNReal.coe_nonneg _)
    have hPack : ∀ wA wB : ℝ,
        wEC4 a d I .A = wA → wEC4 a d I .B = wB →
        0 ≤ wA → 0 ≤ wB →
        (∀ p, 0 ≤ p → uGen a d (I .A) (I .B) p wB ≤ uGen a d (I .A) (I .B) wA wB) →
        (∀ q, 0 ≤ q → uGen a d (I .B) (I .A) q wA ≤ uGen a d (I .B) (I .A) wB wA) →
        (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          (∀ p, 0 ≤ p → uGen a d (I .A) (I .B) p y ≤ uGen a d (I .A) (I .B) x y) →
          (∀ q, 0 ≤ q → uGen a d (I .B) (I .A) q x ≤ uGen a d (I .B) (I .A) y x) →
          q2Gen a d (I .A) (I .B) x y = q2Gen a d (I .A) (I .B) wA wB ∧
          q2Gen a d (I .B) (I .A) y x = q2Gen a d (I .B) (I .A) wB wA ∧
          uGen a d (I .A) (I .B) x y = uGen a d (I .A) (I .B) wA wB ∧
          uGen a d (I .B) (I .A) y x = uGen a d (I .B) (I .A) wB wA) →
        0 ≤ wEC4 a d I .A ∧ 0 ≤ wEC4 a d I .B ∧
        CompetingChains.Cournot.IsPureNash (stage2Payoff resp2 I .A) (stage2Payoff resp2 I .B)
          (wEC4 a d I .A).toNNReal (wEC4 a d I .B).toNNReal ∧
        ∀ xA xB : ℝ≥0,
          CompetingChains.Cournot.IsPureNash (stage2Payoff resp2 I .A) (stage2Payoff resp2 I .B)
            xA xB →
          resp2 I (pair (xA : ℝ) (xB : ℝ)) = resp2 I (pair (wEC4 a d I .A) (wEC4 a d I .B)) ∧
          ∀ i, stage2Payoff resp2 I i xA xB =
            stage2Payoff resp2 I i (wEC4 a d I .A).toNNReal (wEC4 a d I .B).toNNReal := by
      intro wA wB hEA hEB hwA hwB hNA hNB hUniq
      rw [hEA, hEB]
      refine ⟨hwA, hwB, ?_, ?_⟩
      · rw [hNash_iff, Real.coe_toNNReal wA hwA, Real.coe_toNNReal wB hwB]
        exact ⟨hNA, hNB⟩
      · intro xA xB hN
        rw [hNash_iff] at hN
        have hu := hUniq (xA : ℝ) (xB : ℝ) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hN.1 hN.2
        refine ⟨?_, ?_⟩
        · rw [resp2_eq_q2EC2 ha hd0 hd1 h2b hI (nonneg_pair (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)),
            resp2_eq_q2EC2 ha hd0 hd1 h2b hI (nonneg_pair hwA hwB)]
          funext i; cases i
          · rw [q2EC2_A_eq, q2EC2_A_eq]; exact hu.1
          · rw [q2EC2_B_eq, q2EC2_B_eq]; exact hu.2.1
        · intro i; cases i
          · rw [(stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA xB).1,
              (stage2Payoff_eq_uGen ha hd0 hd1 h2b hI wA.toNNReal wB.toNNReal).1,
              Real.coe_toNNReal wA hwA, Real.coe_toNNReal wB hwB]
            exact hu.2.2.1
          · rw [(stage2Payoff_eq_uGen ha hd0 hd1 h2b hI xA xB).2,
              (stage2Payoff_eq_uGen ha hd0 hd1 h2b hI wA.toNNReal wB.toNNReal).2,
              Real.coe_toNNReal wA hwA, Real.coe_toNNReal wB hwB]
            exact hu.2.2.2
    -- Split into the 6 exhaustive regions
    by_cases hR1 : I .A < Ibar a d (I .B) ∧ I .B < Ibar a d (I .A)
    · have h1 := region1_nash_and_unique hd0 hd1 hR1.1 hR1.2
      have hEA : wEC4 a d I .A = w2FOC a d (I .A) (I .B) := by
        rw [wEC4_A, if_pos hR1]
      have hEB : wEC4 a d I .B = w2FOC a d (I .B) (I .A) := by
        rw [wEC4_B, if_pos ⟨hR1.2, hR1.1⟩]
      exact hPack _ _ hEA hEB h1.1.le h1.2.1.le h1.2.2.1 h1.2.2.2.1 fun x y hx hy hnx hny => by
        obtain ⟨rfl, rfl⟩ := h1.2.2.2.2 x y hx hy hnx hny
        exact ⟨rfl, rfl, rfl, rfl⟩
    · by_cases hR2A : I .A < Ibar a d (I .B) ∧ Ibar a d (I .A) ≤ I .B ∧ I .B < Ihat a d (I .A)
      · have h2 := region2_nash_and_unique hd0 hd1 hR2A.1 hR2A.2.1 hR2A.2.2
        have hEA : wEC4 a d I .A = (1 - d) * (2 * (1 + d) * I .B - a) / d := by
          rw [wEC4_A, if_neg hR1, if_pos hR2A]
        have hEB : wEC4 a d I .B = 0 := by
          rw [wEC4_B]
          have hnb : ¬ (I .B < Ibar a d (I .A)) := not_lt.mpr hR2A.2.1
          rw [if_neg (fun h => hnb h.1), if_neg (fun h => hnb h.1), if_neg (fun h => hnb h.1)]
        exact hPack _ _ hEA hEB h2.2.1.le le_rfl h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
      · by_cases hR3A : I .A < Ibar a d (I .B) ∧ Ihat a d (I .A) ≤ I .B ∧
            2 * d * I .B < a - 2 * I .A
        · have h3 := region3_nash_and_unique hd0 hd1 hR3A.2.1 hR3A.2.2
          have hEA : wEC4 a d I .A = (a - 2 * (I .A + d * I .B)) / 2 := by
            rw [wEC4_A, if_neg hR1, if_neg hR2A, if_pos hR3A]
          have hEB : wEC4 a d I .B = 0 := by
            rw [wEC4_B]
            have hnb : ¬ (I .B < Ibar a d (I .A)) := not_lt.mpr h3.1
            rw [if_neg (fun h => hnb h.1), if_neg (fun h => hnb h.1), if_neg (fun h => hnb h.1)]
          exact hPack _ _ hEA hEB h3.2.1.le le_rfl h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2
        · by_cases hR2B : I .B < Ibar a d (I .A) ∧ Ibar a d (I .B) ≤ I .A ∧ I .A < Ihat a d (I .B)
          · have h2 := region2_nash_and_unique hd0 hd1 hR2B.1 hR2B.2.1 hR2B.2.2
            have hEB : wEC4 a d I .B = (1 - d) * (2 * (1 + d) * I .A - a) / d := by
              rw [wEC4_B, if_neg (fun h => hR1 ⟨h.2, h.1⟩), if_pos hR2B]
            have hEA : wEC4 a d I .A = 0 := by
              rw [wEC4_A]
              have hna : ¬ (I .A < Ibar a d (I .B)) := not_lt.mpr hR2B.2.1
              rw [if_neg (fun h => hna h.1), if_neg (fun h => hna h.1), if_neg (fun h => hna h.1)]
            exact hPack _ _ hEA hEB le_rfl h2.2.1.le h2.2.2.2.1 h2.2.2.1 fun x y hx hy hnx hny => by
              have hu := h2.2.2.2.2 y x hy hx hny hnx
              exact ⟨hu.2.1, hu.1, hu.2.2.2, hu.2.2.1⟩
          · by_cases hR3B : I .B < Ibar a d (I .A) ∧ Ihat a d (I .B) ≤ I .A ∧
                2 * d * I .A < a - 2 * I .B
            · have h3 := region3_nash_and_unique hd0 hd1 hR3B.2.1 hR3B.2.2
              have hEB : wEC4 a d I .B = (a - 2 * (I .B + d * I .A)) / 2 := by
                rw [wEC4_B, if_neg (fun h => hR1 ⟨h.2, h.1⟩), if_neg hR2B, if_pos hR3B]
              have hEA : wEC4 a d I .A = 0 := by
                rw [wEC4_A]
                have hna : ¬ (I .A < Ibar a d (I .B)) := not_lt.mpr h3.1
                rw [if_neg (fun h => hna h.1), if_neg (fun h => hna h.1), if_neg (fun h => hna h.1)]
              exact hPack _ _ hEA hEB le_rfl h3.2.1.le h3.2.2.2.1 h3.2.2.1 fun x y hx hy hnx hny => by
                have hu := h3.2.2.2.2 y x hy hx hny hnx
                exact ⟨hu.2.1, hu.1, hu.2.2.2, hu.2.2.1⟩
            · have hB_both : Bcoeff a d (I .A) (I .B) ≤ 0 ∧ Bcoeff a d (I .B) (I .A) ≤ 0 := by
                rcases hEx with ⟨k, hk⟩
                cases k
                · exact dead_region_B_le hd0 hd1 hk hR1 hR2A hR3A
                · have := dead_region_B_le hd0 hd1 hk (fun h => hR1 ⟨h.2, h.1⟩) hR2B hR3B
                  exact ⟨this.2, this.1⟩
              have hEA : wEC4 a d I .A = 0 := by
                rw [wEC4_A, if_neg hR1, if_neg hR2A, if_neg hR3A]
              have hEB : wEC4 a d I .B = 0 := by
                rw [wEC4_B, if_neg (fun h => hR1 ⟨h.2, h.1⟩), if_neg hR2B, if_neg hR3B]
              exact hPack 0 0 hEA hEB le_rfl le_rfl
                (fun p hp => by
                  simp only [uGen, q2Gen_eq_zero_of_B_le hd0 hd1 hp hB_both.1,
                    q2Gen_eq_zero_of_B_le hd0 hd1 le_rfl hB_both.1, mul_zero, le_rfl])
                (fun q hq => by
                  simp only [uGen, q2Gen_eq_zero_of_B_le hd0 hd1 hq hB_both.2,
                    q2Gen_eq_zero_of_B_le hd0 hd1 le_rfl hB_both.2, mul_zero, le_rfl])
                (fun x y hx hy _ _ => by
                  have hqA := q2Gen_eq_zero_of_B_le (w := y) hd0 hd1 hx hB_both.1
                  have hqB := q2Gen_eq_zero_of_B_le (w := x) hd0 hd1 hy hB_both.2
                  have hqA0 := q2Gen_eq_zero_of_B_le (w := 0) hd0 hd1 le_rfl hB_both.1
                  have hqB0 := q2Gen_eq_zero_of_B_le (w := 0) hd0 hd1 le_rfl hB_both.2
                  refine ⟨by rw [hqA, hqA0], by rw [hqB, hqB0],
                    by simp [uGen, hqA, hqA0], by simp [uGen, hqB, hqB0]⟩)
