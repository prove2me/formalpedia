-- Prove2me | solution 1 for StaticProphetSec.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T19:14:05.294008+00:00
-- url     : https://prove2.me/submissions/5e699bc4-f5b2-47f1-9293-001c13c79c33

import Mathlib
import Definitions.hex_9e.hex_d9.Def_StaticProphetSec_suboptimal37

open StaticProphetSec

private lemma feasible37_symm {A0 A1 A2 φ p1 p2 : ℝ}
    (h : feasible37 A0 A1 A2 φ p1 p2) : feasible37 A0 A1 A2 φ p2 p1 := by
  rcases h with ⟨heq, h10, h11, h20, h21⟩
  exact ⟨by linarith [mul_comm p1 p2], h20, h21, h10, h11⟩

private lemma objective37_symm (B0 B1 B2 p1 p2 : ℝ) :
    objective37 B0 B1 B2 p1 p2 = objective37 B0 B1 B2 p2 p1 := by
  unfold objective37; ring

private lemma suboptimal37_symm {A0 A1 A2 B0 B1 B2 φ p1 p2 : ℝ}
    (h : suboptimal37 A0 A1 A2 B0 B1 B2 φ p2 p1) :
    suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2 := by
  rcases h with ⟨a, b, hf, hlt⟩
  exact ⟨a, b, hf, by rw [objective37_symm B0 B1 B2 p1 p2]; exact hlt⟩

private lemma lemma_12_part2 (A0 A1 A2 B0 B1 B2 φ : ℝ)
    (hA2 : A2 = 0) (_hA1 : A1 ≠ 0) (hB2 : B2 < 0)
    (p1 p2 : ℝ) (hf : feasible37 A0 A1 A2 φ p1 p2) (hne : p1 ≠ p2) :
    suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2 := by
  rcases hf with ⟨heq, h10, h11, h20, h21⟩
  refine ⟨(p1 + p2) / 2, (p1 + p2) / 2, ?_, ?_⟩
  · refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
    rw [hA2] at heq ⊢
    linarith
  · unfold objective37
    have hsq : 0 < (p1 - p2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith

private lemma lemma_12_part3 (A0 A1 A2 B0 B1 B2 φ : ℝ)
    (hA2 : A2 ≠ 0) (hR : A1 / A2 ≤ -1) (hC1 : B1 - B2 * A1 / A2 < 0)
    (p1 p2 : ℝ) (hf : feasible37 A0 A1 A2 φ p1 p2) (hne : p1 ≠ p2) :
    suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2 := by
  rcases hf with ⟨heq, h10, h11, h20, h21⟩
  set r : ℝ := A1 / A2
  have hA1 : A1 = r * A2 := by
    dsimp [r]; field_simp [hA2]
  set q1 : ℝ := p1 + r
  set q2 : ℝ := p2 + r
  have hq1_le : q1 ≤ 0 := by dsimp [q1]; linarith
  have hq2_le : q2 ≤ 0 := by dsimp [q2]; linarith
  have hq_prod_nn : 0 ≤ q1 * q2 := mul_nonneg_of_nonpos_of_nonpos hq1_le hq2_le
  set s : ℝ := Real.sqrt (q1 * q2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = q1 * q2 := Real.sq_sqrt hq_prod_nn
  have hlo1 : -(r + 1) ≤ -q1 := by dsimp [q1]; linarith
  have hlo2 : -(r + 1) ≤ -q2 := by dsimp [q2]; linarith
  have hhi1 : -q1 ≤ -r := by dsimp [q1]; linarith
  have hhi2 : -q2 ≤ -r := by dsimp [q2]; linarith
  have hr1_nn : 0 ≤ -(r + 1) := by linarith
  have hr_nn : 0 ≤ -r := by linarith
  have hs_lo : -(r + 1) ≤ s := by
    have h1 : (-(r + 1)) ^ 2 ≤ (-q1) * (-q2) := by nlinarith
    have h2 : (-(r + 1)) ^ 2 ≤ s ^ 2 := by linarith
    nlinarith
  have hs_hi : s ≤ -r := by
    have h1 : (-q1) * (-q2) ≤ (-r) ^ 2 := by nlinarith
    have h2 : s ^ 2 ≤ (-r) ^ 2 := by linarith
    nlinarith
  refine ⟨-s - r, -s - r, ?_, ?_⟩
  · refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
    have hkey : (-s - r + r) * (-s - r + r) = q1 * q2 := by
      have : (-s - r + r) * (-s - r + r) = s ^ 2 := by ring
      rw [this, hs_sq]
    have hdiff :
        (A0 + A1 * (-s - r + (-s - r)) + A2 * ((-s - r) * (-s - r))) -
          (A0 + A1 * (p1 + p2) + A2 * (p1 * p2)) =
        A2 * (((-s - r + r) * (-s - r + r)) - q1 * q2) := by
      rw [hA1]; dsimp [q1, q2]; ring
    rw [hkey, sub_self, mul_zero] at hdiff
    linarith
  · have hqne : q1 ≠ q2 := by
      intro h; exact hne (by dsimp [q1, q2] at h; linarith)
    have hsum_gt : (-s) + (-s) > q1 + q2 := by
      have hsq_pos : 0 < (Real.sqrt (-q1) - Real.sqrt (-q2)) ^ 2 := by
        apply sq_pos_of_ne_zero
        intro h
        have h1 : Real.sqrt (-q1) = Real.sqrt (-q2) := sub_eq_zero.mp h
        have h2 : -q1 = -q2 := by
          have := congrArg (fun x => x ^ 2) h1
          simpa [Real.sq_sqrt (show 0 ≤ -q1 by linarith),
                 Real.sq_sqrt (show 0 ≤ -q2 by linarith)] using this
        exact hqne (by linarith)
      have hprod_sqrt : Real.sqrt (-q1) * Real.sqrt (-q2) = s := by
        rw [← Real.sqrt_mul (by linarith)]
        congr 1; ring
      have hsq1 : Real.sqrt (-q1) ^ 2 = -q1 := Real.sq_sqrt (by linarith)
      have hsq2 : Real.sqrt (-q2) ^ 2 = -q2 := Real.sq_sqrt (by linarith)
      nlinarith
    have hC1' : B1 - B2 * r < 0 := by
      simpa [r, mul_div_assoc] using hC1
    have hobj_diff :
        objective37 B0 B1 B2 (-s - r) (-s - r) - objective37 B0 B1 B2 p1 p2 =
        (B1 - B2 * r) * ((-s + -s) - (q1 + q2)) := by
      unfold objective37
      have hprod : (-s - r) * (-s - r) - p1 * p2 = -r * ((-s + -s) - (q1 + q2)) := by
        have : s ^ 2 = (p1 + r) * (p2 + r) := hs_sq
        dsimp [q1, q2]
        nlinarith
      dsimp [q1, q2] at hprod ⊢
      linear_combination B2 * hprod
    nlinarith

private lemma lemma_12_part1 (A0 A1 A2 B0 B1 B2 φ : ℝ)
    (p1 p2 : ℝ) (hf : feasible37 A0 A1 A2 φ p1 p2)
    (hp10 : 0 < p1) (hp11 : p1 < 1) (hp20 : 0 < p2) (hp21 : p2 < 1) (hne : p1 ≠ p2)
    (hnc : ¬ ∀ a1 a2 b1 b2 : ℝ, feasible37 A0 A1 A2 φ a1 a2 → feasible37 A0 A1 A2 φ b1 b2 →
        objective37 B0 B1 B2 a1 a2 = objective37 B0 B1 B2 b1 b2) :
    suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2 := by
  rcases hf with ⟨heq, h10, h11, h20, h21⟩
  by_cases hA2 : A2 = 0
  · by_cases hA1 : A1 = 0
    · -- Case 1a: A2 = 0, A1 = 0
      have hgrad : B1 + B2 * p2 ≠ 0 ∨ B1 + B2 * p1 ≠ 0 := by
        by_contra h
        push Not at h
        have hB2 : B2 = 0 := by
          have : B2 * (p2 - p1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · exact h0
          · exact absurd (sub_eq_zero.mp h0).symm hne
        have hB1 : B1 = 0 := by rw [hB2] at h; linarith
        apply hnc
        intro a1 a2 b1 b2 _ _
        unfold objective37; rw [hB1, hB2]; ring
      have move_first : ∀ x1 x2 : ℝ, feasible37 A0 A1 A2 φ x1 x2 →
          0 < x1 → x1 < 1 → B1 + B2 * x2 ≠ 0 →
          suboptimal37 A0 A1 A2 B0 B1 B2 φ x1 x2 := by
        intro x1 x2 hfx hx10 hx11 hg
        set ε : ℝ := min x1 (1 - x1) / 2
        have hε : 0 < ε := by dsimp [ε]; positivity
        have hε1 : ε ≤ x1 := by
          have : min x1 (1 - x1) ≤ x1 := min_le_left _ _
          dsimp [ε]; linarith
        have hε2 : ε ≤ 1 - x1 := by
          have : min x1 (1 - x1) ≤ 1 - x1 := min_le_right _ _
          dsimp [ε]; linarith
        rcases lt_or_gt_of_ne hg with hlt | hgt
        · refine ⟨x1 + ε, x2, ?_, ?_⟩
          · refine ⟨?_, by linarith, by linarith, hfx.2.2.2.1, hfx.2.2.2.2⟩
            rw [hA1, hA2] at heq ⊢; linarith
          · unfold objective37; nlinarith
        · refine ⟨x1 - ε, x2, ?_, ?_⟩
          · refine ⟨?_, by linarith, by linarith, hfx.2.2.2.1, hfx.2.2.2.2⟩
            rw [hA1, hA2] at heq ⊢; linarith
          · unfold objective37; nlinarith
      rcases hgrad with hg1 | hg2
      · exact move_first p1 p2 ⟨heq, h10, h11, h20, h21⟩ hp10 hp11 hg1
      · exact suboptimal37_symm
          (move_first p2 p1 (feasible37_symm ⟨heq, h10, h11, h20, h21⟩) hp20 hp21 hg2)
    · -- Case 1b: A2 = 0, A1 ≠ 0
      rcases lt_trichotomy B2 0 with hB2 | hB2 | hB2
      · exact lemma_12_part2 A0 A1 A2 B0 B1 B2 φ hA2 hA1 hB2 p1 p2
          ⟨heq, h10, h11, h20, h21⟩ hne
      · exfalso; apply hnc
        intro a1 a2 b1 b2 ha hb
        have hsa : a1 + a2 = (φ - A0) / A1 := by
          have := ha.1; rw [hA2] at this
          field_simp [hA1]; linarith
        have hsb : b1 + b2 = (φ - A0) / A1 := by
          have := hb.1; rw [hA2] at this
          field_simp [hA1]; linarith
        unfold objective37; rw [hB2, hsa, hsb]; ring
      · -- B2 > 0: push p1, p2 apart
        set ε : ℝ := min (min p1 (1 - p1)) (min p2 (1 - p2)) / 2
        have hε : 0 < ε := by
          dsimp [ε]
          have : 0 < min (min p1 (1 - p1)) (min p2 (1 - p2)) :=
            lt_min (lt_min hp10 (by linarith)) (lt_min hp20 (by linarith))
          linarith
        have hεp1 : ε ≤ p1 := by
          have : min (min p1 (1 - p1)) (min p2 (1 - p2)) ≤ p1 :=
            (min_le_left _ _).trans (min_le_left _ _)
          dsimp [ε]; linarith
        have hε1p1 : ε ≤ 1 - p1 := by
          have : min (min p1 (1 - p1)) (min p2 (1 - p2)) ≤ 1 - p1 :=
            (min_le_left _ _).trans (min_le_right _ _)
          dsimp [ε]; linarith
        have hεp2 : ε ≤ p2 := by
          have : min (min p1 (1 - p1)) (min p2 (1 - p2)) ≤ p2 :=
            (min_le_right _ _).trans (min_le_left _ _)
          dsimp [ε]; linarith
        have hε1p2 : ε ≤ 1 - p2 := by
          have : min (min p1 (1 - p1)) (min p2 (1 - p2)) ≤ 1 - p2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          dsimp [ε]; linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨p1 - ε, p2 + ε, ?_, ?_⟩
          · refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
            rw [hA2] at heq ⊢; linarith
          · unfold objective37
            have hprod : (p1 - ε) * (p2 + ε) < p1 * p2 := by nlinarith
            have hbm : B2 * ((p1 - ε) * (p2 + ε)) < B2 * (p1 * p2) :=
              mul_lt_mul_of_pos_left hprod hB2
            linarith
        · refine ⟨p1 + ε, p2 - ε, ?_, ?_⟩
          · refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
            rw [hA2] at heq ⊢; linarith
          · unfold objective37
            have hprod : (p1 + ε) * (p2 - ε) < p1 * p2 := by nlinarith
            have hbm : B2 * ((p1 + ε) * (p2 - ε)) < B2 * (p1 * p2) :=
              mul_lt_mul_of_pos_left hprod hB2
            linarith
  · -- Case 2: A2 ≠ 0
    set r : ℝ := A1 / A2
    have hA1 : A1 = r * A2 := by dsimp [r]; field_simp [hA2]
    set q1 : ℝ := p1 + r
    set q2 : ℝ := p2 + r
    set γ : ℝ := q1 * q2
    set C1 : ℝ := B1 - B2 * r
    have hfeas_iff : ∀ a1 a2 : ℝ,
        A0 + A1 * (a1 + a2) + A2 * (a1 * a2) = φ ↔ (a1 + r) * (a2 + r) = γ := by
      intro a1 a2
      have hdiff :
          (A0 + A1 * (a1 + a2) + A2 * (a1 * a2)) - (A0 + A1 * (p1 + p2) + A2 * (p1 * p2)) =
          A2 * ((a1 + r) * (a2 + r) - γ) := by
        rw [hA1]; dsimp [γ, q1, q2]; ring
      constructor
      · intro h
        have h0 : A2 * ((a1 + r) * (a2 + r) - γ) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with hA | hq
        · exact absurd hA hA2
        · linarith
      · intro h; rw [h, sub_self, mul_zero] at hdiff; linarith
    have hobj_diff : ∀ a1 a2 b1 b2 : ℝ,
        (a1 + r) * (a2 + r) = γ → (b1 + r) * (b2 + r) = γ →
        objective37 B0 B1 B2 a1 a2 - objective37 B0 B1 B2 b1 b2 =
        C1 * ((a1 + a2) - (b1 + b2)) := by
      intro a1 a2 b1 b2 ha hb
      unfold objective37
      have hprod : a1 * a2 - b1 * b2 = -r * ((a1 + a2) - (b1 + b2)) := by
        linear_combination ha - hb
      dsimp [C1]; linear_combination B2 * hprod
    have hC1 : C1 ≠ 0 := by
      intro h0
      apply hnc
      intro a1 a2 b1 b2 ha hb
      have h1 := (hfeas_iff a1 a2).mp ha.1
      have h2 := (hfeas_iff b1 b2).mp hb.1
      have hd := hobj_diff a1 a2 b1 b2 h1 h2
      rw [h0, zero_mul] at hd
      linarith
    by_cases hγ : γ = 0
    · -- Case 2a: γ = 0
      have hqzero : q1 = 0 ∨ q2 = 0 := mul_eq_zero.mp hγ
      have move_second : ∀ x1 x2 : ℝ, feasible37 A0 A1 A2 φ x1 x2 →
          x1 + r = 0 → 0 < x2 → x2 < 1 →
          suboptimal37 A0 A1 A2 B0 B1 B2 φ x1 x2 := by
        intro x1 x2 hfx hx1r hx20 hx21
        set ε : ℝ := min x2 (1 - x2) / 2
        have hε : 0 < ε := by dsimp [ε]; positivity
        have hε1 : ε ≤ x2 := by
          have := min_le_left x2 (1 - x2); dsimp [ε]; linarith
        have hε2 : ε ≤ 1 - x2 := by
          have := min_le_right x2 (1 - x2); dsimp [ε]; linarith
        have hxprod : (x1 + r) * (x2 + r) = γ := (hfeas_iff x1 x2).mp hfx.1
        rcases lt_or_gt_of_ne hC1 with hlt | hgt
        · refine ⟨x1, x2 + ε, ?_, ?_⟩
          · refine ⟨(hfeas_iff x1 (x2 + ε)).mpr ?_, hfx.2.1, hfx.2.2.1, by linarith, by linarith⟩
            rw [hx1r, zero_mul, hγ]
          · have hd := hobj_diff x1 (x2 + ε) x1 x2 (by rw [hx1r, zero_mul, hγ]) hxprod
            nlinarith
        · refine ⟨x1, x2 - ε, ?_, ?_⟩
          · refine ⟨(hfeas_iff x1 (x2 - ε)).mpr ?_, hfx.2.1, hfx.2.2.1, by linarith, by linarith⟩
            rw [hx1r, zero_mul, hγ]
          · have hd := hobj_diff x1 (x2 - ε) x1 x2 (by rw [hx1r, zero_mul, hγ]) hxprod
            nlinarith
      rcases hqzero with hq1 | hq2
      · exact move_second p1 p2 ⟨heq, h10, h11, h20, h21⟩ hq1 hp20 hp21
      · exact suboptimal37_symm
          (move_second p2 p1 (feasible37_symm ⟨heq, h10, h11, h20, h21⟩) hq2 hp10 hp11)
    · -- Case 2b: γ ≠ 0
      have hq1_ne : q1 ≠ 0 := left_ne_zero_of_mul hγ
      have hq2_ne : q2 ≠ 0 := right_ne_zero_of_mul hγ
      have hq_ne : q1 ≠ q2 := fun h => hne (by dsimp [q1, q2] at h; linarith)
      set m : ℝ := min (min p1 (1 - p1)) (min p2 (1 - p2))
      have hm : 0 < m :=
        lt_min (lt_min hp10 (by linarith)) (lt_min hp20 (by linarith))
      set M : ℝ := max (|q1|) (|q2|) + 1
      have hM : 0 < M := by dsimp [M]; positivity
      have hq1_le : |q1| ≤ M := by
        dsimp [M]; linarith [le_max_left (|q1|) (|q2|)]
      have hq2_le : |q2| ≤ M := by
        dsimp [M]; linarith [le_max_right (|q1|) (|q2|)]
      set δ : ℝ := min (1 / 2) (min (m / (4 * M)) (|q1 - q2| / (4 * M)))
      have hδ : 0 < δ := by
        dsimp [δ]
        have hqdiff : 0 < |q1 - q2| := abs_pos.mpr (sub_ne_zero.mpr hq_ne)
        exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_m : δ ≤ m / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_q : δ ≤ |q1 - q2| / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
      have perturb : ∀ ε : ℝ, |ε| = δ →
          feasible37 A0 A1 A2 φ (p1 + q1 * ε) (p2 - q2 * ε / (1 + ε)) ∧
          objective37 B0 B1 B2 (p1 + q1 * ε) (p2 - q2 * ε / (1 + ε)) -
            objective37 B0 B1 B2 p1 p2 =
          C1 * (ε / (1 + ε)) * ((q1 - q2) + q1 * ε) := by
        intro ε hε_abs
        have h1ε : 1 / 2 ≤ 1 + ε := by
          have := (abs_le.mp (le_of_eq hε_abs)).1
          linarith
        have h1ε_ne : 1 + ε ≠ 0 := by linarith
        have hprod : (p1 + q1 * ε + r) * (p2 - q2 * ε / (1 + ε) + r) = γ := by
          have h1 : p1 + q1 * ε + r = q1 * (1 + ε) := by dsimp [q1]; ring
          have h2 : p2 - q2 * ε / (1 + ε) + r = q2 / (1 + ε) := by
            dsimp [q2]; field_simp [h1ε_ne]; ring
          rw [h1, h2]; dsimp [γ]; field_simp [h1ε_ne]
        have hstep1 : |q1 * ε| ≤ m / 4 := by
          rw [abs_mul, hε_abs]
          have : |q1| * δ ≤ M * (m / (4 * M)) :=
            mul_le_mul hq1_le hδ_m (le_of_lt hδ) (le_of_lt hM)
          have hsimp : M * (m / (4 * M)) = m / 4 := by field_simp [ne_of_gt hM]
          linarith
        have hstep2 : |q2 * ε / (1 + ε)| ≤ m / 2 := by
          rw [abs_div, abs_mul, hε_abs, abs_of_pos (by linarith : 0 < 1 + ε)]
          have hnum : |q2| * δ ≤ m / 4 := by
            have : |q2| * δ ≤ M * (m / (4 * M)) :=
              mul_le_mul hq2_le hδ_m (le_of_lt hδ) (le_of_lt hM)
            have hsimp : M * (m / (4 * M)) = m / 4 := by field_simp [ne_of_gt hM]
            linarith
          rw [div_le_iff₀ (by linarith : 0 < 1 + ε)]
          nlinarith
        have hm1 : m ≤ p1 := (min_le_left _ _).trans (min_le_left _ _)
        have hm2 : m ≤ 1 - p1 := (min_le_left _ _).trans (min_le_right _ _)
        have hm3 : m ≤ p2 := (min_le_right _ _).trans (min_le_left _ _)
        have hm4 : m ≤ 1 - p2 := (min_le_right _ _).trans (min_le_right _ _)
        have hab1 := abs_le.mp hstep1
        have hab2 := abs_le.mp hstep2
        refine ⟨⟨(hfeas_iff _ _).mpr hprod, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
        rw [hobj_diff _ _ p1 p2 hprod rfl]
        field_simp [h1ε_ne]
        ring
      have hq1δ : |q1 * δ| < |q1 - q2| := by
        rw [abs_mul, abs_of_pos hδ]
        have h1 : |q1| * δ ≤ M * (|q1 - q2| / (4 * M)) :=
          mul_le_mul hq1_le hδ_q (le_of_lt hδ) (le_of_lt hM)
        have h2 : M * (|q1 - q2| / (4 * M)) = |q1 - q2| / 4 := by
          field_simp [ne_of_gt hM]
        have h3 : 0 < |q1 - q2| := abs_pos.mpr (sub_ne_zero.mpr hq_ne)
        linarith
      by_cases hsign : 0 < C1 * (q1 - q2)
      · -- Choose ε = -δ < 0
        have hp := perturb (-δ) (by rw [abs_neg, abs_of_pos hδ])
        refine ⟨p1 + q1 * (-δ), p2 - q2 * (-δ) / (1 + -δ), hp.1, ?_⟩
        have h1d : 0 < 1 + -δ := by linarith
        have hq1_bound : |q1 * (-δ)| < |q1 - q2| := by simpa [abs_mul] using hq1δ
        have hsame : 0 < C1 * ((q1 - q2) + q1 * (-δ)) := by
          have habs := abs_lt.mp hq1_bound
          rcases lt_or_gt_of_ne (sub_ne_zero.mpr hq_ne) with hlt | hgt
          · have hC1_neg : C1 < 0 := by
              by_contra hge
              have := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) (le_of_lt hlt)
              linarith
            have hsum_neg : (q1 - q2) + q1 * (-δ) < 0 := by
              rw [abs_of_neg hlt] at habs; linarith
            exact mul_pos_of_neg_of_neg hC1_neg hsum_neg
          · have hC1_pos : 0 < C1 := by
              by_contra hle
              have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hgt)
              linarith
            have hsum_pos : 0 < (q1 - q2) + q1 * (-δ) := by
              rw [abs_of_pos hgt] at habs; linarith
            exact mul_pos hC1_pos hsum_pos
        have hneg : (-δ) / (1 + -δ) < 0 := div_neg_of_neg_of_pos (by linarith) h1d
        have hmul : C1 * ((-δ) / (1 + -δ)) * ((q1 - q2) + q1 * (-δ)) < 0 := by
          have : C1 * ((-δ) / (1 + -δ)) * ((q1 - q2) + q1 * (-δ)) =
              ((-δ) / (1 + -δ)) * (C1 * ((q1 - q2) + q1 * (-δ))) := by ring
          rw [this]
          exact mul_neg_of_neg_of_pos hneg hsame
        linarith [hp.2]
      · -- Choose ε = δ > 0
        have hC1q_neg : C1 * (q1 - q2) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hsign) (mul_ne_zero hC1 (sub_ne_zero.mpr hq_ne))
        have hp := perturb δ (abs_of_pos hδ)
        refine ⟨p1 + q1 * δ, p2 - q2 * δ / (1 + δ), hp.1, ?_⟩
        have h1d : 0 < 1 + δ := by linarith
        have hsame : C1 * ((q1 - q2) + q1 * δ) < 0 := by
          have habs := abs_lt.mp hq1δ
          rcases lt_or_gt_of_ne (sub_ne_zero.mpr hq_ne) with hlt | hgt
          · have hC1_pos : 0 < C1 := by
              by_contra hle
              have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hle) (le_of_lt hlt)
              linarith
            have hsum_neg : (q1 - q2) + q1 * δ < 0 := by
              rw [abs_of_neg hlt] at habs; linarith
            exact mul_neg_of_pos_of_neg hC1_pos hsum_neg
          · have hC1_neg : C1 < 0 := by
              by_contra hge
              have := mul_nonneg (not_lt.mp hge) (le_of_lt hgt)
              linarith
            have hsum_pos : 0 < (q1 - q2) + q1 * δ := by
              rw [abs_of_pos hgt] at habs; linarith
            exact mul_neg_of_neg_of_pos hC1_neg hsum_pos
        have hpos : 0 < δ / (1 + δ) := div_pos hδ h1d
        have hmul : C1 * (δ / (1 + δ)) * ((q1 - q2) + q1 * δ) < 0 := by
          have : C1 * (δ / (1 + δ)) * ((q1 - q2) + q1 * δ) =
              (δ / (1 + δ)) * (C1 * ((q1 - q2) + q1 * δ)) := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg hpos hsame
        linarith [hp.2]

theorem solution (A0 A1 A2 B0 B1 B2 φ : ℝ)
    (hfeas : ∃ p1 p2 : ℝ, feasible37 A0 A1 A2 φ p1 p2) :
    (∀ p1 p2 : ℝ, feasible37 A0 A1 A2 φ p1 p2 → 0 < p1 → p1 < 1 → 0 < p2 → p2 < 1 → p1 ≠ p2 →
      (¬ ∀ a1 a2 b1 b2 : ℝ, feasible37 A0 A1 A2 φ a1 a2 → feasible37 A0 A1 A2 φ b1 b2 →
          objective37 B0 B1 B2 a1 a2 = objective37 B0 B1 B2 b1 b2) →
        suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2) ∧
    (A2 = 0 → A1 ≠ 0 → B2 < 0 →
      ∀ p1 p2 : ℝ, feasible37 A0 A1 A2 φ p1 p2 → p1 ≠ p2 →
        suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2) ∧
    (A2 ≠ 0 → A1 / A2 ≤ -1 → B1 - B2 * A1 / A2 < 0 →
      ∀ p1 p2 : ℝ, feasible37 A0 A1 A2 φ p1 p2 → p1 ≠ p2 →
        suboptimal37 A0 A1 A2 B0 B1 B2 φ p1 p2) := by
  have _ := hfeas
  exact ⟨fun p1 p2 hf h10 h11 h20 h21 hne hnc =>
      lemma_12_part1 A0 A1 A2 B0 B1 B2 φ p1 p2 hf h10 h11 h20 h21 hne hnc,
   fun hA2 hA1 hB2 p1 p2 hf hne =>
      lemma_12_part2 A0 A1 A2 B0 B1 B2 φ hA2 hA1 hB2 p1 p2 hf hne,
   fun hA2 hR hC1 p1 p2 hf hne =>
      lemma_12_part3 A0 A1 A2 B0 B1 B2 φ hA2 hR hC1 p1 p2 hf hne⟩
