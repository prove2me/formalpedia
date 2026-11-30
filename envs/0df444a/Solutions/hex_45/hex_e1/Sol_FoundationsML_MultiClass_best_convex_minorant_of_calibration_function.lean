-- Prove2me | solution 1 for FoundationsML.MultiClass.best_convex_minorant_of_calibration_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:16.25715+00:00
-- url     : https://prove2.me/submissions/c45783d1-e716-451e-8829-892a005e4bcc

import Mathlib

theorem solution (H : ℝ → EReal) (hHmono : MonotoneOn H (Set.Ici 0))
    (hH0 : ∀ z, 0 ≤ z → (0 : EReal) ≤ H z) :
    let ζs : ℝ → EReal := fun ε => sSup {y : EReal | ∃ a b : ℝ, 0 ≤ a ∧
      (∀ z, 0 ≤ z → ((a * z + b : ℝ) : EReal) ≤ H z) ∧ y = ((a * ε + b : ℝ) : EReal)}
    (∀ ε, 0 ≤ ε → ζs ε ≤ H ε) ∧ Monotone ζs ∧
    (∀ ζ : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) ζ → (∀ z, 0 ≤ z → ((ζ z : ℝ) : EReal) ≤ H z) →
      ∀ ε, 0 ≤ ε → ((ζ ε : ℝ) : EReal) ≤ ζs ε) ∧
    ((∃ a b : ℝ, 0 < a ∧ ∀ z, 0 ≤ z → ((a * z + b : ℝ) : EReal) ≤ H z) →
      (∀ z, 0 < z → (0 : EReal) < H z) → ∀ ε, 0 < ε → (0 : EReal) < ζs ε) := by
  intro ζs
  have hmem : ∀ a b ε : ℝ, 0 ≤ a → (∀ z, 0 ≤ z → ((a * z + b : ℝ) : EReal) ≤ H z) →
      ((a * ε + b : ℝ) : EReal) ≤ ζs ε := fun a b ε ha hl => le_sSup ⟨a, b, ha, hl, rfl⟩
  refine ⟨fun ε hε => ?_, fun ε ε' hεε' => ?_, fun ζ hconv hζH ε hε => ?_, fun ⟨a, b, ha, hl⟩ hpos ε hε => ?_⟩
  · refine sSup_le ?_
    rintro _ ⟨a, b, ha, hl, rfl⟩
    exact hl ε hε
  · refine sSup_le ?_
    rintro _ ⟨a, b, ha, hl, rfl⟩
    refine le_trans ?_ (hmem a b ε' ha hl)
    exact EReal.coe_le_coe_iff.2 (by nlinarith)
  · -- constant line works whenever ζ ε ≤ H z for all z ≥ 0
    have hconst : (∀ z, 0 ≤ z → ((ζ ε : ℝ) : EReal) ≤ H z) → ((ζ ε : ℝ) : EReal) ≤ ζs ε := by
      intro h
      have := hmem 0 (ζ ε) ε le_rfl (fun z hz => by simpa using h z hz)
      simpa using this
    -- for z ≥ ε, H z ≥ H ε ≥ ζ ε
    have hright : ∀ z, ε ≤ z → ((ζ ε : ℝ) : EReal) ≤ H z := fun z hz =>
      (hζH ε hε).trans (hHmono (Set.mem_Ici.2 hε) (Set.mem_Ici.2 (hε.trans hz)) hz)
    rcases hε.lt_or_eq with hεpos | hε0
    · -- supporting line at ε
      set S : Set ℝ := (fun z => (ζ ε - ζ z) / (ε - z)) '' Set.Ico 0 ε
      have hSne : S.Nonempty := ⟨_, 0, ⟨le_refl 0, hεpos⟩, rfl⟩
      have hSbdd : BddAbove S := by
        refine ⟨(ζ (ε + 1) - ζ ε) / (ε + 1 - ε), ?_⟩
        rintro _ ⟨z, ⟨hz0, hzm⟩, rfl⟩
        exact hconv.slope_mono_adjacent (Set.mem_Ici.2 hz0) (Set.mem_Ici.2 (by linarith)) hzm
          (by linarith)
      set s := sSup S
      have hline : ∀ z, 0 ≤ z → ζ ε + s * (z - ε) ≤ ζ z := by
        intro z hz
        rcases lt_trichotomy z ε with hzm | hzm | hzm
        · have h1 : (ζ ε - ζ z) / (ε - z) ≤ s := le_csSup hSbdd ⟨z, ⟨hz, hzm⟩, rfl⟩
          rw [div_le_iff₀ (by linarith)] at h1
          nlinarith
        · subst hzm; simp
        · have h1 : s ≤ (ζ z - ζ ε) / (z - ε) := by
            refine csSup_le hSne ?_
            rintro _ ⟨y, ⟨hy0, hym⟩, rfl⟩
            exact hconv.slope_mono_adjacent (Set.mem_Ici.2 hy0) (Set.mem_Ici.2 hz) hym hzm
          rw [le_div_iff₀ (by linarith)] at h1
          nlinarith
      rcases le_or_gt 0 s with hs | hs
      · have := hmem s (ζ ε - s * ε) ε hs (fun z hz => by
          refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hζH z hz)
          linarith [hline z hz])
        simpa using this
      · apply hconst
        intro z hz
        rcases le_or_gt ε z with hzε | hzε
        · exact hright z hzε
        · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hζH z hz)
          nlinarith [hline z hz]
    · subst hε0
      exact hconst fun z hz => hright z hz
  · -- positivity
    obtain ⟨x, hx0, hxH⟩ := EReal.lt_iff_exists_real_btwn.1 (hpos (ε / 2) (by linarith))
    have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
    set z1 := |2 * b / a|
    set aε := min (a / 2) (x / (z1 + 1))
    have haε : 0 < aε := lt_min (by linarith) (div_pos hx0' (by positivity))
    have hline : ∀ z, 0 ≤ z → ((aε * z + -(aε * (ε / 2)) : ℝ) : EReal) ≤ H z := by
      intro z hz
      rcases le_or_gt z (ε / 2) with hzs | hzs
      · have h1 : aε * z + -(aε * (ε / 2)) ≤ 0 := by nlinarith
        have h2 : ((aε * z + -(aε * (ε / 2)) : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 h1
        exact h2.trans (by simpa using hH0 z hz)
      · have hHz : (x : EReal) ≤ H z :=
          hxH.le.trans (hHmono (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hz) hzs.le)
        have hlinez := hl z hz
        by_cases hz1 : z < -(2 * b / a)
        · refine le_trans (EReal.coe_le_coe_iff.2 ?_) hHz
          have hzz1 : z ≤ z1 := le_trans hz1.le (neg_le_abs _)
          have haεx : aε ≤ x / (z1 + 1) := min_le_right _ _
          have : aε * z ≤ x / (z1 + 1) * z1 := by
            calc aε * z ≤ aε * z1 := mul_le_mul_of_nonneg_left hzz1 haε.le
              _ ≤ x / (z1 + 1) * z1 := mul_le_mul_of_nonneg_right haεx (abs_nonneg _)
          have h2 : x / (z1 + 1) * z1 ≤ x := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg (2 * b / a)]
          nlinarith
        · push Not at hz1
          refine le_trans (EReal.coe_le_coe_iff.2 ?_) hlinez
          have haεa : aε ≤ a / 2 := min_le_left _ _
          have h1 : -(2 * b / a) * a = -(2 * b) := by field_simp
          have h3 : a / 2 * z + b ≥ 0 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right haεa hz]
    have := hmem aε (-(aε * (ε / 2))) ε haε.le hline
    refine lt_of_lt_of_le ?_ this
    exact EReal.coe_pos.2 (by nlinarith)
