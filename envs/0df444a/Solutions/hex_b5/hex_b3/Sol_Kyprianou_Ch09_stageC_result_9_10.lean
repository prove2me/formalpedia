-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T22:25:30.659166+00:00
-- url     : https://prove2.me/submissions/9d0d23b7-dfbc-4ecd-b4ca-0c4eef58e18f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_9e.hex_45.Thm_Kyprianou_Ch09_stageC_result_9_10_monic
import Theorems.hex_d6.hex_16.Thm_Kyprianou_Ch09_stageC_result_9_10_evalZero
import Theorems.hex_44.hex_30.Thm_Kyprianou_Ch09_stageC_result_9_10_noReturn
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ∃ z : ℝ, 0 ≤ z ∧ (Q n).eval z = 0 ∧
        (∀ x : ℝ, 0 ≤ x → (Q n).eval x = 0 → x ≤ z) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ z → (Q n).eval x ≤ 0) ∧
        (∀ x : ℝ, z < x → 0 < (Q n).eval x) ∧
        MonotoneOn (fun x : ℝ => (Q n).eval x) (Set.Ici z) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨hmonic, _hdeg, htend⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_monic n Q hQ.1 hQ.2.1 hn
  have h0 : (Q n).eval 0 ≤ 0 :=
    Kyprianou.Ch09.stageC_result_9_10_evalZero P ν F X e jumpMeasure q n Q
      hX hJump hn hq hmoment hExp hQ
  have hnr : ∀ x : ℝ, 0 ≤ x → 0 < (Q n).eval x →
      ∀ y : ℝ, x ≤ y → (Q n).eval x ≤ (Q n).eval y :=
    Kyprianou.Ch09.stageC_result_9_10_noReturn P ν F X e jumpMeasure q n Q
      hX hJump hn hq hmoment hExp hQ
  have hpne : (Q n) ≠ 0 := hmonic.ne_zero
  have hcont : Continuous fun x : ℝ => (Q n).eval x := (Q n).continuous
  have hbig : ∀ a : ℝ, ∃ X₀ : ℝ, a ≤ X₀ ∧ 0 < (Q n).eval X₀ := by
    intro a
    have h := htend.eventually (eventually_gt_atTop (0 : ℝ))
    rw [Filter.eventually_atTop] at h
    obtain ⟨b, hb⟩ := h
    exact ⟨max (max a b) 0, le_trans (le_max_left a b) (le_max_left _ _),
      hb _ (le_trans (le_max_right a b) (le_max_left _ _))⟩
  obtain ⟨X₀, _hX₀a, hX₀pos⟩ := hbig 0
  have hroot : ∃ r : ℝ, 0 ≤ r ∧ (Q n).eval r = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc ((Q n).eval 0) ((Q n).eval X₀) :=
      ⟨h0, le_of_lt hX₀pos⟩
    obtain ⟨r, hr, hrr⟩ :=
      intermediate_value_Icc _hX₀a hcont.continuousOn hmem
    exact ⟨r, hr.1, hrr⟩
  -- The finite set of nonnegative roots, and its maximum.
  set S := (Q n).roots.toFinset.filter (fun x : ℝ => 0 ≤ x) with hS
  have hSne : S.Nonempty := by
    obtain ⟨r, hr0, hrr⟩ := hroot
    exact ⟨r, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hrr), hr0⟩⟩
  obtain ⟨z, hzS, hzmax⟩ := Finset.exists_max_image S id hSne
  have hzmem : z ∈ (Q n).roots ∧ 0 ≤ z := by
    have h := Finset.mem_filter.mp hzS
    exact ⟨Multiset.mem_toFinset.mp h.1, h.2⟩
  have hz0 : 0 ≤ z := hzmem.2
  have hzeval : (Q n).eval z = 0 := (Polynomial.mem_roots hpne).mp hzmem.1
  have hmax : ∀ x : ℝ, 0 ≤ x → (Q n).eval x = 0 → x ≤ z := by
    intro x hx0 hxe
    have hxS : x ∈ S := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hxe), hx0⟩
    exact hzmax x hxS
  have hsign : ∀ x : ℝ, 0 ≤ x → x ≤ z → (Q n).eval x ≤ 0 := by
    intro x hx0 hxz
    by_contra h
    push_neg at h
    have hle := hnr x hx0 h z hxz
    rw [hzeval] at hle
    linarith
  have hpos : ∀ x : ℝ, z < x → 0 < (Q n).eval x := by
    intro x hzx
    by_cases hxe : (Q n).eval x = 0
    · exact absurd (hmax x (le_trans hz0 (le_of_lt hzx)) hxe) (not_le_of_gt hzx)
    · rcases lt_or_gt_of_ne hxe with hneg | hpos
      · obtain ⟨X₁, hX₁x, hX₁pos⟩ := hbig x
        have hmem : (0 : ℝ) ∈ Set.Icc ((Q n).eval x) ((Q n).eval X₁) :=
          ⟨le_of_lt hneg, le_of_lt hX₁pos⟩
        obtain ⟨w, hw, hwe⟩ :=
          intermediate_value_Icc hX₁x hcont.continuousOn hmem
        have hwz : w ≤ z := hmax w (le_trans (le_trans hz0 (le_of_lt hzx)) hw.1) hwe
        exact absurd hwz (not_le_of_gt (lt_of_lt_of_le hzx hw.1))
      · exact hpos
  have hmono : MonotoneOn (fun x : ℝ => (Q n).eval x) (Set.Ici z) := by
    intro a ha b hb hab
    show (Q n).eval a ≤ (Q n).eval b
    simp only [Set.mem_Ici] at ha hb
    rcases eq_or_lt_of_le ha with haz | haz
    · have hea : (Q n).eval a = 0 := by rw [← haz]; exact hzeval
      have heb : 0 ≤ (Q n).eval b := by
        rcases eq_or_lt_of_le hb with hzb | hzb
        · have : (Q n).eval b = 0 := by rw [← hzb]; exact hzeval
          exact le_of_eq this.symm
        · exact le_of_lt (hpos b hzb)
      rw [hea]; exact heb
    · exact hnr a (le_trans hz0 (le_of_lt haz)) (hpos a haz) b hab
  exact ⟨z, hz0, hzeval, hmax, hsign, hpos, hmono⟩
