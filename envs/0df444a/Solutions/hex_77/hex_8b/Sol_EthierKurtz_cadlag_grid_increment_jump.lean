-- Prove2me | solution 1 for EthierKurtz.cadlag_grid_increment_jump
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:42.831137+00:00
-- url     : https://prove2.me/submissions/8b023802-3462-45f3-b89c-b316040abdfc

import Mathlib

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.GJ

/-- if increments over shrinking intervals stay `≥ ε`, a càdlàg function has a jump `≥ ε` -/
lemma jump_of_seq (x : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hll : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (u v : ℕ → ℝ≥0) (huv : ∀ n, u n ≤ v n) (hvT : ∀ n, v n ≤ T)
    (hgap : Tendsto (fun n => (v n : ℝ) - u n) atTop (𝓝 0))
    (hinc : ∀ n, ε ≤ |x (v n) - x (u n)|) :
    ∃ t, 0 < t ∧ t ≤ T ∧ ε ≤ |x t - Function.leftLim x t| := by
  obtain ⟨t, htT, ψ, hψ, hu⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).tendsto_subseq
    (x := u) (fun n => ⟨zero_le, (huv n).trans (hvT n)⟩)
  have hu' : Tendsto (fun n => (u (ψ n) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp hu
  have hv' : Tendsto (fun n => (v (ψ n) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have := hu'.add (hgap.comp hψ.tendsto_atTop)
    simp only [add_zero] at this
    refine this.congr fun n => ?_
    simp
  -- uniform closeness for large `n`
  have hclose : ∀ ρ > 0, ∃ n, |(u (ψ n) : ℝ) - t| < ρ ∧ |(v (ψ n) : ℝ) - t| < ρ := by
    intro ρ hρ
    have h1 := (Metric.tendsto_atTop.1 hu') ρ hρ
    have h2 := (Metric.tendsto_atTop.1 hv') ρ hρ
    obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2
    exact ⟨max N1 N2, by simpa [Real.dist_eq] using hN1 _ (le_max_left _ _),
      by simpa [Real.dist_eq] using hN2 _ (le_max_right _ _)⟩
  have hright : ∀ η > 0, ∃ ρ > 0, ∀ s : ℝ≥0, t ≤ s → (s : ℝ) - t < ρ → |x s - x t| < η := by
    intro η hη
    obtain ⟨ρ, hρ, h⟩ := Metric.continuousWithinAt_iff.1 (hrc t) η hη
    refine ⟨ρ, hρ, fun s hs hsρ => ?_⟩
    have := h (x := s) hs (by
      rw [NNReal.dist_eq, abs_of_nonneg (by simpa using hs)]; exact hsρ)
    simpa [Real.dist_eq] using this
  -- `t > 0`
  have htpos : 0 < t := by
    rcases (zero_le (α := ℝ≥0) : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | h0
    · exfalso
      obtain ⟨ρ, hρ, h⟩ := hright (ε / 4) (by linarith)
      obtain ⟨n, hn1, hn2⟩ := hclose ρ hρ
      have a1 := h (u (ψ n)) (by rw [← h0]; exact zero_le) (lt_of_le_of_lt (le_abs_self _) hn1)
      have a2 := h (v (ψ n)) (by rw [← h0]; exact zero_le) (lt_of_le_of_lt (le_abs_self _) hn2)
      have := hinc (ψ n)
      have : |x (v (ψ n)) - x (u (ψ n))| ≤ |x (v (ψ n)) - x t| + |x (u (ψ n)) - x t| := by
        calc _ = |(x (v (ψ n)) - x t) - (x (u (ψ n)) - x t)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    · exact h0
  obtain ⟨L, hL⟩ := hll t htpos
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  have hLL : Function.leftLim x t = L := leftLim_eq_of_tendsto hL
  have hleft : ∀ η > 0, ∃ ρ > 0, ∀ s : ℝ≥0, s < t → (t : ℝ) - s < ρ → |x s - L| < η := by
    intro η hη
    obtain ⟨ρ, hρ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL η hη
    refine ⟨ρ, hρ, fun s hs hsρ => ?_⟩
    have := h (x := s) hs (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by have : (s:ℝ) < t := hs; linarith)]
      exact hsρ)
    simpa [Real.dist_eq] using this
  refine ⟨t, htpos, htT.2, ?_⟩
  rw [hLL]
  refine le_of_forall_pos_lt_add fun η hη => ?_
  set η' := min (η / 2) (ε / 4) with hη'
  have hη'pos : 0 < η' := lt_min (by linarith) (by linarith)
  obtain ⟨ρ1, hρ1, h1⟩ := hright η' hη'pos
  obtain ⟨ρ2, hρ2, h2⟩ := hleft η' hη'pos
  obtain ⟨n, hn1, hn2⟩ := hclose (min ρ1 ρ2) (lt_min hρ1 hρ2)
  set a := u (ψ n); set b := v (ψ n)
  have hab : a ≤ b := huv _
  have hinc' := hinc (ψ n)
  have tri : ∀ p q r : ℝ, |p - q| ≤ |p - r| + |q - r| := fun p q r => by
    calc |p - q| = |(p - r) - (q - r)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have hη'1 : η' ≤ η / 2 := min_le_left _ _
  have hη'2 : η' ≤ ε / 4 := min_le_right _ _
  rcases le_or_gt t a with hta | hta
  · -- both to the right
    have a1 := h1 a hta (lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hn1 (min_le_left _ _)))
    have a2 := h1 b (hta.trans hab)
      (lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hn2 (min_le_left _ _)))
    have := tri (x b) (x a) (x t)
    linarith
  rcases lt_or_ge b t with hbt | hbt
  · -- both to the left
    have a1 := h2 a hta (lt_of_le_of_lt (neg_le_abs _ |>.trans_eq' (by ring))
      (lt_of_lt_of_le hn1 (min_le_right _ _)))
    have a2 := h2 b hbt (lt_of_le_of_lt (neg_le_abs _ |>.trans_eq' (by ring))
      (lt_of_lt_of_le hn2 (min_le_right _ _)))
    have := tri (x b) (x a) L
    linarith
  · -- straddling
    have a1 := h2 a hta (lt_of_le_of_lt (neg_le_abs _ |>.trans_eq' (by ring))
      (lt_of_lt_of_le hn1 (min_le_right _ _)))
    have a2 := h1 b hbt (lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hn2 (min_le_left _ _)))
    have e1 := tri (x b) (x a) (x t)
    have e2 := tri (x a) (x t) L
    have e3 : |x a - x t| = |x t - x a| := abs_sub_comm _ _
    have e4 : |x t - L| ≤ |x t - x a| + |x a - L| := by
      calc |x t - L| = |(x t - x a) + (x a - L)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e5 : |x t - x a| ≥ ε - |x b - x t| := by linarith
    linarith


theorem grid_jump (x : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hll : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (h : ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T ∧
      ε ≤ |x (((k : ℝ≥0) + 1) / 2 ^ m) - x ((k : ℝ≥0) / 2 ^ m)|) :
    ∃ t, 0 < t ∧ t ≤ T ∧ ε ≤ |x t - Function.leftLim x t| := by
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop h
  choose k hk1 hk2 using hP
  refine jump_of_seq x hrc hll T hε (fun n => (k n : ℝ≥0) / 2 ^ φ n)
    (fun n => ((k n : ℝ≥0) + 1) / 2 ^ φ n) (fun n => ?_) hk1 ?_ hk2
  · gcongr; exact le_self_add
  · have e : ∀ n, ((((k n : ℝ≥0) + 1) / 2 ^ φ n : ℝ≥0) : ℝ) - (((k n : ℝ≥0) / 2 ^ φ n : ℝ≥0) : ℝ)
        = (1 / 2 : ℝ) ^ φ n := by
      intro n; push_cast; rw [div_pow, one_pow]; ring
    simp_rw [e]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      hφ.tendsto_atTop

end EthierKurtz.GJ

theorem solution (x : ℝ≥0 → ℝ)
    (hrc : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hll : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (h : ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T ∧
      ε ≤ |x (((k : ℝ≥0) + 1) / 2 ^ m) - x ((k : ℝ≥0) / 2 ^ m)|) :
    ∃ t, 0 < t ∧ t ≤ T ∧ ε ≤ |x t - Function.leftLim x t| := by
  exact EthierKurtz.GJ.grid_jump x hrc hll T ε hε h
