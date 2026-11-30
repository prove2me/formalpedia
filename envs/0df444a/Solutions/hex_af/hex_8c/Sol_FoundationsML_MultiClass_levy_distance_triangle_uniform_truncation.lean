-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_triangle_uniform_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:09:30.823328+00:00
-- url     : https://prove2.me/submissions/acb44ffd-4983-4f39-819f-5e4ae6eb1304

import Mathlib

theorem solution :
    let Lv : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun F G =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε}
    let DF : (ℝ → ℝ) → Prop := fun F => Monotone F ∧ ∀ t, 0 ≤ F t ∧ F t ≤ 1
    let T : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun M F t => if t < -M then 0 else if t < M then F t else 1
    -- triangle inequality
    (∀ F G H, DF F → DF G → DF H → Lv F H ≤ Lv F G + Lv G H) ∧
    -- the Lévy distance is at most the uniform distance
    (∀ F G, DF F → DF G → ∀ p, 0 ≤ p → (∀ t, |F t - G t| ≤ p) → Lv F G ≤ p) ∧
    -- (4.7): truncation at level `M` does not increase the Lévy distance
    (∀ F G, DF F → DF G → ∀ M, 0 ≤ M → Lv (T M F) (T M G) ≤ Lv F G) := by
  intro Lv DF T
  -- admissible set and its basic properties
  set S : (ℝ → ℝ) → (ℝ → ℝ) → Set ℝ := fun F G =>
    {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε} with hS
  have hbdd : ∀ F G, BddBelow (S F G) := fun F G => ⟨0, fun ε hε => hε.1.le⟩
  have hne : ∀ F G, DF F → DF G → (S F G).Nonempty := by
    intro F G hF hG
    refine ⟨1, one_pos, fun t => ⟨?_, ?_⟩⟩
    · linarith [(hF.2 t).2, (hG.2 (t + 1)).1]
    · linarith [(hG.2 t).2, (hF.2 (t + 1)).1]
  have hLv : ∀ F G, Lv F G = sInf (S F G) := fun F G => rfl
  -- upward closure of admissible sets for monotone functions
  have hup : ∀ F G, DF F → DF G → ∀ ε ∈ S F G, ∀ ε', ε ≤ ε' → ε' ∈ S F G := by
    intro F G hF hG ε hε ε' hle
    refine ⟨lt_of_lt_of_le hε.1 hle, fun t => ⟨?_, ?_⟩⟩
    · linarith [(hε.2 t).1, hG.1 (show t + ε ≤ t + ε' by linarith)]
    · linarith [(hε.2 t).2, hF.1 (show t + ε ≤ t + ε' by linarith)]
  refine ⟨fun F G H hF hG hH => ?_, fun F G hF hG p hp h => ?_, fun F G hF hG M hM => ?_⟩
  · -- triangle inequality
    have hsum : ∀ ε₁ ∈ S F G, ∀ ε₂ ∈ S G H, ε₁ + ε₂ ∈ S F H := by
      intro ε₁ h1 ε₂ h2
      refine ⟨add_pos h1.1 h2.1, fun t => ⟨?_, ?_⟩⟩
      · have a := (h1.2 t).1
        have b := (h2.2 (t + ε₁)).1
        rw [show t + (ε₁ + ε₂) = t + ε₁ + ε₂ by ring]; linarith
      · have a := (h2.2 t).2
        have b := (h1.2 (t + ε₂)).2
        rw [show t + (ε₁ + ε₂) = t + ε₂ + ε₁ by ring]; linarith
    rw [hLv, hLv, hLv]
    have : ∀ ε₂ ∈ S G H, sInf (S F H) - ε₂ ≤ sInf (S F G) := by
      intro ε₂ h2
      apply le_csInf (hne F G hF hG)
      intro ε₁ h1
      have := csInf_le (hbdd F H) (hsum ε₁ h1 ε₂ h2)
      linarith
    have : sInf (S F H) - sInf (S F G) ≤ sInf (S G H) := by
      apply le_csInf (hne G H hG hH)
      intro ε₂ h2
      have := this ε₂ h2
      linarith
    linarith
  · -- uniform distance
    rw [hLv]
    apply le_of_forall_pos_lt_add
    intro η hη
    have hmem : p + η / 2 ∈ S F G := by
      refine ⟨by linarith, fun t => ⟨?_, ?_⟩⟩
      · have := (abs_le.1 (h t)).2
        have := hG.1 (show t ≤ t + (p + η / 2) by linarith)
        linarith
      · have := (abs_le.1 (h t)).1
        have := hF.1 (show t ≤ t + (p + η / 2) by linarith)
        linarith
    have := csInf_le (hbdd F G) hmem
    linarith
  · -- truncation
    rw [hLv, hLv]
    apply le_csInf (hne F G hF hG)
    intro ε hε
    apply csInf_le (hbdd _ _)
    refine ⟨hε.1, fun t => ⟨?_, ?_⟩⟩
    · show T M F t ≤ T M G (t + ε) + ε
      simp only [T]
      have hε0 := hε.1
      split_ifs with h1 h2 h3 h4 h3 h4 h3 h4 <;>
        first
        | linarith
        | linarith [(hG.2 (t + ε)).1]
        | linarith [(hF.2 t).2]
        | linarith [(hε.2 t).1]
        | linarith [(hF.2 t).2, (hG.2 (t + ε)).1]
    · show T M G t ≤ T M F (t + ε) + ε
      simp only [T]
      have hε0 := hε.1
      split_ifs with h1 h2 h3 h4 h3 h4 h3 h4 <;>
        first
        | linarith
        | linarith [(hF.2 (t + ε)).1]
        | linarith [(hG.2 t).2]
        | linarith [(hε.2 t).2]
        | linarith [(hG.2 t).2, (hF.2 (t + ε)).1]
