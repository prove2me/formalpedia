-- Prove2me | solution 1 for MindUpload.QuadraticCounterbalance.uniqueQuadraticNeutralEightTrialDesign
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:55:13.086273+00:00
-- url     : https://prove2.me/submissions/c716de3b-6f29-492f-83b6-53737c404b36

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith


private def p2m_s (b : Bool) : ℤ := if b then 1 else -1

private def p2m_balanced (b c d e f g h : Bool) : Prop :=
  let B := p2m_s b; let C := p2m_s c; let D := p2m_s d; let E := p2m_s e
  let F := p2m_s f; let G := p2m_s g; let H := p2m_s h
  1+B+C+D+E+F+G+H=0 ∧
  B+2*C+3*D+4*E+5*F+6*G+7*H=0 ∧
  B+4*C+9*D+16*E+25*F+36*G+49*H=0

private def p2m_delta3 (a b c d : ℝ) : ℝ := -a+3*b-3*c+d

private def p2m_robust (M F : ℝ) : Prop :=
  ∀ a b c d e f g h : ℝ,
    |p2m_delta3 a b c d| ≤ M → |p2m_delta3 b c d e| ≤ M →
    |p2m_delta3 c d e f| ≤ M → |p2m_delta3 d e f g| ≤ M →
    |p2m_delta3 e f g h| ≤ M →
    |a-b-c+d-e+f+g-h| ≤ 4*F


theorem solution (M F : ℝ) (hM : 0 ≤ M) :
    (∀ b c d e f g h : Bool, p2m_balanced b c d e f g h ↔
      (b,c,d,e,f,g,h) = (false,false,true,false,true,true,false)) ∧
    (p2m_robust M F ↔ 2*M ≤ F) := by
  constructor
  · intro b c d e f g h
    cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      cases g <;> cases h <;> simp [p2m_balanced, p2m_s]
  · constructor
    · intro hR
      have hd0 : p2m_delta3 (0 : ℝ) 0 0 M = M := by
        simp [p2m_delta3]
      have hd1 : p2m_delta3 (0 : ℝ) 0 M (4*M) = M := by
        simp [p2m_delta3] <;> linarith
      have hd2 : p2m_delta3 (0 : ℝ) M (4*M) (10*M) = M := by
        simp [p2m_delta3] <;> linarith
      have hd3 : p2m_delta3 M (4*M) (10*M) (20*M) = M := by
        simp [p2m_delta3] <;> linarith
      have hd4 : p2m_delta3 (4*M) (10*M) (20*M) (35*M) = M := by
        simp [p2m_delta3] <;> linarith
      have h := hR 0 0 0 M (4*M) (10*M) (20*M) (35*M)
        (by rw [hd0, abs_of_nonneg hM])
        (by rw [hd1, abs_of_nonneg hM])
        (by rw [hd2, abs_of_nonneg hM])
        (by rw [hd3, abs_of_nonneg hM])
        (by rw [hd4, abs_of_nonneg hM])
      have he : (0 : ℝ)-0-0+M-4*M+10*M+20*M-35*M = -(8*M) := by
        linarith
      rw [he, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 8*M)] at h
      linarith
    · intro hMF a b c d e f g h h0 h1 h2 h3 h4
      rcases abs_le.mp h0 with ⟨h0l, h0u⟩
      rcases abs_le.mp h1 with ⟨h1l, h1u⟩
      rcases abs_le.mp h2 with ⟨h2l, h2u⟩
      rcases abs_le.mp h3 with ⟨h3l, h3u⟩
      rcases abs_le.mp h4 with ⟨h4l, h4u⟩
      have he : a-b-c+d-e+f+g-h =
          -p2m_delta3 a b c d - 2*p2m_delta3 b c d e - 2*p2m_delta3 c d e f -
            2*p2m_delta3 d e f g - p2m_delta3 e f g h := by
        simp [p2m_delta3]
        linarith
      rw [he]
      apply abs_le.mpr
      constructor <;> linarith
