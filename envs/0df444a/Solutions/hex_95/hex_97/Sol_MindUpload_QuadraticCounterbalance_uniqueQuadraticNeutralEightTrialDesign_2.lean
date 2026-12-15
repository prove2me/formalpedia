-- Prove2me | solution 2 for MindUpload.QuadraticCounterbalance.uniqueQuadraticNeutralEightTrialDesign
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-15T05:16:58.494927+00:00
-- url     : https://prove2.me/submissions/3d67c749-3def-4ae2-a6db-1850dd4c07b8

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

private def p2m_s (b : Bool) : ℤ := if b then 1 else -1

private def p2m_Balanced (b c d e f g h : Bool) : Prop :=
  let B := p2m_s b; let C := p2m_s c; let D := p2m_s d; let E := p2m_s e
  let F := p2m_s f; let G := p2m_s g; let H := p2m_s h
  1+B+C+D+E+F+G+H=0 ∧
  B+2*C+3*D+4*E+5*F+6*G+7*H=0 ∧
  B+4*C+9*D+16*E+25*F+36*G+49*H=0

private def p2m_Delta3 (a b c d : ℝ) : ℝ := -a+3*b-3*c+d

private def p2m_Robust (M F : ℝ) : Prop :=
  ∀ a b c d e f g h : ℝ,
    |p2m_Delta3 a b c d| ≤ M → |p2m_Delta3 b c d e| ≤ M →
    |p2m_Delta3 c d e f| ≤ M → |p2m_Delta3 d e f g| ≤ M →
    |p2m_Delta3 e f g h| ≤ M →
    |a-b-c+d-e+f+g-h| ≤ 4*F

private lemma p2m_first_unique :
    ∀ b c d e f g h : Bool, p2m_Balanced b c d e f g h ↔
      (b,c,d,e,f,g,h) = (false,false,true,false,true,true,false) := by
  intros b c d e f g h
  unfold p2m_Balanced
  simp only [p2m_s]
  cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    first
    | omega
    | decide

private lemma p2m_robust_upper (M F : ℝ) (hF : 2*M ≤ F) : p2m_Robust M F := by
  intro a b c d e f g h h0 h1 h2 h3 h4
  have hL : a-b-c+d-e+f+g-h =
      -(p2m_Delta3 a b c d + 2*p2m_Delta3 b c d e + 2*p2m_Delta3 c d e f + 2*p2m_Delta3 d e f g + p2m_Delta3 e f g h) := by
    simp only [p2m_Delta3]
    linarith
  rw [hL]
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  have hbound : |-(p2m_Delta3 a b c d + 2*p2m_Delta3 b c d e + 2*p2m_Delta3 c d e f + 2*p2m_Delta3 d e f g + p2m_Delta3 e f g h)| ≤ 8*M := by
    rw [abs_le]
    constructor <;> linarith
  linarith

private lemma p2m_robust_lower (M F : ℝ) (hM : 0 ≤ M) (hR : p2m_Robust M F) : 2*M ≤ F := by
  have h := hR 0 0 0 (-M) (-4*M) (-10*M) (-20*M) (-35*M)
  have c0 : |p2m_Delta3 0 0 0 (-M)| ≤ M := by
    simp only [p2m_Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c1 : |p2m_Delta3 0 0 (-M) (-4*M)| ≤ M := by
    simp only [p2m_Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c2 : |p2m_Delta3 0 (-M) (-4*M) (-10*M)| ≤ M := by
    simp only [p2m_Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c3 : |p2m_Delta3 (-M) (-4*M) (-10*M) (-20*M)| ≤ M := by
    simp only [p2m_Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c4 : |p2m_Delta3 (-4*M) (-10*M) (-20*M) (-35*M)| ≤ M := by
    simp only [p2m_Delta3]
    rw [abs_le]
    constructor <;> linarith
  have hL := h c0 c1 c2 c3 c4
  have hsum : (0:ℝ)-0-0+(-M)-(-4*M)+(-10*M)+(-20*M)-(-35*M) = 8*M := by linarith
  rw [hsum] at hL
  have hnonneg : 0 ≤ (8:ℝ)*M := by linarith
  rw [abs_of_nonneg hnonneg] at hL
  linarith

theorem solution (M F : ℝ) (hM : 0 ≤ M) :
    (∀ b c d e f g h : Bool, p2m_Balanced b c d e f g h ↔
      (b,c,d,e,f,g,h) = (false,false,true,false,true,true,false)) ∧
    (p2m_Robust M F ↔ 2*M ≤ F) := by
  constructor
  · exact p2m_first_unique
  · constructor
    · exact p2m_robust_lower M F hM
    · exact p2m_robust_upper M F
