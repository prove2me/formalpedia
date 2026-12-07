-- Prove2me | solution 1 for MindUpload.OffsetProbe.curvatureMinimaxWithUnknownOffset
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T08:24:37.661673+00:00
-- url     : https://prove2.me/submissions/a8886f4c-3119-4ea1-9e37-29e63f0baac6

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem solution (U ε : ℝ) (hU : 0 < U) (hε : 0 ≤ ε) :
    let r := 2*ε/U^2
    (∀ (a b c : ℝ) (m : ℝ → ℝ),
      (∀ u, |u| ≤ U → |m u - (c+a*u+b*u^2)| ≤ ε) →
      |(m U + m (-U) - 2*m 0)/(2*U^2) - b| ≤ r) ∧
    (∀ (F : (ℝ → ℝ) → ℝ) (R : ℝ),
      (∀ (a b c : ℝ) (m : ℝ → ℝ),
        (∀ u, |u| ≤ U → |m u - (c+a*u+b*u^2)| ≤ ε) →
        |F m - b| ≤ R) → r ≤ R) := by
  dsimp only
  have hU2 : (0:ℝ) < U^2 := sq_pos_of_pos hU
  have h2Upos : (0:ℝ) < 2*U^2 := by nlinarith [hU2]
  have h2Une : (2:ℝ)*U^2 ≠ 0 := ne_of_gt h2Upos
  have hU2ne : U^2 ≠ 0 := ne_of_gt hU2
  constructor
  · intro a b c m hm
    set e1 : ℝ := m U - (c + a*U + b*U^2) with he1
    set e2 : ℝ := m (-U) - (c + a*(-U) + b*(-U)^2) with he2
    set e0 : ℝ := m 0 - c with he0
    have h1 : |e1| ≤ ε := by
      rw [he1]
      exact hm U (by rw [abs_of_pos hU])
    have h2 : |e2| ≤ ε := by
      rw [he2]
      exact hm (-U) (by rw [abs_neg, abs_of_pos hU])
    have h0 : |e0| ≤ ε := by
      rw [he0]
      have h := hm 0 (by simpa using hU.le)
      simpa using h
    have hkey : m U + m (-U) - 2*m 0 = 2*b*U^2 + (e1 + e2 - 2*e0) := by
      rw [he1, he2, he0]
      ring
    have hS : |e1 + e2 - 2*e0| ≤ 4*ε := by
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      have h0' := abs_le.mp h0
      rw [abs_le]
      constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h0'.1, h0'.2]
    have hmain : (m U + m (-U) - 2*m 0)/(2*U^2) - b = (e1 + e2 - 2*e0)/(2*U^2) := by
      rw [hkey]
      field_simp
      ring
    calc
      |(m U + m (-U) - 2*m 0)/(2*U^2) - b|
          = |(e1 + e2 - 2*e0)/(2*U^2)| := by rw [hmain]
      _ = |e1 + e2 - 2*e0|/(2*U^2) := by
            rw [abs_div, abs_of_pos h2Upos]
      _ ≤ 4*ε/(2*U^2) := div_le_div_of_nonneg_right hS h2Upos.le
      _ = 2*ε/U^2 := by
            field_simp
            ring
  · intro F R hF
    set ρ : ℝ := 2*ε/U^2 with hρ
    have hρ0 : 0 ≤ ρ := by
      rw [hρ]
      exact div_nonneg (by linarith) hU2.le
    have key : ∀ u : ℝ, |u| ≤ U → |ε - ρ*u^2| ≤ ε := by
      intro u hu
      have hu2 : u^2 ≤ U^2 := by
        rw [sq_le_sq]
        rwa [abs_of_pos hU]
      have hx0 : 0 ≤ ρ*u^2 := mul_nonneg hρ0 (sq_nonneg u)
      have hx2 : ρ*u^2 ≤ 2*ε := by
        rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hU2]
        exact mul_le_mul_of_nonneg_left hu2 (by linarith)
      rw [abs_le]
      constructor <;> linarith
    have hF1 : |F (fun _ : ℝ => 0) - ρ| ≤ R := by
      refine hF 0 ρ (-ε) (fun _ => 0) ?_
      intro u hu
      have h' : |ε - ρ*u^2| ≤ ε := key u hu
      show |(0:ℝ) - (-ε + 0*u + ρ*u^2)| ≤ ε
      rw [show (0:ℝ) - (-ε + 0*u + ρ*u^2) = ε - ρ*u^2 by ring]
      exact h'
    have hF2 : |F (fun _ : ℝ => 0) + ρ| ≤ R := by
      have h' : |F (fun _ : ℝ => 0) - (-ρ)| ≤ R := by
        refine hF 0 (-ρ) ε (fun _ => 0) ?_
        intro u hu
        have h'' : |ε - ρ*u^2| ≤ ε := key u hu
        show |(0:ℝ) - (ε + 0*u + (-ρ)*u^2)| ≤ ε
        rw [show (0:ℝ) - (ε + 0*u + (-ρ)*u^2) = -(ε - ρ*u^2) by ring, abs_neg]
        exact h''
      simpa using h'
    have hA := abs_le.mp hF1
    have hB := abs_le.mp hF2
    rw [hρ]
    linarith [hA.1, hA.2, hB.1, hB.2]
