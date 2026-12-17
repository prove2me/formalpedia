-- Prove2me | solution 1 for Sublemma.MO.mo_171803
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:40:29.27048+00:00
-- url     : https://prove2.me/submissions/9b5a271e-4ed2-4484-bb02-804b2361949c

import Mathlib
import Definitions.hex_3d.hex_2f.Def_Sublemma_Rem_mo_171803

set_option autoImplicit false

open Problem

open Problem

private theorem axisAbs (i : Fin 3) (b : Bool) (x : Point) (h : 0 < height i b x) :
    |x i| = height i b x := by
  cases b
  · simp [height] at h ⊢
    exact h.le
  · simp [height] at h ⊢
    exact h.le

private theorem radiusBound (i j : Fin 3) (b : Bool) (x : Point) (h : cone i b x)
    (hij : j ≠ i) : |x j| < |x i| := by
  have hs : (x j)^2 ≤ ∑ k ∈ Finset.univ.erase i, (x k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  have ht := hs.trans_lt h.2.2
  rw [axisAbs i b x h.1]
  by_contra! hn
  have h' : (height i b x)^2 ≤ |x j|^2 := pow_le_pow_left₀ h.1.le hn 2
  rw [sq_abs] at h'
  exact (not_le_of_gt ht) h'

private theorem cellBound (i j : Fin 3) (b : Bool) (x : Point) (h : cone i b x) :
    |x j| < 1 := by
  by_cases hij : j = i
  · subst j
    rw [axisAbs i b x h.1]
    exact h.2.1
  · exact (radiusBound i j b x h hij).trans (by rw [axisAbs i b x h.1]; exact h.2.1)

theorem solution :
    (∀ c d : Label, c ≠ d → ∀ x : Point, ¬ (translated c x ∧ translated d x)) ∧
    6 * (∫ t in (0 : ℝ)..1, Real.pi*t^2) / 8 = Real.pi / 4 := by
  constructor
  · rintro ⟨c,i,b⟩ ⟨d,j,e⟩ hne x ⟨hc,hd⟩
    by_cases hcd : c = d
    · subst d
      let y : Point := fun k => x k - 2*(c k : ℝ)
      change cone i b y at hc
      change cone j e y at hd
      by_cases hij : i = j
      · subst j
        have hbe : b ≠ e := fun h => hne (by subst e; rfl)
        cases b <;> cases e <;> try contradiction
        all_goals
          have h₁ := hc.1
          have h₂ := hd.1
          simp [height] at h₁ h₂
          linarith
      · exact (lt_asymm (radiusBound i j b y hc (Ne.symm hij))) (radiusBound j i e y hd hij)
    · have he : ∃ k, c k ≠ d k := by
        by_contra! h
        exact hcd (funext h)
      obtain ⟨k,hk⟩ := he
      have h₁ := abs_lt.mp (cellBound i k b _ hc)
      have h₂ := abs_lt.mp (cellBound j k e _ hd)
      have h₃ : -1 < (c k : ℝ) - (d k : ℝ) := by linarith [h₁.2,h₂.1]
      have h₄ : (c k : ℝ) - (d k : ℝ) < 1 := by linarith [h₁.1,h₂.2]
      have h₃' : -1 < c k - d k := by exact_mod_cast h₃
      have h₄' : c k - d k < 1 := by exact_mod_cast h₄
      exact hk (by omega)
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    <;> ring
