-- Prove2me | solution 1 for FourBlockIP.Lemma7.line_extensible_midpoint_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:37:06.864188+00:00
-- url     : https://prove2.me/submissions/6f44502e-1931-4be4-95a1-0a95cbb2b534

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

theorem solution {m : ℕ} (h : (Fin m → ℤ) → EReal)
    (hfin : ∀ z, h z ≠ ⊤ ∧ h z ≠ ⊥)
    (hline : ∀ x d : Fin m → ℤ, ConvexExtensibleOn h {z | ∃ k : ℤ, z = x + k • d}) :
    IntMidpointConvex (fun z => (h z).toReal) := by
  intro x p
  obtain ⟨F, _hF, hconv, hext⟩ := hline x p
  have e : ∀ z, ((h z).toReal : EReal) = h z := fun z => EReal.coe_toReal (hfin z).1 (hfin z).2
  have h1 : F (castVec (x - p)) = h (x - p) := hext _ ⟨-1, by ext i; simp; ring⟩
  have h2 : F (castVec (x + p)) = h (x + p) := hext _ ⟨1, by ext i; simp⟩
  have h0 : F (castVec x) = h x := hext _ ⟨0, by ext i; simp⟩
  have m1 : (castVec (x - p), (h (x - p)).toReal) ∈
      {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    show F _ ≤ _
    rw [h1, e]
  have m2 : (castVec (x + p), (h (x + p)).toReal) ∈
      {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    show F _ ≤ _
    rw [h2, e]
  have mid := hconv m1 m2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [Set.mem_ofPred_eq] at mid
  have hc : (1/2 : ℝ) • castVec (x - p) + (1/2 : ℝ) • castVec (x + p) = castVec x := by
    ext i; simp [castVec]; ring
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hc, h0, Prod.snd_add, Prod.smul_snd,
    Prod.smul_snd, ← e x, EReal.coe_le_coe_iff] at mid
  simp only [smul_eq_mul] at mid
  linarith
