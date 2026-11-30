-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.merged_outtree_depth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:19.28111+00:00
-- url     : https://prove2.me/submissions/6fb68b43-5ae8-413c-8795-301264da3840

import Mathlib.Tactic

set_option autoImplicit false

theorem solution {V ι : Type} [DecidableEq V] [DecidableEq ι] (part : V → ι) (rep : ι → V)
    -- each child carries a spanning outtree rooted at its representative:
    -- local parents stay in the child and strictly decrease a local depth below N
    (lpar : V → V) (ld : V → ℕ) (N : ℕ)
    (hlpart : ∀ v, v ≠ rep (part v) → part (lpar v) = part v)
    (hldec : ∀ v, v ≠ rep (part v) → ld (lpar v) < ld v) (hlN : ∀ v, ld v < N)
    -- the quotient on children has a spanning outtree rooted at the heavy child H
    (H : ι) (qpar : ι → ι) (qd : ι → ℕ) (hqdec : ∀ i, i ≠ H → qd (qpar i) < qd i)
    -- each selected quotient edge into child i comes with a witness in its quotient parent
    (wit : ι → V) (hwit : ∀ i, part (wit i) = qpar i) :
    -- the merged parent: a non-heavy child's representative points to its witness
    let par : V → V := fun v =>
      if v = rep (part v) ∧ part v ≠ H then wit (part v) else lpar v
    let dep : V → ℕ := fun v => qd (part v) * N + ld v
    -- every vertex other than rep H strictly decreases the merged depth: no cycles, and every
    -- vertex reaches rep H, so par is a spanning outtree rooted at the inherited representative
    ∀ v, v ≠ rep H → dep (par v) < dep v := by
  intro par dep v hv
  simp only [par, dep]
  by_cases hr : v = rep (part v)
  · have hH : part v ≠ H := by
      intro h; apply hv; rw [hr, h]
    rw [if_pos ⟨hr, hH⟩, hwit]
    have h1 := hqdec (part v) hH
    have h2 := hlN (wit (part v))
    have : qd (qpar (part v)) * N + N ≤ qd (part v) * N := by
      have : (qd (qpar (part v)) + 1) * N ≤ qd (part v) * N := Nat.mul_le_mul_right _ h1
      linarith [this]
    omega
  · rw [if_neg (fun h => hr h.1), hlpart v hr]
    have := hldec v hr
    omega
