-- Prove2me | solution 1 for DynApproxIdx.Main.errata_greedy_divergence_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:42:26.294436+00:00
-- url     : https://prove2.me/submissions/5d2a6cb9-2637-4bf6-843e-4f1b82a7736c

import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix

private theorem reports_cons_same (k a : ℕ) (p s : Word) :
    reports k (a::p) (a::s) = reports k p s := by
  cases k <;> rw [reports, reports] <;> simp [strip]

private theorem tied_eq (k : ℕ) (p s : Word) : tied k p s = reports (k+1) p s := by
  cases p with
  | nil => rw [reports]; simp [tied,strip]
  | cons x p =>
    cases s with
    | nil => rw [reports]; simp [tied,strip]
    | cons y s =>
      by_cases h : x = y
      · subst y
        rw [reports_cons_same]
        simp [tied]
      · rw [reports]
        simp [strip, tied, h]

private theorem copies_cons_same (a : ℕ) (r s : Word) :
    copies (a::r) (a::s) = (copies r s).map (List.cons a) := by
  simp [copies, lcp, Nat.add_comm 1]
  cases r.drop (lcp r s) <;> cases s.drop (lcp r s) <;> rfl

private theorem patterns_cons_same (a : ℕ) (r p : Word) :
    patterns (a::r) (a::p) = (patterns r p).map (List.cons a) := by
  simp [patterns, lcp, Nat.add_comm 1]
  cases r.drop (lcp r p) <;> cases p.drop (lcp r p) <;> rfl

private theorem dispatch_cons_same (k a : ℕ) (r p s : Word) :
    dispatch k (a::r) (a::p) (a::s) = dispatch k r p s := by
  simp [dispatch, copies_cons_same, patterns_cons_same, lcp, Nat.add_comm 1,
    Function.comp_def, reports_cons_same]

theorem solution (k : ℕ) (reference pattern text : Word) :
    dispatch k reference pattern text = reports (k+1) pattern text := by
  induction reference generalizing pattern text with
  | nil => simp [dispatch, lcp, tied_eq]
  | cons b r ih =>
    cases pattern with
    | nil =>
      cases text with
      | nil => simp [dispatch, lcp, tied_eq]
      | cons y s =>
        by_cases h : b = y
        · simp [dispatch, lcp, h, reports, strip]
        · simp [dispatch, lcp, h, tied_eq]
    | cons x p =>
      cases text with
      | nil =>
        by_cases h : b = x
        · subst x
          rw [reports]
          simp [dispatch, lcp, copies, strip, reports_cons_same, Nat.add_comm 1]
        · simp [dispatch, lcp, h, tied_eq]
      | cons y s =>
        by_cases hp : b = x
        · subst x
          by_cases hs : b = y
          · subst y
            rw [dispatch_cons_same, reports_cons_same, ih]
          · rw [reports]
            simp [dispatch, lcp, hs, copies, strip, reports_cons_same, Nat.add_comm 1, Nat.add_assoc]
        · by_cases hs : b = y
          · subst y
            rw [reports]
            simp [dispatch, lcp, hp, Ne.symm hp, patterns, strip, reports_cons_same, Nat.add_comm 1, Nat.add_assoc]
          · simp [dispatch, lcp, hp, hs, tied_eq]
