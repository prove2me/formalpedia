-- Prove2me | solution 1 for ShortPathDequant.theorem_C_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:50:27.808245+00:00
-- url     : https://prove2.me/submissions/e0d9686c-ccd3-45b6-9098-cbd6ad46a6ef

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
/-- **Theorem C.1** (Generic one-sided reduction over candidate bounds), arXiv:2604.12131v1,
p. 36 (PDF 38).

`OPT` is the unknown target value, `U_R < U_{R−1} < ⋯ < U_1` the candidate bounds, and `r*` the
stage with `U_r < OPT` for `r > r*` and `U_{r*} ≥ OPT`. Stage `r` runs `SearchBounded(U_r, δ)`,
returning `Y r` (`none` = `NULL`) at cost `cost r`, with
1. one-sidedness: if `U_r < OPT` the routine returns `NULL` on every run; if `U_r ≥ OPT` it outputs
   a solution with probability at least `1 − δ`;
2. monotone cost: its worst-case running time is `T(U_r)`, nonincreasing in `r`.
Then with probability at least `1 − δ` the loop `r = R, R − 1, …, 1` (halting at the first
non-`NULL` output) halts at stage `r*`, outputs a solution, and its total running time up to
termination is at most `R · T(U_{r*})` (the paper's `O(·)` with constant `1`). -/
theorem solution {β : Type*} (sol : β → Prop) (OPT : ℝ) (R : ℕ) (U : ℕ → ℝ)
    (hU : ∀ r, 1 ≤ r → r < R → U (r + 1) < U r)
    (rstar : ℕ) (hr1 : 1 ≤ rstar) (hrR : rstar ≤ R)
    (hbelow : ∀ r, rstar < r → r ≤ R → U r < OPT) (hat : OPT ≤ U rstar)
    (δ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Option β) (cost : ℕ → Ω → ℝ≥0∞) (Tc : ℝ → ℝ≥0∞)
    (hnull : ∀ r, 1 ≤ r → r ≤ R → U r < OPT → ∀ ω, Y r ω = none)
    (hsucc : ∀ r, 1 ≤ r → r ≤ R → OPT ≤ U r →
      1 - δ ≤ P.real {ω | ∃ y, Y r ω = some y ∧ sol y})
    (hcost : ∀ r, 1 ≤ r → r ≤ R → ∀ ω, cost r ω ≤ Tc (U r))
    (hmono : ∀ r r', 1 ≤ r → r ≤ r' → r' ≤ R → Tc (U r') ≤ Tc (U r)) :
    1 - δ ≤ P.real {ω |
      descStage R (fun r => Y r ω) = some rstar ∧
      (∃ y, descOutput R (fun r => Y r ω) = some y ∧ sol y) ∧
      descCost R (fun r => Y r ω) (fun r => cost r ω) ≤ (R : ℝ≥0∞) * Tc (U rstar)} := by
  classical
  refine le_trans (hsucc rstar hr1 hrR hat) (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  obtain ⟨y, hy, hsol⟩ := hω
  -- stages above `r*` return `NULL`
  have hnone : ∀ r, rstar < r → r ≤ R → Y r ω = none := fun r h1 h2 =>
    hnull r (by omega) h2 (hbelow r h1 h2) ω
  have hmem : rstar ∈ (Finset.Icc 1 R).filter fun r => (Y r ω).isSome :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrR⟩, by simp [hy]⟩
  have hstage : descStage R (fun r => Y r ω) = some rstar := by
    unfold descStage
    rw [dif_pos ⟨rstar, hmem⟩]
    congr 1
    apply le_antisymm
    · apply Finset.max'_le
      intro r hr
      obtain ⟨hrI, hrs⟩ := Finset.mem_filter.mp hr
      by_contra hlt
      push_neg at hlt
      have hrn := hnone r hlt (Finset.mem_Icc.mp hrI).2
      simp only [hrn] at hrs
      simp at hrs
    · exact Finset.le_max' _ _ hmem
  refine ⟨hstage, ⟨y, ?_, hsol⟩, ?_⟩
  · unfold descOutput
    rw [hstage]
    simp [hy]
  · unfold descCost
    rw [hstage]
    simp only [Option.getD_some]
    calc ∑ r ∈ Finset.Icc rstar R, cost r ω ≤ ∑ _r ∈ Finset.Icc rstar R, Tc (U rstar) := by
          apply Finset.sum_le_sum
          intro r hr
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
          exact (hcost r (by omega) h2 ω).trans (hmono rstar r hr1 h1 h2)
      _ = ((Finset.Icc rstar R).card : ℝ≥0∞) * Tc (U rstar) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ≥0∞) * Tc (U rstar) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : R + 1 - rstar ≤ R)
