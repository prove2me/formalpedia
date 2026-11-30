-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.firstBad_le_of_bad
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:57:02.368132+00:00
-- url     : https://prove2.me/submissions/0b63616a-7d0c-4d1c-8f2c-f863e2b2e428

import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


/-! Small computable certificates for every exact-source baseline loss bound.
The five dual coefficients price physical sockets, checks, two exact soft
counts, and the count witnessing rejection at the next rank. -/
open SensitivityBaselineLossNumeric


theorem _root_.solution (r : Recipe) (i : Fin 12) (s : State) (old fresh : ℕ)
    (hfresh : fresh < 13) (hbad : bad r i s old fresh) : firstBad r i s old ≤ fresh  := by
  unfold firstBad
  cases h : ((List.range 13).find? fun fresh => decide (bad r i s old fresh)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hbad (by simpa using h fresh (List.mem_range.2 hfresh))
  | some x =>
    simp only [Option.getD_some]
    rw [List.find?_range_eq_some] at h
    by_contra hc
    have := h.2.2 fresh (by omega)
    simp [hbad] at this


