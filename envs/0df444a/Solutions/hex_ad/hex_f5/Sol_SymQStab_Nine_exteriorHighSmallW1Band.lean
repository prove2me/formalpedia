-- Prove2me | solution 1 for SymQStab.Nine.exteriorHighSmallW1Band
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-15T20:39:59.006822+00:00
-- url     : https://prove2.me/submissions/ef6d3e69-1ebd-4b36-93a2-9d8fbf22ba0e

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_7f.hex_95.Thm_SymQStab_Nine_exteriorHighSmallW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

/-- **Corollary (free).** The Proved card `SymQStab.Nine.exteriorHighSmallW1` proves
`expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ` for `W1 g ≤ 1/2` and `15/16 < ρ < 1`.
The present card asks the same on the high-`ρ` band `15/16 < ρ ≤ 9999/10000`, whose
upper endpoint `9999/10000 = 0.9999` is strictly below `1`.  The Proved card therefore
applies verbatim. -/
theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 15 / 16 < ρ → ρ ≤ 9999 / 10000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hW hlo hhi
  refine SymQStab.Nine.exteriorHighSmallW1 N g ρ hbal hbool hmono hndict hW hlo ?_
  have hlt : (9999 : ℝ) / 10000 < 1 := by norm_num
  linarith
