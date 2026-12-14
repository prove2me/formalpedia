-- Prove2me | solution 1 for SymQStab.Nine.exteriorHigh
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:06:28.988982+00:00
-- url     : https://prove2.me/submissions/e4edacb2-fec6-4dd0-b70b-dcbea386be5a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_7f.hex_95.Thm_SymQStab_Nine_exteriorHighSmallW1
import Theorems.hex_4a.hex_c8.Thm_SymQStab_Nine_exteriorHighLargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hlo hhi
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.exteriorHighSmallW1 N g ρ hbal hbool hmono hndict hsm hlo hhi
  · exact SymQStab.Nine.exteriorHighLargeW1 N g ρ hbal hbool hmono hndict hlg hlo hhi
