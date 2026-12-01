-- Prove2me | solution 1 for HILL.PRG.pseudoentropy_to_uniform_prg_with_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:52:05.139159+00:00
-- url     : https://prove2.me/submissions/a966461e-903e-46c3-8795-9bf5b9274d0c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Theorems.hex_b5.hex_d0.Thm_HILL_PRG_pseudoentropy_to_prg_with_advice
import Theorems.hex_cd.hex_8e.Thm_HILL_PRG_prg_remove_advice

open HILL.PRG

theorem solution :
    (∃ (F : FunEns) (a : ℕ → ℕ) (s : ℕ → ℝ), PolyParam s ∧ IsPseudoentropyGen F a s) →
      ∃ G : FunEns, IsPRG G (fun _ => 0) := by
  rintro ⟨F, a, s, hs, hP⟩
  obtain ⟨G, hG⟩ := pseudoentropy_to_prg_with_advice F a s hs hP
  exact prg_remove_advice G a hG
