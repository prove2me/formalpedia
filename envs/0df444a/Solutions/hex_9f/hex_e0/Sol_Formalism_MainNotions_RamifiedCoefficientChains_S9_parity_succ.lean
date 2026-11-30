-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.parity_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:25:03.389298+00:00
-- url     : https://prove2.me/submissions/a5107f43-2677-43b8-a07c-7e1dc4b5ad10

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution {n : ℕ} [NeZero n] (hn : Even n) (d : ℕ) (c : ZMod n) :
    ((c + 1).val + d) % 2 ≠ (c.val + d) % 2 := by
  obtain ⟨j, hj⟩ := hn
  have hn0 : n ≠ 0 := NeZero.ne n
  have : Fact (1 < n) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]
  have hc := ZMod.val_lt c
  by_cases h : c.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h' : c.val + 1 = n := by omega
    rw [h', Nat.mod_self]; omega
end Formalism.MainNotions.RamifiedCoefficientChains.S9
