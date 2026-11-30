-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.bound_three_five_add_six_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:41:14.950162+00:00
-- url     : https://prove2.me/submissions/69aa552d-6e3d-47ee-a1df-7e61ed5855d9

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_dd.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_one_le_lam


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
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η S : ℕ) :
    wachVectorLiftingExponent l h η S + B6 l h η S ≤ wachVectorSubmoduleChainExponent l h η S := by
  have hlam := one_le_lam l (h + η) (by omega)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (11 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hS : ((S : ℝ) + 1) / ((l : ℝ) - 1) ≤ (S : ℝ) + 1 := div_le_self (by positivity) hl1
  unfold wachVectorLiftingExponent B6 wachVectorSubmoduleChainExponent EB EG
  linarith
end Formalism.MainNotions.RamifiedCoefficientChains.S9
