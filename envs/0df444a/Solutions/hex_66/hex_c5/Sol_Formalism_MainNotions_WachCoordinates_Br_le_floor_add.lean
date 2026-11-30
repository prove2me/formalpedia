-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.le_floor_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:04:30.193584+00:00
-- url     : https://prove2.me/submissions/3bed4b7f-2457-43fc-a79d-bda3d3751df7

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (l r s c Hm : ℕ) (sb : ℝ) (h1 : (r : ℝ) ≤ (s : ℝ) * l / ((l : ℝ) - 1) ^ 2 + c)
    (h2 : s ≤ Hm) (h3 : (s : ℝ) ≤ sb) :
    r ≤ ⌊min (⌊sb⌋₊ : ℝ) (Hm : ℝ) * l / ((l : ℝ) - 1) ^ 2⌋₊ + c := by
  have hs1 : (s : ℝ) ≤ (⌊sb⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor h3
  have hs2 : (s : ℝ) ≤ (Hm : ℝ) := by exact_mod_cast h2
  have hmin : (s : ℝ) ≤ min (⌊sb⌋₊ : ℝ) (Hm : ℝ) := le_min hs1 hs2
  have hq : 0 ≤ (l : ℝ) / ((l : ℝ) - 1) ^ 2 := by positivity
  have h4 : (s : ℝ) * l / ((l : ℝ) - 1) ^ 2 ≤ min (⌊sb⌋₊ : ℝ) (Hm : ℝ) * l / ((l : ℝ) - 1) ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hmin hq
  by_cases hrc : r ≤ c
  · omega
  · have h5 : r - c ≤ ⌊min (⌊sb⌋₊ : ℝ) (Hm : ℝ) * l / ((l : ℝ) - 1) ^ 2⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by omega : c ≤ r)]
      linarith
    omega
end Formalism.MainNotions.WachCoordinates.Br
