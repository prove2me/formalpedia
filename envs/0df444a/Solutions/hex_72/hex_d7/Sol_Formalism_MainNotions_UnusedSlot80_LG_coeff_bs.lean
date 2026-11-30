-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.coeff_bs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:55:47.891135+00:00
-- url     : https://prove2.me/submissions/b53cea87-b85b-4d74-9b80-b8cbf9e07152

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (r : R) (k : ℕ) :
    coeff k (binomialSeries O r) = algebraMap R O (Ring.choose r k) := by
  rw [binomialSeries_coeff, Algebra.smul_def, mul_one]
end Formalism.MainNotions.UnusedSlot80.LG
