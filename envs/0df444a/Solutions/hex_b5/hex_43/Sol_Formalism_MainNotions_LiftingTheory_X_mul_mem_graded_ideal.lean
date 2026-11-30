-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.X_mul_mem_graded_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:02.343981+00:00
-- url     : https://prove2.me/submissions/a0b2d733-e497-440a-ad4b-5fa6fe2548e1

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (ϖ : O) (k : ℕ) (f : PowerSeries O) (hf : f ∈ gradedIdeal ϖ k) :
    X * f ∈ gradedIdeal ϖ (k + 1) := by
  intro j
  cases j with
  | zero =>
    rw [coeff_zero_X_mul]
    exact Ideal.zero_mem _
  | succ j =>
    rw [coeff_succ_X_mul]
    have := hf j
    rwa [show k + 1 - (j + 1) = k - j by omega]
end Formalism.MainNotions.LiftingTheory
