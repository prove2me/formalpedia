-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.C_mul_mem_graded_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:05.994102+00:00
-- url     : https://prove2.me/submissions/4a094490-3111-46b3-983b-30f2574fecc8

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
    C ϖ * f ∈ gradedIdeal ϖ (k + 1) := by
  intro j
  rw [coeff_C_mul]
  have h1 : ϖ * coeff j f ∈ Ideal.span {ϖ} ^ (k - j + 1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self ϖ) (hf j)
  exact Ideal.pow_le_pow_right (by omega) h1
end Formalism.MainNotions.LiftingTheory
