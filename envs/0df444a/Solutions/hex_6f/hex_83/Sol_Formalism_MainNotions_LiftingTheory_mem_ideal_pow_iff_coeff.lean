-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.mem_ideal_pow_iff_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:51:25.757216+00:00
-- url     : https://prove2.me/submissions/2e8fe0cf-c286-48ee-829e-8e73255784ef

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_79.hex_14.Thm_Formalism_MainNotions_LiftingTheory_pow_le_graded_ideal
import Theorems.hex_97.hex_da.Thm_Formalism_MainNotions_LiftingTheory_graded_ideal_le_pow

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
theorem _root_.solution (ϖ : O) (k : ℕ) (f : PowerSeries O) :
    f ∈ (Ideal.span {C ϖ, X} : Ideal (PowerSeries O)) ^ k ↔
      ∀ j, coeff j f ∈ Ideal.span {ϖ} ^ (k - j) :=
  ⟨fun h => pow_le_graded_ideal ϖ k h, fun h => graded_ideal_le_pow ϖ k h⟩
end Formalism.MainNotions.LiftingTheory
