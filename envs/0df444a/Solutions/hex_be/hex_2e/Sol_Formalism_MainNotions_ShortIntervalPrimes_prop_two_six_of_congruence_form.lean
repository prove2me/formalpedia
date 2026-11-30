-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.prop_two_six_of_congruence_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:55:57.115241+00:00
-- url     : https://prove2.me/submissions/337d72b2-a990-483e-b9a1-bbc33f904f78

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField Filter Topology MeasureTheory
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (D : D7) (x eps c : ℝ) (h : PropTwoSixThinScales D x eps c) : Conclusion6 D x eps c :=
  fun ⟨_, hr⟩ => h hr.2.1
end Formalism.MainNotions.ShortIntervalPrimes
