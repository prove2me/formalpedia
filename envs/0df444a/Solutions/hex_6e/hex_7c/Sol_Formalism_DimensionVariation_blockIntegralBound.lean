-- Prove2me | solution 1 for Formalism.DimensionVariation.blockIntegralBound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:23:14.059076+00:00
-- url     : https://prove2.me/submissions/5f29735b-0bf0-48e8-8a15-28c6d9b8ce8e

import Mathlib
import Definitions.hex_35.hex_ee.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_BlockIntegralOf
import Definitions.hex_23.hex_d8.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_HeightsoundOf
import Definitions.hex_db.hex_2e.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_GaussCoord
import Theorems.hex_87.hex_c4.Thm_Formalism_DimensionVariation_gaussianIntegralDiagonal
import Theorems.hex_15.hex_4e.Thm_Formalism_DimensionVariation_blockIntegral_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory
open scoped ComplexConjugate Real
open Formalism Formalism.DimensionVariation
namespace Formalism.DimensionVariation
theorem _root_.solution : BlockIntegral :=
  blockIntegral_of gaussianIntegralDiagonal
end Formalism.DimensionVariation
