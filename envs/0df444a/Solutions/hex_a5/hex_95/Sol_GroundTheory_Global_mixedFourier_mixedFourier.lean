-- Prove2me | solution 1 for GroundTheory.Global.mixedFourier_mixedFourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:00.587431+00:00
-- url     : https://prove2.me/submissions/d78ae2aa-c2ae-438b-8936-739008ad04c0

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Theorems.hex_8d.hex_b0.Thm_GroundTheory_Global_mixedFourier_neg
import Theorems.hex_33.hex_3e.Thm_GroundTheory_Global_mixedFourierInv_mixedFourier


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (φ : 𝓢(mixedSpace K, ℂ)) (m : mixedSpace K) :
    mixedFourier K (mixedFourier K φ) m = φ (-m) := by
  rw [← neg_neg m, mixedFourier_neg, mixedFourierInv_mixedFourier, neg_neg]
end GroundTheory.Global
