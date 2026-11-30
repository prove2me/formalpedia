-- Prove2me | solution 1 for GroundTheory.Global.finiteZetaBound_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:02:55.538958+00:00
-- url     : https://prove2.me/submissions/cb472791-18cd-4f29-a769-d1b1687a004c

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_91.hex_52.Thm_GroundTheory_Global_ordFinsupp_ofFinite_mul
import Theorems.hex_6b.hex_c5.Thm_GroundTheory_Global_finiteZetaBound_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (σ : ℝ)
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) {w : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hw : w ∈ finiteIntegralUnits K) : finiteZetaBound L σ (b * w) = finiteZetaBound L σ b := by
  rw [finiteZetaBound_eq, finiteZetaBound_eq, ordFinsupp_ofFinite_mul b hw]
end GroundTheory.Global
