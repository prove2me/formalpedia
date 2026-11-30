-- Prove2me | solution 1 for GroundTheory.Global.zetaTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:11.086134+00:00
-- url     : https://prove2.me/submissions/1000ef31-324e-4cd4-9215-d30ce67004f5

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_03.hex_55.Thm_GroundTheory_Global_zetaWeight_nonneg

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
    (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) : 0 ≤ zetaTerm L σ n := by
  unfold zetaTerm
  split_ifs
  exacts [zetaWeight_nonneg _ _, le_rfl]
end GroundTheory.Global
