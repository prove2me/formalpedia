-- Prove2me | solution 1 for GroundTheory.Global.finiteZetaBound_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:58.880492+00:00
-- url     : https://prove2.me/submissions/5fc2a29f-aff7-4c79-8a2b-29697da912b7

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_ba.hex_9c.Thm_GroundTheory_Global_finiteModule_rpow_eq
import Theorems.hex_43.hex_2f.Thm_GroundTheory_Global_mem_idealFiniteAdeles_iff_ord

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
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteZetaBound L σ b = zetaTerm L σ (ordFinsupp K (ofFinite b)) := by
  unfold finiteZetaBound zetaTerm
  have hiff := mem_idealFiniteAdeles_iff_ord L b
  split_ifs with h1 h2 h2
  · rw [finiteModule_rpow_eq]
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl
end GroundTheory.Global
