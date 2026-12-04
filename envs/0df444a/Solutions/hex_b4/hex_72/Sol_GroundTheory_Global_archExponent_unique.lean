-- Prove2me | solution 1 for GroundTheory.Global.archExponent_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:14:51.760262+00:00
-- url     : https://prove2.me/submissions/5fe7c7de-6c88-47a4-b5d0-d002f43c0098

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_df.hex_25.Thm_GroundTheory_Global_existsUnique_cpow_of_pos_circle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) (χ : HeckeCharacter K) {τ : ℝ}
    (h : ∀ t : {x : ℝ // 0 < x}, (χ.toIdele (moduleSection w t) : ℂ) = ((t : ℝ) : ℂ) ^ ((τ : ℂ) * I)) :
    archExponent w χ = τ :=
  (existsUnique_cpow_of_pos_circle (posRealChar w χ)).unique
    (existsUnique_cpow_of_pos_circle (posRealChar w χ)).exists.choose_spec h
end GroundTheory.Global
