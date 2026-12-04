-- Prove2me | solution 1 for GroundTheory.Global.archExponent_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:55.657941+00:00
-- url     : https://prove2.me/submissions/9a10cf9f-c638-4636-8b42-0acca3ddda4e

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_e2.hex_6f.Thm_GroundTheory_Global_archExponent_spec
import Theorems.hex_b4.hex_72.Thm_GroundTheory_Global_archExponent_unique
import Theorems.hex_fc.hex_7c.Thm_GroundTheory_Global_toIdele_inv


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
theorem _root_.solution (w : InfinitePlace K) (χ : HeckeCharacter K) :
    archExponent w χ⁻¹ = -archExponent w χ := by
  refine archExponent_unique w χ⁻¹ fun t ↦ ?_
  rw [toIdele_inv, Circle.coe_inv, archExponent_spec, ← cpow_neg]
  push_cast
  ring_nf
end GroundTheory.Global
