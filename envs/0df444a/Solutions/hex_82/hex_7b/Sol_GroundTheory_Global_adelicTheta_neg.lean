-- Prove2me | solution 1 for GroundTheory.Global.adelicTheta_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:42.726346+00:00
-- url     : https://prove2.me/submissions/f190e334-3f7e-41ee-9e4e-09ab7c9de28b

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta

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
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (F : 𝔸[K] → ℂ) (a : IdeleGroup K) :
    adelicTheta (fun x ↦ F (-x)) a = adelicTheta F a := by
  unfold adelicTheta
  rw [← (Equiv.neg K).tsum_eq]
  refine tsum_congr fun ξ ↦ congrArg F ?_
  change -((a : 𝔸[K]) * algebraMap K 𝔸[K] (-ξ)) = (a : 𝔸[K]) * algebraMap K 𝔸[K] ξ
  rw [map_neg, mul_neg, neg_neg]
end GroundTheory.Global
