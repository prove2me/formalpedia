-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:11.447423+00:00
-- url     : https://prove2.me/submissions/7f42a5fb-23ef-42d1-a8d9-207caa378876

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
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
open NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.IdeleGroup
theorem solution (w : InfinitePlace K) (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) : infiniteProj w (finiteEmbedding v x) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
