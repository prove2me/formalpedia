-- Prove2me | solution 2 for CrystallineSemistableComparison.GlueE.lim_smul_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:07.356175+00:00
-- url     : https://prove2.me/submissions/c8c6c0d0-bb02-4cac-80fb-f923d1c291f1

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE
theorem solution {R : Type} [CommRing R] (S : Sys.{w} R) (c : R) (x : S.lim) : (c • x).1 = fun n => c • x.1 n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
