-- Prove2me | solution 2 for GlobalTheory.LKCount.OrbKProd.vol_eq_idxRatio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:39.446571+00:00
-- url     : https://prove2.me/submissions/bc96ee13-7fdd-4571-9542-300efc33d24c

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMul
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd
variable {G : Type} [Group G]
theorem solution (C H : Subgroup G) : vol C H = GlobalTheory.FunObj.idxRatio H C := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
