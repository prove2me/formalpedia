-- Prove2me | solution 1 for GlobalTheory.LKCount.OrbKProd.vol_eq_idxRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:25:21.186352+00:00
-- url     : https://prove2.me/submissions/e1de0ee2-cd80-4025-8a8b-92631d99d80b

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
namespace GlobalTheory.LKCount.OrbKProd
theorem _root_.solution (C H : Subgroup G) : vol C H = GlobalTheory.FunObj.idxRatio H C := rfl
end GlobalTheory.LKCount.OrbKProd
