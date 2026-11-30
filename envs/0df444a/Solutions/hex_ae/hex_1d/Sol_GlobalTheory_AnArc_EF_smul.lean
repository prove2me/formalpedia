-- Prove2me | solution 1 for GlobalTheory.AnArc.EF_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T12:12:18.733372+00:00
-- url     : https://prove2.me/submissions/4543732f-d1d3-47aa-9092-2e6b9096a88c

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Theorems.hex_96.hex_11.Thm_GlobalTheory_AnArc_Ef_FLam
import Theorems.hex_52.hex_78.Thm_GlobalTheory_AnArc_EF_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
attribute [instance] AnArc.acg AnArc.free AnArc.fin AnArc.mod AnArc.discrete
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
namespace GlobalTheory.AnArc
theorem _root_.solution (a : O) (v v' : A.La) : A.EF (a • v) v' = A.EF v (star a • v') := by
  simp [EF_apply, Ef_FLam]
end GlobalTheory.AnArc
