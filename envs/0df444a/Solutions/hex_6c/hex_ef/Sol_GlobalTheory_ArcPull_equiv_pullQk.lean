-- Prove2me | solution 1 for GlobalTheory.ArcPull.equiv_pullQk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:07.413816+00:00
-- url     : https://prove2.me/submissions/2beb6f17-3879-4a31-8faf-e5b810799024

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Theorems.hex_80.hex_6f.Thm_GlobalTheory_ArcPull_pullGt_injective
import Theorems.hex_49.hex_85.Thm_GlobalTheory_ArcPull_pullQk_y
import Theorems.hex_5f.hex_a3.Thm_GlobalTheory_ArcPull_pullQk_g
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hG : GlobalFnsSt) (hF : Compat φ F)
variable (hB : D.TauBimult) (hB' : D'.TauBimult) {k : ℕ}
namespace GlobalTheory.ArcPull
theorem _root_.solution (p q : QkPt D F k) :
    QkPt.Equiv D' F (pullQk hD hG hF hB hB' p) (pullQk hD hG hF hB hB' q) ↔ QkPt.Equiv D F p q := by
  rw [equiv_iff hB, equiv_iff hB', hD.xe.surjective.exists]
  refine exists_congr fun z => and_congr ?_ ?_
  · rw [pullQk_y, pullQk_y, ← hD.xe.symm.injective.eq_iff, map_add, map_nsmul, AddEquiv.symm_apply_apply]
  · rw [pullQk_g, pullQk_g, ← pullGt_iota hD hG hF hB hB', ← map_add, (pullGt_injective hD hG hF).eq_iff]
end GlobalTheory.ArcPull
