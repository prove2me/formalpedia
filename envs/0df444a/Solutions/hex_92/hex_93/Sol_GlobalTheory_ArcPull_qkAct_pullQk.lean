-- Prove2me | solution 1 for GlobalTheory.ArcPull.qkAct_pullQk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:19.956022+00:00
-- url     : https://prove2.me/submissions/ede506fd-b11c-4788-a97f-04048c6fbb92

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Theorems.hex_5b.hex_25.Thm_GlobalTheory_ArcPull_pullGt_gtSmul
import Theorems.hex_6c.hex_ef.Thm_GlobalTheory_ArcPull_equiv_pullQk
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_TorusExt_qkAct_iff
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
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
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X] {oa : D.OAct O}
    {oa' : D'.OAct O} (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y)
    (ho : ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left) {a : O} {p r : QkPt D F k}
    (h : QkAct oa a p r) : QkAct oa' a (pullQk hD hG hF hB hB' p) (pullQk hD hG hF hB hB' r) := by
  have e : qkSmul hB' hG oa' a (pullQk hD hG hF hB hB' p) = pullQk hD hG hF hB hB' (qkSmul hB hG oa a p) :=
    qk_ext (hD.xe.injective (by
      show hD.xe (a • hD.xe.symm p.y) = hD.xe (hD.xe.symm (a • p.y))
      rw [hx, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])) (pullGt_gtSmul hD hG hF hx ho a p.g).symm
  rw [qkAct_iff hB' hG, e, equiv_pullQk]
  exact (qkAct_iff hB hG oa _ _ _).1 h
end GlobalTheory.ArcPull
