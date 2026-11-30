-- Prove2me | solution 1 for GlobalTheory.QkPullDirect.direct_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:24.138843+00:00
-- url     : https://prove2.me/submissions/5ba22de8-112b-4d51-bf90-66d8f4fb231e

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
import Theorems.hex_f6.hex_d7.Thm_GlobalTheory_QkPullDirect_genThrough_iff
import Theorems.hex_b5.hex_e0.Thm_GlobalTheory_QkPullDirect_isPullGtF_iff_genThrough
import Theorems.hex_49.hex_d8.Thm_P2M_GlobalTheory_QkPullDirect_gt__of_qkExt_f70b85630419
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
open GlobalTheory GlobalTheory.QkPullDirect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'}
namespace GlobalTheory.QkPullDirect
theorem _root_.solution (hD : IsPullDeg φ D D') [Algebra (FractionRing R) (FractionRing R')] {k : ℕ}
    {p : QkPt D (FractionRing R) k} {q₀ : QkPt D (FractionRing R') k}
    (h : QkExt (algebraMap (FractionRing R) (FractionRing R')) p q₀) (q : QkPt D' (FractionRing R') k) :
    (q.y = hD.xe.symm q₀.y ∧ IsPullGtF φ hD (FractionRing R') q₀.g q.g) ↔ (hD.xe q.y = p.y ∧
      q.g.b.left ≫ prOf hD = spMap (algebraMap (FractionRing R) (FractionRing R')) ≫ p.g.b.left ∧
      ∀ x, GenThrough hD.w DegPre.gtε (q.g.s x) (p.g.s (hD.xe x))
        (spMap (algebraMap (FractionRing R) (FractionRing R')))) := by
  rw [isPullGtF_iff_genThrough, hD.xe.eq_symm_apply, h.1, h.2.1]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
    genThrough_iff D.P.isLB hD.w (gtφ_of_qkExt (RingHom.comp_id _) h _) (p.g.isGen _) (q₀.g.isGen _) (h.2.2 _) _))
end GlobalTheory.QkPullDirect
