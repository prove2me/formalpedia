-- Prove2me | solution 1 for Formalism.L2.Pj.FrCov.Rl.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:39.118715+00:00
-- url     : https://prove2.me/submissions/ab5ae399-43d9-4270-9576-34b157ebfcef

import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
import Theorems.hex_0c.hex_66.Thm_Formalism_L2_Pj_FrCov_pm_ext
import Theorems.hex_29.hex_83.Thm_Formalism_L2_Pj_FrCov_bc_val
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_dd.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_scal_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FrCov
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
variable (hS' : Out.SecBaseChangeAnySt) (hT : Out.SecTwistSt) {R T T' : Type} [CommRing R] [Algebra c.F R] [CommRing T]
  [Algebra c.F T] [CommRing T'] [Algebra c.F T']
variable {y : FrPt Xo c R} {a : R →ₐ[c.F] T} {M M' N : Mx Dw T} {t t' r : T} {z z' : FrPt Xo c T} {w : FrPt Xo c T'}
include hS' hT
namespace Formalism.L2.Pj.FrCov
namespace Rl
theorem _root_.solution (h : Rl y a M t z) (h' : Rl y a M' t' z) : M = M' ∧ t = t' := by
  refine ⟨funext fun τ => funext fun i => ((bc hS' hT a y).basis τ _
    (show IsTanAt (spMap a.toRingHom ≫ y.x) _ from h.1 ▸ z.tan τ i) (z.eig τ i)).unique (h.2.1 τ i) (h'.2.1 τ i), ?_⟩
  obtain ⟨hx, -, pm, s₁, f₁, v₁⟩ := h
  obtain ⟨-, -, pm', s₂, f₂, v₂⟩ := h'
  obtain rfl : pm = pm' := pm_ext (f₁.trans f₂.symm) (s₁.trans s₂.symm)
  obtain ⟨s, hs, g⟩ := bc_val hS' hT pm hx s₁ f₁
  exact (g z.s).unique ((scal_eq_iff _ _ _ _).2 fun i p hp => by rw [hs i p hp, v₁ i p hp])
    ((scal_eq_iff _ _ _ _).2 fun i p hp => by rw [hs i p hp, v₂ i p hp])
end Rl
end Formalism.L2.Pj.FrCov
