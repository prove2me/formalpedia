-- Prove2me | solution 1 for GlobalTheory.Mean4O.TieArOn.thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:57:39.769308+00:00
-- url     : https://prove2.me/submissions/7cb26f8e-e56f-4c1d-bcf7-ac4c0c87cce9

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {D : D7} {Y : ShimX D.what₂.Tau}
namespace GlobalTheory.Mean4O
namespace TieArOn
theorem _root_.solution {A : SlopeTestRemainingChoices Y} {S : Set Y.ALB} (h : TieArOn A S) (F : Type) [Nonempty F] :
    TieArOn (thickeningHeights A F) S := by
  obtain ⟨sp, nf, h₀, h⟩ := h
  refine ⟨sp, nf, h₀, fun c => ?_⟩
  obtain ⟨m, b, ⟨hι, hr, hZ⟩, hb⟩ := h c
  refine ⟨m, fun y => b y.1, ⟨hι, ?_, fun Z => ?_⟩, fun L hL => ?_⟩
  · rw [← hr]
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.1, hy, rfl⟩,
      by rintro ⟨y, hy, rfl⟩; exact ⟨(y, Classical.arbitrary F), hy, rfl⟩⟩
  · refine and_congr_right fun hs => (hZ _).trans ?_
    refine Iff.trans ?_ (iff_of_eq (congrArg Dense (Set.image_image b Prod.fst (show Set (Y.Pt × F) from Z))))
    exact and_iff_right (by rintro _ ⟨y, hy, rfl⟩; exact hs hy)
  · obtain ⟨X', i, q, π, hπ, H, n, d, hq, s, hd, hd0, hn, h₁, h₂, h₃, h₄, h₅⟩ := hb L hL
    exact ⟨X', i, q, π, hπ, H, n, d, hq, s, hd, hd0, hn, h₁, h₂, h₃, h₄, fun y hy => h₅ y.1 hy⟩
end TieArOn
end GlobalTheory.Mean4O
