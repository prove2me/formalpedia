-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkYOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:42:23.048558+00:00
-- url     : https://prove2.me/submissions/332e73d7-c148-4373-8080-9f5325df5c8d

import Definitions.hex_72.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsG
import Definitions.hex_03.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GammaYOf
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Definitions.hex_66.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsLiftPt
import Theorems.hex_5f.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_lift_pt
import Theorems.hex_dc.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_qk_over
import Theorems.hex_42.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_good_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hM : MulNSt) : QkYOntoSt := by
  intro R _ _ _ D hB F _ _ _ n hn y
  obtain ⟨h₁, -, h₂, -⟩ := hM _ D.P n hn
  obtain ⟨b, hb⟩ := exists_lift_pt (mulA D.P.A n).left (cP D (TF (R := R) F) y).left
  obtain ⟨J, hJ⟩ := good_pt D.P.isLB (default : PrimeSpectrum F)
  let b' : TF (R := R) F ⟶ D.P.A := Over.homMk b (by
    rw [← Over.w (mulA D.P.A n), ← Category.assoc, hb]; exact Over.w _)
  obtain ⟨q, hq, -⟩ := exists_qk_over (F := F) hJ hB hn y b' (Over.OverMorphism.ext (by
    rw [← hb, ← Category.comp_id b', ← MonObj.comp_pow]; rfl))
  exact ⟨q, hq⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
