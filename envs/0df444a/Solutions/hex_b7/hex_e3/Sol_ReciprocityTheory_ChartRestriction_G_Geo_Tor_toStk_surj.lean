-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.toStk_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:43:41.738183+00:00
-- url     : https://prove2.me/submissions/6d3f0d10-e07b-4c5f-b0a7-3b803bb58e8c

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {F : Type} [Field F] {X : Scheme.{0}} {M : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (y : Sp F) : Function.Surjective (toStk y) := by
  intro t
  obtain ⟨V, hyV, s, rfl⟩ := TopCat.Presheaf.germ_exist (Sp F).presheaf t
  have hV : (⊤ : (Sp F).Opens) ≤ V := by
    intro x _
    have hx : x = y := by
      let x' : PrimeSpectrum F := x
      let y' : PrimeSpectrum F := y
      have e : x' = y' := PrimeSpectrum.ext ((Ideal.eq_bot_of_prime x'.asIdeal).trans (Ideal.eq_bot_of_prime y'.asIdeal).symm)
      exact e
    exact hx ▸ hyV
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom ((Sp F).presheaf.map (homOfLE hV).op s), ?_⟩
  simp only [toStk]
  simp
  exact TopCat.Presheaf.germ_res_apply (Sp F).presheaf (homOfLE hV) y trivial s
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
