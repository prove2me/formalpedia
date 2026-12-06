-- Prove2me | solution 2 for GlobalTheory.HilbertSamuel.Model.exists_intGens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:32.44654+00:00
-- url     : https://prove2.me/submissions/e11d2e22-a1e7-4649-8350-0db2a61ded6a

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
namespace GlobalTheory.HilbertSamuel.Model
theorem _root_.solution : ∃ (n : ℕ) (w : Fin n → Fin G.N → F),
    Submodule.span ℤ (Set.range w) = G.lattice.restrictScalars ℤ := by
  have h : G.lattice.FG := Submodule.fg_span (Set.finite_range _)
  have : Module.Finite (𝓞 F) G.lattice := Module.Finite.iff_fg.2 h
  have : Module.Finite ℤ G.lattice := Module.Finite.trans (𝓞 F) _
  have h' : (G.lattice.restrictScalars ℤ).FG := Module.Finite.iff_fg.1 this
  exact Submodule.fg_iff_exists_fin_generating_family.1 h'
end GlobalTheory.HilbertSamuel.Model
