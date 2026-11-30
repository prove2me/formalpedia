-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:37.352023+00:00
-- url     : https://prove2.me/submissions/acf733e4-5645-4269-974f-746b0d68b997

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_nonzeroLocus_eq_of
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
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Y' Z : Scheme.{0}}
open LBGerm
variable {M : LB Y}
namespace GlobalTheory
theorem _root_.solution (c : Γ(Y, ⊤)) (s : M.Sec) :
    nonzeroLocus (DVR.SecOps.secScale c s) = Y.basicOpen c ⊓ nonzeroLocus s := by
  refine nonzeroLocus_eq_of _ _ (fun y hy => exists_chart_of_mem_nonzeroLocus hy.2) fun y k hk => ?_
  have e : gs (𝟙 Y) y _ ((DVR.SecOps.secScale c s).f k) = gs (𝟙 Y) y ⊤ c * gs (𝟙 Y) y _ (s.f k) :=
    (gs_mul _ y _ hk _ _).trans (congrArg (· * _) (gs_res _ y _ hk _))
  rw [e, IsUnit.mul_iff, isUnit_gs_iff (𝟙 Y) y ⊤ trivial, ← mem_nonzeroLocus_iff_isUnit s hk]
  exact Iff.rfl
end GlobalTheory
