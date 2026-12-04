-- Prove2me | solution 1 for GlobalTheory.BoxQk.box_isIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:36:24.065056+00:00
-- url     : https://prove2.me/submissions/4b8bd420-9cf7-457a-a393-c6ec7f8d55c9

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_BoxQk_pt_ext
import Theorems.hex_77.hex_11.Thm_GlobalTheory_BoxQk_tau_box
import Theorems.hex_75.hex_8f.Thm_GlobalTheory_BoxQk_box_val
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_1e.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isIota_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxQk
theorem _root_.solution {g' : GtPtF D' F} {g : Fin j → GtPtF D F} (h : IsBoxGtF pD F g' g) (x : D'.X)
    (hι : ∀ i, GtPtF.IsIota (pD.xe x i) (g i)) : GtPtF.IsIota x g' := by
  have hb : g'.b = cP D' _ x := pt_ext pD fun i => by
    rw [h.1, ((isIota_iff _ _).1 (hι i)).1, cPoint_pr]
  refine (isIota_iff _ _).2 ⟨hb, fun χ y J' hJ' => ?_⟩
  obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
  have e := tau_box pD hJ hJ' x χ
  rw [← hb] at e
  exact mul_left_cancel ((box_val pD hJ hJ' h χ).trans
    ((Finset.prod_congr rfl fun i _ => ((isIota_iff _ _).1 (hι i)).2 _ y J hJ).trans e.symm))
end GlobalTheory.BoxQk
