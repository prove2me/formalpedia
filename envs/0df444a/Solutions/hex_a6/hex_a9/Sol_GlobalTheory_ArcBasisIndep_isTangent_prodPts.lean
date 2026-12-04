-- Prove2me | solution 1 for GlobalTheory.ArcBasisIndep.isTangent_prodPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:50:30.952191+00:00
-- url     : https://prove2.me/submissions/fc796f55-b7dc-4905-9e08-40181b53d458

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart hiding spMap spMap_comp
open Matrix
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
variable [IsLocalRing R] [Smooth G.hom] {g : ℕ} {v : Fin g → (epsR R ⟶ G)} (hv : IsLieBasis v)
include hv
namespace GlobalTheory.ArcBasisIndep
theorem _root_.solution (z : Fin g → R) : IsTangent (G := G) (prodPts z v) := by
  obtain ⟨n, y, hy⟩ := univChartLoc G
  exact (isTan_iff _).1 (prodPts_tan hy z v fun i => (isTan_iff _).2 (hv.1 i)).1
end GlobalTheory.ArcBasisIndep
