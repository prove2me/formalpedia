-- Prove2me | solution 1 for GlobalTheory.TorusTangent.hasVal_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:47.308937+00:00
-- url     : https://prove2.me/submissions/582b6d1c-c128-428a-b7ca-71086a07cf63

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_TorusTangent_gm_spMap
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
variable [IsLocalRing (DualNumber A)]
omit [IsLocalRing (DualNumber A)]
namespace GlobalTheory.TorusTangent
theorem _root_.solution {ν : Out.GtPt D (epsR A)} {x : D.X} {c : Γ(Sp (DualNumber A), ⊤)ˣ} (hc : HasVal (ν.s x) c)
    {B : Type} [CommRing B] (ρ : DualNumber A →+* B) {z : Sp B} {J} (hJ : Good D.P.L z J) :
    (val (LB.pullGen D.P.L _ _ (ν.s x) (spMap ρ)) (𝟙 _) z J).val = toStkA z (ρ (valR (𝟙 _) ⊤ c.val)) := by
  rw [val_pull hJ, hc _ _ _ J hJ, Category.id_comp, ← gm_spMap ρ (𝟙 _) ⊤ le_top z c, Category.comp_id]
end GlobalTheory.TorusTangent
