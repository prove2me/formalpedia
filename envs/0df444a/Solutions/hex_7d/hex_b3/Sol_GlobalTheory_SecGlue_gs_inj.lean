-- Prove2me | solution 1 for GlobalTheory.SecGlue.gs_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:53:37.969504+00:00
-- url     : https://prove2.me/submissions/f855932b-be26-4bf9-a80b-3d968d254e55

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_24.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueGlueSectionsPrincipalCover
import Theorems.hex_e0.hex_67.Thm_GlobalTheory_SecGlue_gs_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open TopologicalSpace
open GlobalTheory GlobalTheory.SecGlue
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.SecGlue
theorem _root_.solution (r : Z ⟶ X) [IsOpenImmersion r] (z : Z) {U V : X.Opens} (h : r z ∈ U) (h' : r z ∈ V)
    {a : Γ(X, U)} {b : Γ(X, V)} (e : gs r z U a = gs r z V b) :
    gs (𝟙 X) (r z) U a = gs (𝟙 X) (r z) V b := by
  rw [gs_id r z U h, gs_id r z V h'] at e
  exact (ConcreteCategory.bijective_of_isIso (r.stalkMap z)).1 e
end GlobalTheory.SecGlue
