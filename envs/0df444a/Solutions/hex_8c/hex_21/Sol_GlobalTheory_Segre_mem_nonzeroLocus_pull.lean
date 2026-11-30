-- Prove2me | solution 1 for GlobalTheory.Segre.mem_nonzeroLocus_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:14:43.109051+00:00
-- url     : https://prove2.me/submissions/9e6660ac-1b2b-4849-9e50-92946de4f3fa

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Theorems.hex_0a.hex_51.Thm_GlobalTheory_Segre_gs_compat
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {B Y Y' : Scheme.{0}}
namespace GlobalTheory.Segre
theorem _root_.solution {P : LB Y} (s : LB.Sec P) {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z)
    {k : P.ι} (hk : r z ∈ P.U k) : r z ∈ nonzeroLocus s ↔ IsUnit (gs r z _ (s.f k)) := by
  rw [mem_nonzeroLocus, gs_stalkMap r z _ hk, isUnit_map_iff]
  refine ⟨fun ⟨l, hl, u⟩ => ?_, fun u => ⟨k, hk, u⟩⟩
  rw [gs_compat s (𝟙 Y) (r z) hk hl]
  exact (Units.isUnit _).mul u
end GlobalTheory.Segre
