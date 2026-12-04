-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsRes_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:16:53.766485+00:00
-- url     : https://prove2.me/submissions/c8d32387-5fa5-47e3-a716-98abb9643941

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]
omit [FiniteDimensional K M] [IsGalois K M]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    unitsRes K F M n = GroundTheory.GroupCoh.restriction (galUnits.{u} K M) (galFixing K F M) n ≫
      (galFixingCohomologyIso K F M n).inv := by
  have hinv : (galFixingCohomologyIso K F M n).inv = groupCohomology.map
      (galFixingEquiv K F M : Gal(M/F) →* galFixing K F M)
      (Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩ : Rep.res (galFixingEquiv K F M : Gal(M/F) →* _)
        (Rep.res (galFixing K F M).subtype (galUnits.{u} K M)) ⟶ galUnits.{u} F M) n := rfl
  rw [hinv, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext σ x
    rfl
  · rfl
end GroundTheory.ProfCoh
