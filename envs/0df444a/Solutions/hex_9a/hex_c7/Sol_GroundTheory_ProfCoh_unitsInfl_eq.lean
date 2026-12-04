-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsInfl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:46.301488+00:00
-- url     : https://prove2.me/submissions/6c1104f3-ec9b-44a9-9053-628964b85a8c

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
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    unitsInfl K F M n = (galQuotientCohomologyIso K F M n).hom ≫
      GroundTheory.GroupCoh.inflation (galUnits.{u} K M) (galFixing K F M) n := by
  have hhom : (galQuotientCohomologyIso K F M n).hom = groupCohomology.map
      (galQuotientEquiv K F M : Gal(M/K) ⧸ galFixing K F M →* Gal(F/K))
      (Rep.ofHom ⟨(unitsInvariantsEquivTower K F M).toLinearMap, fun g => by
        obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
        refine LinearMap.ext fun x => Subtype.ext (additive_units_ext ?_)
        exact AlgEquiv.restrictNormal_commutes σ F ((Additive.toMul (α := Fˣ) x : Fˣ) : F)⟩ :
        Rep.res (galQuotientEquiv K F M : Gal(M/K) ⧸ galFixing K F M →* Gal(F/K))
          (galUnits.{u} K F) ⟶ (galUnits.{u} K M).quotientToInvariants (galFixing K F M)) n := rfl
  rw [hhom, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext σ x
    rfl
  · rfl
end GroundTheory.ProfCoh
