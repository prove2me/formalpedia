-- Prove2me | solution 1 for GroundTheory.ProfCoh.galUnitsZ_inflation_two_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:16.774954+00:00
-- url     : https://prove2.me/submissions/b1b6a43d-3412-4988-869f-9687d270e10e

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Theorems.hex_1f.hex_68.Thm_P2M_GroundTheory_ProfCoh_inflation_H2__eq_zero_iff_0619baa182d2
import Theorems.hex_54.hex_5a.Thm_GroundTheory_ProfCoh_galUnits_inflation_two_injective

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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenNormalSubgroup Gal(L/K)) :
    Function.Injective (inflation (galUnitsZ K L) U 2).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using H2_induction_on with
  | h z =>
  obtain ⟨f, hf, hfz⟩ := (inflation_H2π_eq_zero_iff _ U z).1 hx
  let z' : cocycles₂ ((galUnits.{0} K L).quotientToInvariants (U : Subgroup Gal(L/K))) :=
    ⟨fun p => ⟨(z p : Additive Lˣ), (z p).2⟩, (mem_cocycles₂_iff _).2 fun g h j => by
      induction g using QuotientGroup.induction_on with
      | H g =>
        apply Subtype.ext
        have e := congrArg Subtype.val ((mem_cocycles₂_iff z).1 z.2 (g : Gal(L/K) ⧸ (U : Subgroup Gal(L/K))) h j)
        exact e⟩
  have h' : (inflation (galUnits.{0} K L) U 2).hom (H2π _ z') = 0 :=
    (inflation_H2π_eq_zero_iff _ U z').2 ⟨f, hf, fun g h => hfz g h⟩
  rw [← map_zero (inflation (galUnits.{0} K L) U 2).hom] at h'
  have h0 := galUnits_inflation_two_injective U h'
  obtain ⟨F, hF⟩ := (H2π_eq_zero_iff z').1 h0
  rw [H2π_eq_zero_iff]
  refine ⟨fun q => ⟨(F q : Additive Lˣ), (F q).2⟩, ?_⟩
  funext p
  obtain ⟨q, q'⟩ := p
  induction q using QuotientGroup.induction_on with
  | H g =>
    have e := congrArg Subtype.val (congrFun hF ((g : Gal(L/K) ⧸ (U : Subgroup Gal(L/K))), q'))
    exact Subtype.ext e
end GroundTheory.ProfCoh
