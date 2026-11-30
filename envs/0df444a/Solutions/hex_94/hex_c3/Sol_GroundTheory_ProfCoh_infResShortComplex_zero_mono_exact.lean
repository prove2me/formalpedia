-- Prove2me | solution 1 for GroundTheory.ProfCoh.infResShortComplex_zero_mono_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:30.645242+00:00
-- url     : https://prove2.me/submissions/73aaeeb3-ff5b-4af2-a945-456bec027c99

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Theorems.hex_a8.hex_f4.Thm_GroundTheory_ProfCoh_cohomologyInfl_one_injective
import Theorems.hex_29.hex_75.Thm_GroundTheory_ProfCoh_exists_cohomologyInfl_one_eq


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    Mono (infResShortComplex A N 0).f ∧ (infResShortComplex A N 0).Exact := by
  refine ⟨(ModuleCat.mono_iff_injective _).2 (cohomologyInfl_one_injective A N), ?_⟩
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro h hh
  exact exists_cohomologyInfl_one_eq A N h hh
end GroundTheory.ProfCoh
