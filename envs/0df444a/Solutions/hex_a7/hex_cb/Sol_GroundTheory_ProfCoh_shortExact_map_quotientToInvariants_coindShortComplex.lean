-- Prove2me | solution 1 for GroundTheory.ProfCoh.shortExact_map_quotientToInvariants_coindShortComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:17:20.028875+00:00
-- url     : https://prove2.me/submissions/a3d3400f-5e54-4b73-bfb5-477345a020be

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Theorems.hex_bd.hex_6b.Thm_GroundTheory_ProfCoh_exists_mem_invariants_map_eq
import Theorems.hex_b5.hex_39.Thm_GroundTheory_ProfCoh_coindShortComplex_shortExact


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
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (h1 : IsZero (cohomology (Rep.res N.subtype A) 1)) :
    ((coindShortComplex A).map (Rep.quotientToInvariantsFunctor k N)).ShortExact where
  mono_f := (Rep.mono_iff_injective _).2 fun x y h =>
    Subtype.ext (coindEmbedding_injective A (congrArg Subtype.val h))
  epi_g := (Rep.epi_iff_surjective _).2 fun y => by
    obtain ⟨x₂, hx₂, hg⟩ := exists_mem_invariants_map_eq
      (X := (coindShortComplex A).map (Rep.resFunctor N.subtype))
      (shortExact_map_res N (coindShortComplex_shortExact A)) h1 y.1 y.2
    exact ⟨⟨x₂, hx₂⟩, Subtype.ext hg⟩
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff_ker_sub_range]
    intro x hx
    have hrk := ((coindShortComplex_shortExact A).exact.map
      (forget₂ (Rep.{u} k G) (ModuleCat k))).moduleCat_range_eq_ker
    have hx' : x.1 ∈ LinearMap.ker
        ((coindShortComplex A).map (forget₂ (Rep.{u} k G) (ModuleCat k))).g.hom :=
      congrArg Subtype.val hx
    rw [← hrk] at hx'
    obtain ⟨a, ha⟩ := hx'
    have ha' : (coindEmbedding A).hom a = x.1 := ha
    refine ⟨⟨a, fun s => coindEmbedding_injective A ?_⟩, Subtype.ext ha'⟩
    refine (Rep.hom_comm_apply (coindEmbedding A) (s : G) a).trans ?_
    rw [ha']
    exact x.2 s
end GroundTheory.ProfCoh
