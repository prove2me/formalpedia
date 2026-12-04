-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_coprime_smul_cohomology_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:37.840489+00:00
-- url     : https://prove2.me/submissions/fb482f11-f5cb-4cfa-b52c-3f2b377d8f5e

import Mathlib
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_c7.hex_2e.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule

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
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
omit [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (M : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep M]
    (ℓ : ℕ) (hM : ∀ m : M.V, ∃ N : ℕ, N.Coprime ℓ ∧ N • m = 0) (n : ℕ) (x : cohomology M n) :
    ∃ N : ℕ, N.Coprime ℓ ∧ N • x = 0 := by
  classical
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective M n x
  set c := cochainOf M (cocycleι M n z) with hc
  have hlc : IsLocallyConstant c := (cocycleι M n z : locallyConstantCochains M n).2
  have hfin : (Set.range c).Finite := hlc.range_finite
  choose N hNc hNm using hM
  refine ⟨∏ m ∈ hfin.toFinset, N m, Nat.Coprime.prod_left fun m _ => hNc m, ?_⟩
  have hz : (∏ m ∈ hfin.toFinset, N m) • z = 0 := by
    apply cocycleι_injective
    apply cochainOf_injective
    rw [map_nsmul, map_zero, cochainOf_zero]
    funext g
    have hmem : c g ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨g, rfl⟩
    change (∏ m ∈ hfin.toFinset, N m) • c g = 0
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N hmem
    rw [hd, mul_comm, ← smul_smul, hNm, smul_zero]
  rw [← map_nsmul, hz, map_zero]
end GroundTheory.ProfCoh
