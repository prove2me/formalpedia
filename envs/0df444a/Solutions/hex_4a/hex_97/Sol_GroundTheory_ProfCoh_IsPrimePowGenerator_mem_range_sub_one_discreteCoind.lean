-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsPrimePowGenerator.mem_range_sub_one_discreteCoind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:06:40.352778+00:00
-- url     : https://prove2.me/submissions/203173ca-c7be-4654-8b31-3970671ff9b1

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
import Theorems.hex_ba.hex_bb.Thm_GroundTheory_ProfCoh_IsPrimePowGenerator_H1Eval_surjective
import Theorems.hex_ff.hex_9c.Thm_GroundTheory_ProfCoh_primary_discreteCoind_of_primary
import Theorems.hex_a1.hex_1d.Thm_GroundTheory_ProfCoh_isZero_cohomology_discreteCoind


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
  [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} {σ : G}
namespace GroundTheory.ProfCoh
namespace IsPrimePowGenerator
theorem _root_.solution (hℓ : ℓ.Prime) (hσ : IsPrimePowGenerator ℓ σ)
    (A : Rep.{u} k G) [IsDiscreteRep A] (hA : ∀ a : A, ∃ e : ℕ, ℓ ^ e • a = 0) (c : LocallyConstant G A) :
    c ∈ LinearMap.range ((discreteCoind k G A).ρ σ - 1) := by
  have hz := isZero_cohomology_discreteCoind k G A 0
  have hs : Subsingleton (cohomology (discreteCoind k G A) 1) :=
    ModuleCat.subsingleton_of_isZero hz
  obtain ⟨x, hx⟩ := hσ.H1Eval_surjective hℓ (discreteCoind k G A)
    (primary_discreteCoind_of_primary A hA) (Submodule.Quotient.mk c)
  rw [Subsingleton.elim x 0, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at hx
  exact hx
end IsPrimePowGenerator
end GroundTheory.ProfCoh
