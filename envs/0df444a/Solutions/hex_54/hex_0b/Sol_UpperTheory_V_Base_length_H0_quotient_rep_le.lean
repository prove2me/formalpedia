-- Prove2me | solution 1 for UpperTheory.V.Base.length_H0_quotient_rep_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:39:26.783624+00:00
-- url     : https://prove2.me/submissions/0777c232-1ccb-4f17-9be8-0d1fe7693373

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_89.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_TransgOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal
open UpperTheory UpperTheory.V UpperTheory.V.Base
variable {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M]
omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [DiscreteTopology M]
namespace UpperTheory.V.Base
theorem _root_.solution (ρ : Representation R G M) (U' U : Subgroup G) [(U'.subgroupOf U).Normal] :
    Module.length R (H0 (quotRep ρ U U')) ≤ Module.length R (H0U ρ U) := by
  refine Module.length_le_of_injective
    (LinearMap.codRestrict (H0U ρ U)
      ((Representation.invariants ((ρ.comp U.subtype).comp (U'.subgroupOf U).subtype)).subtype ∘ₗ
        (H0 (quotRep ρ U U')).subtype) ?_) ?_
  · intro x g
    exact congrArg Subtype.val (x.2 (QuotientGroup.mk g))
  · intro x x' hxx
    have hv := congrArg Subtype.val hxx
    exact Subtype.ext (Subtype.ext hv)
end UpperTheory.V.Base
