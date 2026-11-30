-- Prove2me | solution 1 for DifferentiableLines.FlagIso.exists_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:47.622911+00:00
-- url     : https://prove2.me/submissions/65f2c362-e5be-413d-bc51-24c1a8286d4a

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {S : Type} [CommRing S] [IsLocalRing S] {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (t : Sp S ⟶ X) (h : t (IsLocalRing.closedPoint S) ∈ Set.range j) : ∃ t' : Sp S ⟶ U, t' ≫ j = t :=
  ⟨IsOpenImmersion.lift j t (by
    rintro _ ⟨q, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint q).map t.continuous).mem_open j.isOpenEmbedding.isOpen_range h),
    IsOpenImmersion.lift_fac _ _ _⟩
end DifferentiableLines.FlagIso
