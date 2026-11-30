-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__RegularPointExistence_mem_of_forall_valuationSubring_0f6b9a831e50
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:50.027844+00:00
-- url     : https://prove2.me/submissions/20c173ae-d839-4e50-94ea-1789aebbc28b

import Mathlib
import Definitions.hex_4a.hex_92.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemOfForallValuationSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.RegularPointExistence
namespace ChowFormHeightComparison₂.RegularPointExistence
theorem _root_.solution {R F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F]
    [Algebra R F] [IsFractionRing R F] {x : F}
    (h : ∀ O : ValuationSubring F, (∀ r : R, algebraMap R F r ∈ O) → x ∈ O) : ∃ a : R, algebraMap R F a = x := by
  by_contra hx
  let S : Subring F := (algebraMap R F).range
  have hxS : x ∉ S := fun hm => hx hm
  letI : Algebra R S := (algebraMap R F).rangeRestrict.toAlgebra
  haveI : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral R S :=
    ⟨fun y => RingHom.isIntegral_of_surjective _ (algebraMap R F).rangeRestrict_surjective y⟩
  haveI : IsIntegrallyClosedIn S F := isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {y} hy => by
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_trans (R := R) y hy)
    exact ⟨⟨y, a, ha⟩, rfl⟩⟩
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxS
  exact hxV (h V fun r => hV ⟨r, rfl⟩)
end ChowFormHeightComparison₂.RegularPointExistence
