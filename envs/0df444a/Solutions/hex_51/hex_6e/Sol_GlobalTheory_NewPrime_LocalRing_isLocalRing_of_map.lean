-- Prove2me | solution 1 for GlobalTheory.NewPrime.LocalRing.isLocalRing_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:07:26.406716+00:00
-- url     : https://prove2.me/submissions/a75047b5-e253-4798-8b12-62cf6772654e

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
import Theorems.hex_ab.hex_7d.Thm_GlobalTheory_NewPrime_LocalRing_isUnit_of_map_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing
namespace GlobalTheory.NewPrime.LocalRing
theorem _root_.solution {A L : Type} [CommRing A] [Finite A] [CommRing L] [IsDomain L]
    (ψ : A →+* L) (h : ∀ x, ψ x = 0 → IsNilpotent x) : IsLocalRing A := by
  have : Nontrivial A := ψ.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : ψ a = 0
  · right
    refine isUnit_of_map_ne_zero ψ h ?_
    rw [map_sub, map_one, ha, sub_zero]
    exact one_ne_zero
  · exact Or.inl (isUnit_of_map_ne_zero ψ h ha)
end GlobalTheory.NewPrime.LocalRing
