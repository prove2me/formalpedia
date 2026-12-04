-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_rootsOfUnity_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:42:37.389263+00:00
-- url     : https://prove2.me/submissions/c57707f8-7e52-4dee-a2be-604a0349a916

import Mathlib
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_8a.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
attribute [local instance 2000] Rep.hV2
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : (p : K) ≠ 0) :
    Nat.card (rootsOfUnity p Ksep) = p := by
  have : NeZero (p : Ksep) := ⟨by
    rw [← map_natCast (algebraMap K Ksep)]
    exact (map_ne_zero_iff _ (algebraMap K Ksep).injective).2 hp⟩
  have : NeZero p := .of_neZero_natCast Ksep
  have : IsSepClosed Ksep := ‹IsSepClosure K Ksep›.sep_closed
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Ksep p
end GroundTheory.ProfCoh
