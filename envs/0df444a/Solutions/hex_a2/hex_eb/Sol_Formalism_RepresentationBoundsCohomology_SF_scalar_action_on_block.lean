-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.scalar_action_on_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:01:41.117928+00:00
-- url     : https://prove2.me/submissions/81f386ac-10c4-4da0-858a-cfdb377326ff

import Definitions.hex_15.hex_fc.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_SurjectionRankOneIdempotent
import Definitions.hex_50.hex_81.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Normal
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.ringDataObjects
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (O : Type) [CommRing O] (A : Type) [Ring A] [Algebra O A] (M : Type) [AddCommGroup M] [Module A M]
    [Module O M] [IsScalarTower O A M] (E : A) (δO : O) (hE : ∀ m : M, E • m = δO • m)
    (hsc : ∀ c : A, ∃ y : O, ∀ m : M, c • m = y • m) : ScalarActionOnBlock O A M E δO := by
  refine ⟨fun c => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := hsc c
    refine ⟨y * δO, Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self δO), fun m => ?_⟩
    rw [mul_smul, hE, hy, mul_smul]
  · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    refine ⟨algebraMap O A a, fun m => ?_⟩
    rw [mul_smul, hE, algebraMap_smul, mul_smul]
end Formalism.RepresentationBoundsCohomology.SF
