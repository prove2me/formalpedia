-- Prove2me | solution 1 for GroundTheory.ProfCoh.kummerModNHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:05.629915+00:00
-- url     : https://prove2.me/submissions/e6ad8841-65a0-4bfa-ad15-6261c4dade06

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
import Theorems.hex_d4.hex_da.Thm_P2M_GroundTheory_ProfCoh_range_lsmul_eq_ker___c85aef1cd407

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
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
namespace GroundTheory.ProfCoh
theorem _root_.solution (i : ℕ) : Function.Injective (kummerModNHom N hS i) := by
  change Function.Injective ((LinearMap.range (LinearMap.lsmul ℤ
    (cohomology (Rep.res N.subtype O) i) (n : ℤ))).liftQ
    (kummerResδ N hS i).toIntLinearMap
    (range_lsmul_le_ker_δ N hS i))
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
  exact range_lsmul_eq_ker_δ N hS i
end GroundTheory.ProfCoh
