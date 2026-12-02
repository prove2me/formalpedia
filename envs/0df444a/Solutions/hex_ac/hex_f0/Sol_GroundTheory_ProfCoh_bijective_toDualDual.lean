-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_toDualDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:08:11.68616+00:00
-- url     : https://prove2.me/submissions/83776207-195b-4fcb-a2b2-1ce1a4ab46a1

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Theorems.hex_53.hex_78.Thm_GroundTheory_ProfCoh_finite_of_nonempty_addEquiv
import Theorems.hex_19.hex_da.Thm_GroundTheory_ProfCoh_card_dualRep_le
import Theorems.hex_66.hex_94.Thm_GroundTheory_ProfCoh_exists_dualRep_apply_ne_zero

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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable {D M : Rep.{u} (ULift.{u} ℤ) G}
namespace GroundTheory.ProfCoh
theorem _root_.solution [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Bijective (toDualDual D M).hom := by
  have : Finite D := finite_of_nonempty_addEquiv hD
  have : Finite (dualRep D M) := finite_dualRep
  have : Finite (dualRep D (dualRep D M)) := finite_dualRep
  refine Function.Injective.bijective_of_nat_card_le ?_
    ((card_dualRep_le hD).trans (card_dualRep_le hD))
  rw [injective_iff_map_eq_zero]
  intro m hm
  by_contra hne
  obtain ⟨f, hf⟩ := exists_dualRep_apply_ne_zero hD hM hne
  exact hf (DFunLike.congr_fun hm f)
end GroundTheory.ProfCoh
