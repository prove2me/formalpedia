-- Prove2me | solution 1 for GlobalTheory.DieudonneSandwich.exists_unit_of_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:36:33.316196+00:00
-- url     : https://prove2.me/submissions/4b2541e7-014b-44c3-8fdc-02e4e618ca35

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
open GlobalTheory GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
namespace GlobalTheory.DieudonneSandwich
theorem _root_.solution {O X : Type*} [CommRing O] [AddCommGroup X] [Module O X]
    (e : O ≃ₗ[O] X) (x : X) (hx : ∀ y, ∃ c : O, y = c • x) : ∃ u : Oˣ, x = (u : O) • e 1 := by
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨c, hc⟩ := hx (e 1)
  rw [← map_smul, e.injective.eq_iff, smul_eq_mul] at hc
  refine ⟨(IsUnit.of_mul_eq_one_right c hc.symm).unit, ?_⟩
  rw [IsUnit.unit_spec, ← map_smul, smul_eq_mul, mul_one]
end GlobalTheory.DieudonneSandwich
