-- Prove2me | solution 1 for GlobalTheory.DieudonneSandwich.exists_equiv_constDlogT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:39:06.738272+00:00
-- url     : https://prove2.me/submissions/fb60211e-29f1-4ae8-a3ed-4fbfe798b5bd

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.DieudonneSandwich
theorem _root_.solution :
    ∃ e : O ≃ₗ[O] (const p O).dual.omega, e 1 = constDlogT p O := by
  have hb : Bijective (omegaMap _ (PDivGroup.mu p O) (PDivGroup.mu p O).bidual.inv) :=
    bijective_iff_has_inverse.2 ⟨omegaMap _ _ (PDivGroup.mu p O).bidual.hom,
      fun x => by rw [← LinearMap.comp_apply, ← omegaMap_comp, Iso.hom_inv_id, omegaMap_id]; rfl,
      fun x => by rw [← LinearMap.comp_apply, ← omegaMap_comp, Iso.inv_hom_id, omegaMap_id]; rfl⟩
  refine ⟨muOmegaEquiv p O ≪≫ₗ LinearEquiv.ofBijective _ hb, ?_⟩
  exact congrArg (omegaMap _ (PDivGroup.mu p O) (PDivGroup.mu p O).bidual.inv) (one_smul O _)
end GlobalTheory.DieudonneSandwich
