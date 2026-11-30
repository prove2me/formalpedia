-- Prove2me | solution 1 for GlobalTheory.DieudonneSandwich.exists_dual_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:36:05.193007+00:00
-- url     : https://prove2.me/submissions/6e79c922-a500-45c4-9d83-431085ba7a97

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_epsPairing_smul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
open GlobalTheory GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.DieudonneSandwich
theorem _root_.solution [IsDomain O] {ε : PreTilt O p} (hε : IsPrimitiveSystem ε)
    {G : PDivGroup p O} (hG : Bijective (pairing G O).flip) {h : ℕ}
    (e : G.Tate ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) :
    ∃ χ : Fin h → G.dual.Tate, (∀ i t, pairing G O t (χ i) = e t i • epsTate hε) ∧
      ∀ χ', χ' = ∑ i, epsPairing hε G (e.symm (Pi.single i 1)) χ' • χ i := by
  choose χ hχ using fun i : Fin h => hG.2
    (LinearMap.toSpanSingleton ℤ_[p] _ (epsTate hε) ∘ₗ LinearMap.proj i ∘ₗ e.toLinearMap)
  have h1 : ∀ i t, pairing G O t (χ i) = e t i • epsTate hε := fun i t =>
    LinearMap.congr_fun (hχ i) t
  refine ⟨χ, h1, fun χ' => hG.1 (LinearMap.ext fun t => ?_)⟩
  have ht : t = ∑ i, e t i • e.symm (Pi.single i 1) := by
    apply e.injective
    rw [map_sum]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change pairing G O t χ' = pairing G O t _
  rw [map_sum]
  conv_lhs => rw [ht, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, h1, LinearMap.smul_apply, ← epsPairing_smul hε, smul_comm]
end GlobalTheory.DieudonneSandwich
