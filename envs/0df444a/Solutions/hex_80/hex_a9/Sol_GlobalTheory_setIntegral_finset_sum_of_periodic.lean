-- Prove2me | solution 1 for GlobalTheory.setIntegral_finset_sum_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:20.98702+00:00
-- url     : https://prove2.me/submissions/c0cc1320-dbb9-4bec-8e9c-9e7d95a13f6d

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSum
import Theorems.hex_69.hex_0f.Thm_GlobalTheory_latticeMean_eq
import Theorems.hex_06.hex_4a.Thm_GlobalTheory_latticeMean_finset_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)), IsLat M → ∀ (D : Set (Fl g)), IsAddFundamentalDomain M D volume → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {ι : Type} (s : Finset ι) (ψ : ι → Fl g → V), (∀ i ∈ s, Continuous (ψ i)) → (∀ i ∈ s, ∀ l ∈ M, ∀ x, ψ i (x + l) = ψ i x) → ∫ x in D, ∑ i ∈ s, ψ i x = ∑ i ∈ s, ∫ x in D, ψ i x := by
  intro g M hM D hD V _ _ _ ι s ψ hc hp
  obtain ⟨hdisc, hlat⟩ := hM
  have key : ∀ f : Fl g → V, (∀ l ∈ M, ∀ x, f (x + l) = f x) →
      ∫ x in D, f x = (ZLattice.covolume M volume) • latticeMean M f := by
    intro f hf
    rw [latticeMean_eq M volume hD hf, smul_smul,
      mul_inv_cancel₀ (ZLattice.covolume_pos M volume).ne', one_smul]
  rw [key _ (fun l hl x => Finset.sum_congr rfl fun i hi => hp i hi l hl x),
    latticeMean_finset_sum M s hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => (key _ (hp i hi)).symm
end GlobalTheory
