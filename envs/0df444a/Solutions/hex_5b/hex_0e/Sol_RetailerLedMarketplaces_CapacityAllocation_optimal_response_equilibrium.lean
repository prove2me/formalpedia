-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.optimal_response_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:07.456438+00:00
-- url     : https://prove2.me/submissions/cfcf74b5-9447-4640-a134-c995de84e1f3

import Theorems.hex_86.hex_e2.Thm_RetailerLedMarketplaces_CapacityAllocation_pricing_continuation
import Theorems.hex_29.hex_d4.Thm_RetailerLedMarketplaces_CapacityAllocation_seller_entry
import Theorems.hex_bb.hex_83.Thm_RetailerLedMarketplaces_CapacityAllocation_profit_decomposition
import Theorems.hex_df.hex_a6.Thm_RetailerLedMarketplaces_CapacityAllocation_cdf_quantile
import Theorems.hex_e2.hex_bd.Thm_Bathtub_exists_max_setLIntegral

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section
attribute [local instance] Classical.propDecidable

open RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (hsteer : 1 / 2 ≤ p.lam)
    (d : ProductLaw p.c) (k : ℝ) :
    (∀ e : Set ℝ, MeasurableSet e → e ⊆ Ici p.c → ∃ a : Set ℝ, RetailerOptimal p d k e a) ∧
    ∀ a : Set ℝ, RetailerOptimal p d k (sellerEntry p) a →
      IsEquilibrium p d k (sellerEntry p) a := by
  haveI := d.probability
  have hsing := (RetailerLedMarketplaces.CapacityAllocation.cdf_quantile p d).1
  have hexist : ∀ e : Set ℝ, MeasurableSet e → e ⊆ Ici p.c →
      ∃ a : Set ℝ, RetailerOptimal p d k e a := by
    intro e he hec
    obtain ⟨hgm, hgnn, hdec⟩ :=
      RetailerLedMarketplaces.CapacityAllocation.profit_decomposition p hsteer d e he hec
    obtain ⟨a, hac, ha, hak, hopt⟩ := Bathtub.exists_max_setLIntegral d.measure hsing _ hgm
      (Ici p.c) measurableSet_Ici (ENNReal.ofReal k)
    obtain ⟨hm, hnn, hda⟩ := hdec a ha hac
    refine ⟨a, ⟨ha, hac, hak⟩, hm, hnn, fun b hb => ?_⟩
    obtain ⟨hbm, hbc, hbk⟩ := hb
    rw [(hdec b hbm hbc).2.2, hda]
    exact add_le_add le_rfl (hopt b hbc hbm hbk)
  refine ⟨hexist, fun a ha => ?_⟩
  have hse := RetailerLedMarketplaces.CapacityAllocation.seller_entry p
  refine ⟨hse.1, hse.2.1, fun v hv =>
    (RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p v hv).1, ?_⟩
  let plan : Set ℝ → Set ℝ := fun H =>
    if H = sellerEntry p then a
    else if h : MeasurableSet H ∧ H ⊆ Ici p.c then Classical.choose (hexist H h.1 h.2) else ∅
  have hplan : plan (sellerEntry p) = a := by simp [plan]
  have hst := hse.2.2.2.2.2.2.2 plan
  rw [hplan] at hst
  refine ⟨plan, hplan, ?_, hst⟩
  intro H hH hHc
  by_cases hHe : H = sellerEntry p
  · subst hHe
    simpa [plan] using ha
  · have h : MeasurableSet H ∧ H ⊆ Ici p.c := ⟨hH, hHc⟩
    simp only [plan, hHe, if_false, dif_pos h]
    exact Classical.choose_spec (hexist H h.1 h.2)
