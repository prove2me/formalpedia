-- Prove2me | solution 1 for exists_goodDyadicNets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:25.592144+00:00
-- url     : https://prove2.me/submissions/442cb888-3aa7-40ce-8af1-f2287611047d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_8b.hex_70.Thm_dyadicScale_succ
import Theorems.hex_d2.hex_ff.Thm_exists_enet_subset_from_half


set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {D : ℝ} (hD : 0 < D) :
    Nonempty (GoodDyadicNets s D hD hs) := by
  -- For each k, use exists_enet_subset_from_half with eps = dyadicScale D k
  -- This gives an eps-net inside s with cardinality ≤ coveringNumber(eps/2)
  -- Since eps/2 = dyadicScale D k / 2 = dyadicScale D (k+1), we get the bound
  have h : ∀ k, ∃ t : Finset A, IsENet t (dyadicScale D k) s ∧ (t : Set A) ⊆ s ∧
      (t.card : WithTop ℕ) ≤ coveringNumber (dyadicScale D k / 2) s := by
    intro k
    exact exists_enet_subset_from_half (dyadicScale_pos hD k) hs hsne
  choose nets hnets using h
  -- Convert the cardinality bound from dyadicScale D k / 2 to dyadicScale D (k+1)
  have hcard_bound : ∀ k, (nets k).card ≤ (coveringNumber (dyadicScale D (k + 1)) s).untop
      (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs)) := by
    intro k
    have hbound := (hnets k).2.2
    -- dyadicScale D (k+1) = dyadicScale D k / 2
    rw [← dyadicScale_succ] at hbound
    -- Now hbound : nets k .card ≤ coveringNumber (dyadicScale D (k+1)) s
    have hfin : coveringNumber (dyadicScale D (k + 1)) s < ⊤ :=
      coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs
    have hne : coveringNumber (dyadicScale D (k + 1)) s ≠ ⊤ := ne_top_of_lt hfin
    rw [← WithTop.coe_untop _ hne] at hbound
    exact WithTop.coe_le_coe.mp hbound
  exact ⟨⟨⟨nets, fun k => (hnets k).1, fun k => (hnets k).2.1⟩, hcard_bound⟩⟩
