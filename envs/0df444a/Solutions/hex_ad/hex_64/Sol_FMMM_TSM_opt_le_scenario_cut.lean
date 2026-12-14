-- Prove2me | solution 1 for FMMM.TSM.opt_le_scenario_cut
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:25.935022+00:00
-- url     : https://prove2.me/submissions/dc54a9a3-a687-4871-9dbc-df6009ac9b4e

import Mathlib
import Definitions.hex_72.hex_eb.Def_FMMM_TSM_IsMaxTwoMatching
import Definitions.hex_e0.hex_ee.Def_FMMM_TSM_realOPT
import Definitions.hex_af.hex_27.Def_FMMM_TSM_cutAds
import Definitions.hex_30.hex_7e.Def_FMMM_TSM_cutImps
import Definitions.hex_6e.hex_f2.Def_FMMM_TSM_aStarDelta

open FMMM.TSM

theorem solution {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (E F : Finset (A × J)) (hF : IsMaxTwoMatching E F) (ω : Fin (Fintype.card J) → J) :
    realOPT E ω ≤ (Finset.univ.filter (fun t => ω t ∈ cutImps E F)).card +
      (Finset.univ \ cutAds E F).card + (aStarDelta E F ω).card := by
  classical
  -- The covering argument works for any cut, independently of maximality.
  clear hF
  unfold realOPT
  apply Finset.sup_le
  intro M hM
  obtain ⟨hEdge, hAd, hDraw⟩ := (Finset.mem_filter.mp hM).2
  rw [← Finset.card_filter_add_card_filter_not (s := M) (fun p => ω p.2 ∈ cutImps E F),
    Nat.add_assoc]
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p hp q hq
      exact hDraw p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
  · refine le_trans ?_ (Finset.card_union_le _ _)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpM, ht⟩ := Finset.mem_filter.mp hp
      by_cases ha : p.1 ∈ cutAds E F
      · have he := hEdge p hpM
        have hCross : (p.1, ω p.2) ∈ eDelta E F :=
          Finset.mem_filter.mpr ⟨he, ha, ht⟩
        exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨_, hCross, rfl⟩, p.2, ht, he⟩))
      · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩))
    · intro p hp q hq
      exact hAd p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
