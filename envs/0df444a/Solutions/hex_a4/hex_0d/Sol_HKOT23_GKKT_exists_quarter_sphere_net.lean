-- Prove2me | solution 1 for HKOT23.GKKT.exists_quarter_sphere_net
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:34:35.765167+00:00
-- url     : https://prove2.me/submissions/632b8d38-2b51-4de1-b7f3-4df0cf223717

import Mathlib
import Theorems.hex_ee.hex_0f.Thm_HKOT23_GKKT_quarter_separated_card
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped Function ENNReal
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ N : Finset E, (∀ z ∈ N, ‖z‖=1) ∧
      (∀ y : E, ‖y‖=1 → ∃ z ∈ N, ‖y-z‖ ≤ 1/4) ∧
      N.card ≤ 9^finrank ℝ E := by
  classical
  let P : ℕ → Prop := fun m => ∃ N : Finset E,
    (∀ z ∈ N, ‖z‖=1) ∧
    (∀ c ∈ N, ∀ d ∈ N, c ≠ d → 1/4 ≤ ‖c-d‖) ∧ N.card=m
  have hP0 : P 0 := ⟨∅,by simp⟩
  obtain ⟨N,hunit,hsep,hcard⟩ := Nat.findGreatest_spec
    (Nat.zero_le (9^finrank ℝ E)) hP0
  have hbound := HKOT23.GKKT.quarter_separated_card N (fun z hz => (hunit z hz).le) hsep
  refine ⟨N,hunit,?_,hbound⟩
  intro y hy
  by_contra! hfar
  have hyN : y ∉ N := by
    intro h
    have := hfar y h
    norm_num at this
  have hunit' : ∀ z ∈ insert y N, ‖z‖=1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hy
    · exact hunit z hz
  have hsep' : ∀ c ∈ insert y N, ∀ d ∈ insert y N, c ≠ d → 1/4 ≤ ‖c-d‖ := by
    intro c hc d hd hcd
    rcases Finset.mem_insert.mp hc with hcy | hcN
    · subst c
      rcases Finset.mem_insert.mp hd with hdy | hdN
      · exact (hcd hdy.symm).elim
      · exact (hfar d hdN).le
    · rcases Finset.mem_insert.mp hd with hdy | hdN
      · subst d
        rw [norm_sub_rev]
        exact (hfar c hcN).le
      · exact hsep c hcN d hdN hcd
  have hbound' := HKOT23.GKKT.quarter_separated_card (insert y N) (fun z hz => (hunit' z hz).le) hsep'
  have hP : P (insert y N).card := ⟨insert y N,hunit',hsep',rfl⟩
  have H := Nat.le_findGreatest hbound' hP
  rw [Finset.card_insert_of_notMem hyN,hcard] at H
  omega
