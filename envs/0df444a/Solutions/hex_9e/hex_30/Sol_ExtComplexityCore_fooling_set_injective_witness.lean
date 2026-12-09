-- Prove2me | solution 1 for ExtComplexityCore.fooling_set_injective_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:40:52.077316+00:00
-- url     : https://prove2.me/submissions/1d28554a-ae0b-4b72-a9b8-5c53a0f1e438

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT
import Theorems.hex_83.hex_07.Thm_ExtComplexityCore_all_zero_of_sumFin_zero
import Theorems.hex_27.hex_02.Thm_ExtComplexityCore_exists_pos_of_sumFin_pos

open ExtComplexityCore

theorem solution {k r : Nat} (S : Fin k → Fin k → Int)
    (hdiag : ∀ i, 0 < S i i)
    (hoff : ∀ i j, i ≠ j → S i j = 0)
    (hfact : HasNonnegFact S r) :
    ∃ g : Fin k → Fin r, ∀ i j : Fin k, g i = g j → i = j := by
  rcases hfact with ⟨U, V, hU, hV, hS⟩
  have hex : ∀ i : Fin k, ∃ c : Fin r, 0 < U i c * V c i := by
    intro i
    have hpos := hdiag i
    rw [hS i i] at hpos
    exact exists_pos_of_sumFin_pos _ (fun c => Int.mul_nonneg (hU i c) (hV c i)) hpos
  refine ⟨fun i => Classical.choose (hex i), ?_⟩
  intro i j heq
  apply Classical.byContradiction
  intro hij
  let c := Classical.choose (hex i)
  have hci : 0 < U i c * V c i := Classical.choose_spec (hex i)
  have hcj : 0 < U j c * V c j := by
    have h := Classical.choose_spec (hex j)
    have hce : Classical.choose (hex j) = c := heq.symm
    rw [hce] at h
    exact h
  have hUic : 0 < U i c := by
    have h1 := hU i c; have h2 := hV c i
    by_cases hu : U i c = 0
    · rw [hu, Int.zero_mul] at hci; omega
    · omega
  have hVcj : 0 < V c j := by
    have h1 := hU j c; have h2 := hV c j
    by_cases hv : V c j = 0
    · rw [hv, Int.mul_zero] at hcj; omega
    · omega
  have hprod_pos : 0 < U i c * V c j := Int.mul_pos hUic hVcj
  have hzero := hoff i j hij
  rw [hS i j] at hzero
  have hall := all_zero_of_sumFin_zero _ (fun t => Int.mul_nonneg (hU i t) (hV t j)) hzero c
  omega
