-- Prove2me | solution 1 for N4Code.count0_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:03.866873+00:00
-- url     : https://prove2.me/submissions/1b729ee7-4d64-4470-b6ca-fd9d11f50d49

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_45.hex_b5.Thm_N4Code_col0_of_colVal_zero
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_52.hex_4f.Thm_N4Code_rowPermute_col0


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (_hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t)) :
    count C 0 ≤ count C' 0 := by
  rw [count_eq_card C 0, count_eq_card C' 0]
  have hsub : (Finset.univ.filter fun t : Fin n => colVal (C t) = 0).image p ⊆
      Finset.univ.filter fun u : Fin n => colVal (C' u) = 0 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have hcv : colVal (C t) = 0 := (Finset.mem_filter.mp ht).2
    have hc0 : C t = col0 := col0_of_colVal_zero hcv
    have hf : f t = false := by
      by_cases hb : f t = true
      · exfalso
        have hcv' := hC'.1 (p t)
        have hc : C' (p t) = rowPermute ρ (flipCol col0) := by
          simp [hh t, hb, hc0]
        have hcv15 : colVal (rowPermute ρ (flipCol col0)) = 15 := by
          have hf0 : flipCol col0 = col15 := by funext k; simp [flipCol, col0, col15]
          rw [hf0]
          have hr : rowPermute ρ col15 = col15 := by funext k; simp [rowPermute, col15]
          rw [hr]
          decide
        rw [hc] at hcv'
        rcases hcv' with h0 | h3 | h5 | h6 <;> omega
      · by_cases hb0 : f t = true
        · exfalso
          exact hb hb0
        · cases h : f t <;> simp [h] at hb0 ⊢
    have heq : colVal (C' (p t)) = 0 := by
      simp [hh t, hf, hc0]
      have hf0 : rowPermute ρ col0 = col0 := rowPermute_col0 ρ
      rw [hf0]
      decide
    exact Finset.mem_filter.mpr ⟨by simp, heq⟩
  calc
    (Finset.univ.filter fun t : Fin n => colVal (C t) = 0).card =
        ((Finset.univ.filter fun t : Fin n => colVal (C t) = 0).image p).card := by
      exact (Finset.card_image_of_injective _ p.injective).symm
    _ ≤ (Finset.univ.filter fun u : Fin n => colVal (C' u) = 0).card :=
      Finset.card_le_card hsub
end N4Code
