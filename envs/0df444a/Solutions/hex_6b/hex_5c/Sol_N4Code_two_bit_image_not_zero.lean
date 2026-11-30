-- Prove2me | solution 1 for N4Code.two_bit_image_not_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:51.094126+00:00
-- url     : https://prove2.me/submissions/4411fd89-7876-4d10-a2ce-2edfaab26912

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_db.hex_5d.Thm_N4Code_col356_pair
import Theorems.hex_99.hex_ff.Thm_N4Code_flip_col356_pair
import Theorems.hex_3f.hex_95.Thm_N4Code_colVal_two_bit


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (ρ : Equiv (Fin 4) (Fin 4)) (b : Bool) (i : ℕ)
    (hi : i = 3 ∨ i = 5 ∨ i = 6) : actType ρ b i ≠ 0 := by
  intro h
  have hsrc : ∃ p q : Fin 4, p ≠ q ∧
      ((if b then flipCol (col356 i) else col356 i) = fun j : Fin 4 => j = p ∨ j = q) := by
    by_cases hb : b = true
    · rcases (flip_col356_pair i hi) with ⟨p, q, hpq, hc⟩
      refine ⟨p, q, hpq, ?_⟩
      simpa [hb] using hc
    · rcases (col356_pair i hi) with ⟨p, q, hpq, hc⟩
      refine ⟨p, q, hpq, ?_⟩
      simpa [hb] using hc
  rcases hsrc with ⟨p, q, hpq, hc⟩
  have h2 : ∃ p' q' : Fin 4, p' ≠ q' ∧
      (rowPermute ρ (if b then flipCol (col356 i) else col356 i) = fun j : Fin 4 => j = p' ∨ j = q') := by
    refine ⟨ρ.symm p, ρ.symm q, ?_, ?_⟩
    · intro h'
      exact hpq (ρ.symm.injective h')
    · funext j
      have hv1 : ρ j = p ↔ j = ρ.symm p := (Equiv.eq_symm_apply ρ (x := p) (y := j)).symm
      have hv2 : ρ j = q ↔ j = ρ.symm q := (Equiv.eq_symm_apply ρ (x := q) (y := j)).symm
      simp [rowPermute, hc, hv1, hv2]
  have hcv := colVal_two_bit (rowPermute ρ (if b then flipCol (col356 i) else col356 i)) h2
  unfold actType at h
  rcases hcv with h3 | h5 | h6 | h9 | h10 | h12 <;> omega
end N4Code
