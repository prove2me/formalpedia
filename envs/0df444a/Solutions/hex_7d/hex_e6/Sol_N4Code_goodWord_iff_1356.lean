-- Prove2me | solution 1 for N4Code.goodWord_iff_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:18:41.187794+00:00
-- url     : https://prove2.me/submissions/eafe7a91-b6cf-40a8-80c4-c1f2857c00dd

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_4a.hex_43.Thm_N4Code_count_eq_zero_of_not_type1356
import Theorems.hex_f5.hex_a7.Thm_N4Code_goodWord_iff
import Theorems.hex_9c.hex_52.Thm_N4Code_w_i_eq_zero_of_count_zero


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6)
    (w3 w5 w6 : ℕ) (y : Word n) :
    y ∈ GoodWords C (fun i => if i = 1 then 1 else if i = 3 then w3 else
      if i = 5 then w5 else if i = 6 then w6 else 0) ↔
      w_i C 1 y = 1 ∧ w_i C 3 y = w3 ∧ w_i C 5 y = w5 ∧ w_i C 6 y = w6 := by
  let k : ℕ → ℕ := fun i => if i = 1 then 1 else if i = 3 then w3 else
    if i = 5 then w5 else if i = 6 then w6 else 0
  rw [goodWord_iff]
  constructor
  · intro h
    refine ⟨h 1 (by decide), h 3 (by decide), h 5 (by decide),
      h 6 (by decide)⟩
  · intro h
    rcases h with ⟨h1, h3, h5, h6⟩
    intro i hi
    by_cases hi1 : i = 1
    · subst i
      simpa [k] using h1
    · by_cases hi3 : i = 3
      · subst i
        simpa [k] using h3
      · by_cases hi5 : i = 5
        · subst i
          simpa [k] using h5
        · by_cases hi6 : i = 6
          · subst i
            simpa [k] using h6
          · have hc : count C i = 0 := count_eq_zero_of_not_type1356 C htypes hi1 hi3 hi5 hi6
            have hw : w_i C i y = 0 := w_i_eq_zero_of_count_zero C i y hc
            simpa [k, hi1, hi3, hi5, hi6] using hw
end N4Code
