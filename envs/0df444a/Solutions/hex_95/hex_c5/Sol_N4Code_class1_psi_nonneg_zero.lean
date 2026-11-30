-- Prove2me | solution 1 for N4Code.class1_psi_nonneg_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:20.143757+00:00
-- url     : https://prove2.me/submissions/e96dddc4-7350-42f5-861f-bc2f0dcc52ea

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_46.hex_ac.Thm_N4Code_class1_alpha5_sum_zero

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h0 : count C 3 = 0) :
    Psi C t d ≥ 0 := by
  have h5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) = 0 :=
    class1_alpha5_sum_zero C t d hd htypes h1 hcol hpar35 hpar36 hpar53 h35 h36 htotal h0
  unfold Psi
  have h5z : (∑ i ∈ Finset.Icc 0 (d - 1), (alpha5 C t i : ℤ)) = 0 := by
    exact_mod_cast h5
  rw [h5z]
  simp
  exact_mod_cast (Nat.zero_le (∑ i ∈ Finset.Icc 1 d, alpha3 C t i))
end N4Code
