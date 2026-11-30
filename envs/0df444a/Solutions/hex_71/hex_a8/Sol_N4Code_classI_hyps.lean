-- Prove2me | solution 1 for N4Code.classI_hyps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:58:37.115481+00:00
-- url     : https://prove2.me/submissions/24b07f7f-6379-414d-8aeb-269e12e6cdd7

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : ClassI C) :
    (∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) ∧
    (Even (count C 5) ↔ Even (count C 6)) ∧
    (Even (count C 3) ↔ Even (count C 6)) ∧
    (Even (count C 5) ↔ Even (count C 3)) ∧
    totalCounts C {1, 3, 5, 6} = n := by
  rcases h with ⟨_hodd1, hpar, htotal⟩
  have htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6 := by
    intro u
    exact types_1356_of_totalCounts C htotal u
  have hpar35 : Even (count C 5) ↔ Even (count C 6) := by
    rcases hpar with hEven | hOdd
    · exact ⟨fun _ => hEven.2.2, fun _ => hEven.2.1⟩
    · constructor
      · intro h5; exact False.elim ((Nat.not_even_iff_odd.mpr hOdd.2.1) h5)
      · intro h6; exact False.elim ((Nat.not_even_iff_odd.mpr hOdd.2.2) h6)
  have hpar36 : Even (count C 3) ↔ Even (count C 6) := by
    rcases hpar with hEven | hOdd
    · exact ⟨fun _ => hEven.2.2, fun _ => hEven.1⟩
    · constructor
      · intro h3; exact False.elim ((Nat.not_even_iff_odd.mpr hOdd.1) h3)
      · intro h6; exact False.elim ((Nat.not_even_iff_odd.mpr hOdd.2.2) h6)
  have hpar53 : Even (count C 5) ↔ Even (count C 3) := by
    rcases hpar with hEven | hOdd
    · exact ⟨fun _ => hEven.1, fun _ => hEven.2.1⟩
    · constructor
      · intro h5; exact False.elim ((Nat.not_even_iff_odd.mpr hOdd.2.1) h5)
      · intro h3; exact False.elim ((Nat.not_even_iff_odd.mpr hOdd.1) h3)
  exact ⟨htypes, hpar35, hpar36, hpar53, htotal⟩
end N4Code
