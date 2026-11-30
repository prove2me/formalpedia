-- Prove2me | solution 1 for Nikodym.LowerBound.degree_le_of_forall_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:33.084593+00:00
-- url     : https://prove2.me/submissions/076cee07-5c8c-43e3-96d1-a39a1215ca28

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {α : Fin d →₀ ℕ} (hα : ∀ i, α i < q) : α.degree ≤ d * (q - 1) := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, α i ≤ ∑ _i : Fin d, (q - 1) := sum_le_sum fun i _ ↦ by have := hα i; omega
    _ = d * (q - 1) := by simp
end Nikodym.LowerBound
