-- Prove2me | solution 1 for Nikodym.LowerBound.monomial_mem_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:45:17.11805+00:00
-- url     : https://prove2.me/submissions/31c66cdd-2807-474f-97a2-525b7865e290

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {α : Fin d →₀ ℕ} (hα : α.degree ≤ t) (a : K) :
    (monomial α a : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by
  rw [mem_restrictTotalDegree_iff]
  exact (totalDegree_monomial_le α a).trans hα
end Nikodym.LowerBound
