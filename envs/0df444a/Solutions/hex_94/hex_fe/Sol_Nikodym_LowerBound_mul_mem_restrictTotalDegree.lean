-- Prove2me | solution 1 for Nikodym.LowerBound.mul_mem_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:50:11.599126+00:00
-- url     : https://prove2.me/submissions/d515f963-2135-459c-bf76-720a0690e077

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t e : ℕ} {f g : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) (hg : g.totalDegree ≤ e) :
    g * f ∈ restrictTotalDegree (Fin d) K (t + e) := by
  rw [mem_restrictTotalDegree_iff] at hf ⊢
  have := totalDegree_mul g f
  omega
end Nikodym.LowerBound
