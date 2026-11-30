-- Prove2me | solution 2 for P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:23:36.172643+00:00
-- url     : https://prove2.me/submissions/23938afd-0d4a-413f-80c4-5ce06d45f732

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_94.hex_fe.Thm_Nikodym_LowerBound_mul_mem_restrictTotalDegree

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t e : ℕ} {f g : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) (hg : g.totalDegree ≤ e) :
    f * g ∈ restrictTotalDegree (Fin d) K (t + e) := by
  rw [mul_comm]
  exact mul_mem_restrictTotalDegree hf hg
end Nikodym.LowerBound
