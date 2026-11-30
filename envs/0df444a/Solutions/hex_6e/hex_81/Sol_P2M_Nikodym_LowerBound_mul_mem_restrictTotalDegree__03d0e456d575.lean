-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:16:30.699237+00:00
-- url     : https://prove2.me/submissions/5c547bc7-892c-4f81-a436-ae946c8fa02a

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Mathlib
import Mathlib.Tactic


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
theorem _root_.solution {t e : ℕ} {f g : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) (hg : g.totalDegree ≤ e) :
    f * g ∈ restrictTotalDegree (Fin d) K (t + e)  := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hf ⊢
  exact (MvPolynomial.totalDegree_mul f g).trans (add_le_add hf hg)



