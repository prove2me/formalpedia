-- Prove2me | solution 1 for Nikodym.LowerBound.degree_pos_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:50:54.112137+00:00
-- url     : https://prove2.me/submissions/2009a88d-38f9-421c-ac27-2cd42ea15e01

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_2e.hex_41.Thm_Nikodym_LowerBound_degree_pos_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hΔ : 0 < Δ)
    (hlow : ∀ t, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    0 < degree I :=
  degree_pos_of_eventually_bounds hΔ (Eventually.of_forall hlow) (Eventually.of_forall hup)
end Nikodym.LowerBound
