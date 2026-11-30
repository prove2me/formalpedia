-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:46:59.262245+00:00
-- url     : https://prove2.me/submissions/c3dbf654-8ddf-4633-afb8-67d9663c2c19

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_17.hex_29.Thm_Nikodym_LowerBound_coeff_quotDim_affineHilbertPoly_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution
    (hlow : ∀ t, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).coeff (quotDim I) = (Δ : ℚ) / (quotDim I).factorial :=
  coeff_quotDim_affineHilbertPoly_of_eventually_bounds (Eventually.of_forall hlow)
    (Eventually.of_forall hup)
end Nikodym.LowerBound
