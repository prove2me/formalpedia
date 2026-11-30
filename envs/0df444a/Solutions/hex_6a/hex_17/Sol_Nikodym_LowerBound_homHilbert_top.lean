-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:50:27.015329+00:00
-- url     : https://prove2.me/submissions/8abfc307-105d-49c0-95fc-077dd0434ba3

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) : homHilbert (⊤ : Ideal (MvPolynomial σ K)) t = 0 := by
  haveI : Subsingleton (MvPolynomial σ K ⧸ (⊤ : Ideal (MvPolynomial σ K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  rw [homHilbert]
  exact Module.finrank_zero_of_subsingleton
end Nikodym.LowerBound
