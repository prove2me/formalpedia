-- Prove2me | solution 1 for Nikodym.LowerBound.eq_top_of_isHomogeneous_of_X_sub_C_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:56:33.978751+00:00
-- url     : https://prove2.me/submissions/f1cf85e3-a09a-48d3-8243-679876dfc6fb

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_f0.hex_fb.Thm_Nikodym_LowerBound_eq_top_of_C_mem

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) {i : σ} {c : K} (hc : c ≠ 0)
    (h : X i - C c ∈ J) : J = ⊤ := by
  have h0 := homogeneousComponent_mem_of_mem hJ h 0
  rw [homogeneousComponent_zero, coeff_sub, coeff_zero_X, coeff_zero_C, zero_sub] at h0
  exact eq_top_of_C_mem (neg_ne_zero.mpr hc) h0
end Nikodym.LowerBound
