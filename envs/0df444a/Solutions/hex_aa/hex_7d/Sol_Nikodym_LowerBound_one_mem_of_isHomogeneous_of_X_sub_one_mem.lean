-- Prove2me | solution 1 for Nikodym.LowerBound.one_mem_of_isHomogeneous_of_X_sub_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:03:26.077378+00:00
-- url     : https://prove2.me/submissions/ed7712b7-85b6-47d2-9af2-fcc15529e984

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_bb.hex_73.Thm_Nikodym_LowerBound_eq_top_of_isHomogeneous_of_X_sub_C_mem

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) {i : σ} (h : X i - 1 ∈ J) :
    (1 : MvPolynomial σ K) ∈ J := by
  rw [← C_1] at h
  rw [eq_top_of_isHomogeneous_of_X_sub_C_mem hJ one_ne_zero h]
  exact Submodule.mem_top
end Nikodym.LowerBound
