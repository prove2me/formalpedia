-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:02:10.86346+00:00
-- url     : https://prove2.me/submissions/801b422b-6656-4ae0-b8cc-08ae0d205a75

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Mathlib.Tactic


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]
theorem _root_.solution (J : Ideal A) (V : Submodule K A)
    [Module.Finite K V] :
    finrank K (V.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
      finrank K ((J.restrictScalars K).comap V.subtype) = finrank K V  := by
  have h := LinearMap.finrank_range_add_finrank_ker ((Ideal.Quotient.mkₐ K J).toLinearMap.comp V.subtype)
  have h1 : LinearMap.range ((Ideal.Quotient.mkₐ K J).toLinearMap.comp V.subtype) = V.map (Ideal.Quotient.mkₐ K J).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h2 : LinearMap.ker ((Ideal.Quotient.mkₐ K J).toLinearMap.comp V.subtype) = (J.restrictScalars K).comap V.subtype := by
    ext x
    simp [Ideal.Quotient.eq_zero_iff_mem]
  rw [h1, h2] at h
  exact h



