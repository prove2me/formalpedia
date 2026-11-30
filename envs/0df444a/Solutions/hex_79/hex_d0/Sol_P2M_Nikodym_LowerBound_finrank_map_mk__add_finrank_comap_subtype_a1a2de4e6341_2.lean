-- Prove2me | solution 2 for P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:42:16.230827+00:00
-- url     : https://prove2.me/submissions/3b12cec8-c054-4df9-8bf1-3250f9671cfc

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_e5.hex_cd.Thm_P2M_Nikodym_LowerBound_ker_mk__toLinearMap_b3a7c36b4db6

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal A) (V : Submodule K A)
    [Module.Finite K V] :
    finrank K (V.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
      finrank K ((J.restrictScalars K).comap V.subtype) = finrank K V := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Ideal.Quotient.mkₐ K J).toLinearMap ∘ₗ V.subtype)
  rwa [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, ker_mkₐ_toLinearMap]
    at h
end Nikodym.LowerBound
