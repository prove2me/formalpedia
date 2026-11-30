-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_add_finrank_comap_subtype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:49:57.587605+00:00
-- url     : https://prove2.me/submissions/9f4a81f4-6b1b-4057-bb8d-7e605dca7e53

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_79.hex_d0.Thm_P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    homHilbert J t +
      finrank K ((J.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) =
      finrank K (homogeneousSubmodule σ K t) :=
  finrank_map_mkₐ_add_finrank_comap_subtype J _
end Nikodym.LowerBound
