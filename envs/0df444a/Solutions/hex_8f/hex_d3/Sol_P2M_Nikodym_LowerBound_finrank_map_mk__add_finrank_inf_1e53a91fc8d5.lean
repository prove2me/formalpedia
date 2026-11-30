-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_inf_1e53a91fc8d5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:49:33.738371+00:00
-- url     : https://prove2.me/submissions/8849fa22-f585-4e4e-9489-f9b9d4eba55e

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_79.hex_d0.Thm_P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal A) (V : Submodule K A) [Module.Finite K V] :
    finrank K (V.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
      finrank K ↥(J.restrictScalars K ⊓ V) = finrank K V := by
  rw [← finrank_map_mkₐ_add_finrank_comap_subtype J V,
    ← (Submodule.comapSubtypeEquivOfLe (inf_le_right : J.restrictScalars K ⊓ V ≤ V)).finrank_eq,
    Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
end Nikodym.LowerBound
