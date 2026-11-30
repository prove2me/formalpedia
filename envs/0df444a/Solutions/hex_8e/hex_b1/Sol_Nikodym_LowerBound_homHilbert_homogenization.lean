-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:12:08.833724+00:00
-- url     : https://prove2.me/submissions/02f84d53-1546-4e6c-b973-7e66bf5c2b1a

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_02.hex_39.Thm_Nikodym_LowerBound_map_dehomEquiv_comap_homogenization
import Theorems.hex_8c.hex_28.Thm_Nikodym_LowerBound_homHilbert_add_finrank_comap_subtype
import Theorems.hex_79.hex_d0.Thm_P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) : homHilbert (homogenization I) t = hilbert I t := by
  have h1 := homHilbert_add_finrank_comap_subtype (homogenization I) t
  have h2 := finrank_map_mkₐ_add_finrank_comap_subtype I (restrictTotalDegree (Fin d) K t)
  have h3 : finrank K (homogeneousSubmodule (Fin (d + 1)) K t) =
      finrank K (restrictTotalDegree (Fin d) K t) :=
    (dehomEquiv t).finrank_eq
  have h4 : finrank K (((homogenization I).restrictScalars K).comap
        (homogeneousSubmodule (Fin (d + 1)) K t).subtype) =
      finrank K ((I.restrictScalars K).comap (restrictTotalDegree (Fin d) K t).subtype) := by
    rw [← map_dehomEquiv_comap_homogenization I t, LinearEquiv.finrank_map_eq]
  change _ = finrank K ((restrictTotalDegree (Fin d) K t).map (Ideal.Quotient.mkₐ K I).toLinearMap)
  omega
end Nikodym.LowerBound
