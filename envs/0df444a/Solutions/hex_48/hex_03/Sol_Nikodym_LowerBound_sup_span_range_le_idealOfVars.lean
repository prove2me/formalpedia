-- Prove2me | solution 1 for Nikodym.LowerBound.sup_span_range_le_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:22:58.760626+00:00
-- url     : https://prove2.me/submissions/8df7ae15-fb28-4748-8ed6-9494fe4bca11

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_03.hex_90.Thm_Nikodym_LowerBound_IsHomogeneous_mem_pow_idealOfVars
import Theorems.hex_d7.hex_3d.Thm_Nikodym_LowerBound_le_idealOfVars_of_isHomogeneous_of_ne_top
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1) :
    J ⊔ Ideal.span (Set.range y) ≤ idealOfVars (Fin n) K := by
  refine sup_le (le_idealOfVars_of_isHomogeneous_of_ne_top hJ hJh) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  simpa using IsHomogeneous.mem_pow_idealOfVars (hy i)
end Nikodym.LowerBound
