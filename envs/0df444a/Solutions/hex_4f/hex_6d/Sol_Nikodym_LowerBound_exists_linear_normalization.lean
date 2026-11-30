-- Prove2me | solution 1 for Nikodym.LowerBound.exists_linear_normalization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:15:48.849294+00:00
-- url     : https://prove2.me/submissions/b9f123a9-ec76-4b1e-bd91-e6a2375d2a52

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_40.hex_2a.Thm_Nikodym_LowerBound_isHomogeneous_span_range
import Theorems.hex_b8.hex_7e.Thm_Nikodym_LowerBound_pow_idealOfVars_le_of_quotDim_eq_zero
import Theorems.hex_5b.hex_f4.Thm_Nikodym_LowerBound_exists_linear_forms_quotDim_sup_eq_zero
import Theorems.hex_27.hex_e4.Thm_Nikodym_LowerBound_aeval_injective_of_pow_idealOfVars_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] (J : Ideal (MvPolynomial (Fin n) K)) (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    ∃ y : Fin (quotDim J) → MvPolynomial (Fin n) K,
      (∀ i, (y i).IsHomogeneous 1) ∧
      Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
        MvPolynomial (Fin (quotDim J)) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J) ∧
      ∃ N : ℕ, idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y) := by
  obtain ⟨y, hy, h0⟩ := exists_linear_forms_quotDim_sup_eq_zero (quotDim J) J hJ hJh le_rfl
  obtain ⟨N, hN⟩ :=
    pow_idealOfVars_le_of_quotDim_eq_zero (hJh.sup (isHomogeneous_span_range hy)) h0
  exact ⟨y, hy, aeval_injective_of_pow_idealOfVars_le hJ hJh le_rfl hy hN, N, hN⟩
end Nikodym.LowerBound
