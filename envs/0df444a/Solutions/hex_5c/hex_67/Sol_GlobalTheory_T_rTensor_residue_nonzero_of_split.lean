-- Prove2me | solution 1 for GlobalTheory.T.rTensor_residue_nonzero_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:02.599779+00:00
-- url     : https://prove2.me/submissions/c898f77e-49db-4b16-91a2-827190822a0e

import Mathlib
import Definitions.hex_0c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplit
import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplitStatement
import Theorems.hex_2c.hex_b8.Thm_GlobalTheory_rTensor_reduction_ne_zero_of_form_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O R k : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Field k] [Module.Free ℤ O] [Module.Finite ℤ O]
    (ρ₀ : R →+* k), (∀ x, ρ₀ x = 0 → x ∈ IsLocalRing.maximalIdeal R) → ∀ (e : R ⊗[ℤ] O)
    (f : R ⊗[ℤ] O →ₗ[R] R), f e = 1 → ρ₀.toIntAlgHom.toLinearMap.rTensor O e ≠ 0 := by
  first | exact @GlobalTheory.rTensor_reduction_ne_zero_of_form_eq_one | exact GlobalTheory.rTensor_reduction_ne_zero_of_form_eq_one | (intros; apply GlobalTheory.rTensor_reduction_ne_zero_of_form_eq_one <;> assumption)
end _root_.GlobalTheory.T
