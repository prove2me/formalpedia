-- Prove2me | solution 1 for GlobalTheory.ClassFin.tensor_eq_zero_of_forall_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:21.949799+00:00
-- url     : https://prove2.me/submissions/4d4ef5e3-1e1f-41c3-96c8-4537b2eecfc2

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatComponentMemRatPolysVanishingOnMatrixSetStatement
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfContractions
import Definitions.hex_03.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPts
import Theorems.hex_45.hex_c9.Thm_GlobalTheory_CoefficientContraction_eq_zero_of_contractions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (t : V ⊗[ℚ] W)
    (h : ∀ m : W →ₗ[ℚ] ℚ, TensorProduct.rid ℚ V (LinearMap.lTensor V m t) = 0) : t = 0 := by
  first
  | exact @_root_.GlobalTheory.CoefficientContraction.eq_zero_of_contractions
  | exact _root_.GlobalTheory.CoefficientContraction.eq_zero_of_contractions
  | (apply _root_.GlobalTheory.CoefficientContraction.eq_zero_of_contractions <;> assumption)
  | (intros; apply _root_.GlobalTheory.CoefficientContraction.eq_zero_of_contractions <;> assumption)
  | (intros; apply @_root_.GlobalTheory.CoefficientContraction.eq_zero_of_contractions <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.CoefficientContraction.eq_zero_of_contractions ..)
end GlobalTheory.ClassFin
