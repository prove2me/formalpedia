-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.algHom_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:29:04.624264+00:00
-- url     : https://prove2.me/submissions/3801e446-8d3e-4bf7-9884-6a68849e54b3

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_55.hex_9f.Thm_UpperTheory_V_UnitaryThreeInertia_aeval_weight
import Theorems.hex_8b.hex_cf.Thm_GlobalTheory_algHom_sub_aeval_truncTotal_mem
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_f5.hex_74.Thm_GlobalTheory_eq_of_forall_sub_mem_ideal_pow
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {A : Type} [CommRing A] [Algebra O A] (J : Ideal A) [IsHausdorff J A]
    (f f' : MvPowerSeries σ O →ₐ[O] A) (t : Aˣ) (hf : ∀ i, f (X i) ∈ J)
    (h : ∀ i, f' (X i) = ((t ^ w i : Aˣ) : A) * f (X i)) {j : ℤ} {G : MvPowerSeries σ O} (hG : G ∈ wtPart O w j) :
    f' G = ((t ^ j : Aˣ) : A) * f G := by
  refine GlobalTheory.eq_of_forall_sub_mem_ideal_pow J fun n => ?_
  have h1 := GlobalTheory.algHom_sub_aeval_truncTotal_mem f hf n G
  have h2 := GlobalTheory.algHom_sub_aeval_truncTotal_mem f' (J := J) (fun i => h i ▸ J.mul_mem_left _ (hf i)) n G
  simp only [h] at h2
  rw [aeval_weight w _ t j _ fun d hd => by rw [coeff_truncTotal_eq_ite, hG d hd, ite_self]] at h2
  have := sub_mem h2 (Ideal.mul_mem_left _ ((t ^ j : Aˣ) : A) h1)
  convert this using 1
  ring
end UpperTheory.V.UnitaryThreeInertia
