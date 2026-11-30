-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.aeval_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:26.602877+00:00
-- url     : https://prove2.me/submissions/258f5a53-b16a-4ea6-8028-7755d717f403

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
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
theorem _root_.solution {A : Type} [CommRing A] [Algebra O A] (z : σ → A) (t : Aˣ) (j : ℤ) (p : MvPolynomial σ O)
    (hp : ∀ d, Finsupp.weight w d ≠ j → p.coeff d = 0) :
    MvPolynomial.aeval (fun i => ((t ^ w i : Aˣ) : A) * z i) p = ((t ^ j : Aˣ) : A) * MvPolynomial.aeval z p := by
  classical
  have key : ∀ (s : Finset σ) (g : σ → ℤ), t ^ (∑ i ∈ s, g i) = ∏ i ∈ s, t ^ g i := by
    intro s g
    refine Finset.induction_on s (by simp) ?_
    intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = j := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hd) (hp d hne)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [mul_pow]
  rw [Finsupp.prod_mul]
  have ht : (d.prod fun i k => ((t ^ w i : Aˣ) : A) ^ k) = ((t ^ j : Aˣ) : A) := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum, key, Units.coe_prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, nsmul_eq_mul, mul_comm]
  rw [ht]
  ring
end UpperTheory.V.UnitaryThreeInertia
