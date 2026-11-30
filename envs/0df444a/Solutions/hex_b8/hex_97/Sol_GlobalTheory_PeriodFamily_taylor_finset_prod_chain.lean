-- Prove2me | solution 1 for GlobalTheory.PeriodFamily.taylor_finset_prod_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:36.41581+00:00
-- url     : https://prove2.me/submissions/7f5559d2-5a58-4f82-a6a5-9ce65a8d28a2

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorRemainderIsBigOAndTaylorFlatStatement
import Definitions.hex_2d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalPropertiesStatement
import Definitions.hex_0b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraMulOfProdEqZeroStatement
import Definitions.hex_84.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorCompChain
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_T_taylorPolynomialEvalAlgebra_formal_properties
import Theorems.hex_c4.hex_ee.Thm_GlobalTheory_T_taylorPolynomialEvalAlgebra_mul_of_prod_eq_zero
import Theorems.hex_d0.hex_d7.Thm_GlobalTheory_constantCoeff_taylorPts
import Theorems.hex_1a.hex_10.Thm_GlobalTheory_curryPts_apply
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_99.hex_80.Thm_GlobalTheory_taylorPts_const
import Theorems.hex_ea.hex_cc.Thm_GlobalTheory_taylorPts_coord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.constantCoeff_taylorPts
attribute [local simp] GlobalTheory.curryPts_apply
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.taylorPts_const
attribute [local simp] GlobalTheory.taylorPts_coord



set_option autoImplicit false
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.PeriodFamily
variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D] [Algebra ℂ D] (N : ℕ) (t : I → D)
namespace GlobalTheory.PeriodFamily
theorem _root_.solution (ht : ∀ s : Fin (N + 1) → I, ∏ a, t (s a) = 0) {ι : Type} (S : Finset ι)
    (f : ι → (I → ℂ) → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    taylor N t (fun z ↦ ∏ i ∈ S, f i z) = ∏ i ∈ S, taylor N t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (GlobalTheory.T.taylorPolynomialEvalAlgebra_formal_properties N t).2.2.1 1
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    rw [GlobalTheory.T.taylorPolynomialEvalAlgebra_mul_of_prod_eq_zero N t ht (f i) (fun z ↦ ∏ i ∈ S, f i z) (hf i)
      (Finset.analyticAt_fun_prod S fun j _ ↦ hf j), ih]
end GlobalTheory.PeriodFamily
