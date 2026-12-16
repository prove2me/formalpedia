-- Prove2me | solution 1 for GlobalTheory.MinorCoef.prodForm_wit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:34:13.985495+00:00
-- url     : https://prove2.me/submissions/1c0a8b07-cfd7-4cee-a7d7-641589c56e47

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
import Theorems.hex_78.hex_cd.Thm_GlobalTheory_MinorCoef_evZ_wit
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_e9.Thm_GlobalTheory_HwCoef_coef_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_cf.hex_61.Thm_GlobalTheory_Mem_RayData_coef_one
import Theorems.hex_16.hex_ad.Thm_GlobalTheory_TensIrr_prodForm_tprod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MinorCoef
variable {P Q R S : ℕ}
namespace GlobalTheory.MinorCoef
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (hS : S = Q) (h : P ≤ R) (h' : Q ≤ S) (k k' : ι → ℕ) :
    GlobalTheory.TensIrr.prodForm (V := fun _ : ι => Pol P Q R S) (fun _ => evZ (base P Q R S))
      (PiTensorProduct.tprod ℂ fun w => GlobalTheory.KFixIrr.LowMinor.wit P Q R S h h' (k w) (k' w)) = 1 := by
  subst hS
  rw [GlobalTheory.TensIrr.prodForm_tprod]
  refine Finset.prod_eq_one fun w _ => ?_
  have h1 := GlobalTheory.HwCoef.coef_one (R := R) (S := S) P (k w) 0 (k' w)
  rw [GlobalTheory.HwCoef.coef, zpow_zero, mul_one, zpow_natCast, zpow_natCast] at h1
  rw [← h1, ← evZ_wit h, Matrix.mul_one]
end GlobalTheory.MinorCoef
