-- Prove2me | solution 1 for GlobalTheory.FockKill.conj_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:42.760961+00:00
-- url     : https://prove2.me/submissions/f21a1118-844b-498a-bd3e-4b6c31140db4

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroupStatement
import Definitions.hex_ac.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowersStatement
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilled
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.FockKill
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis
open scoped Real Classical
variable {m n : ℕ} {G B : Matrix (Fin n) (Fin n) ℂ} {H s B' W : Matrix (Fin m) (Fin m) ℂ} {δ : Fin m → ℂ}
namespace GlobalTheory.FockKill
theorem _root_.solution (hs : s * s = 1) (hW : s * W = -(W * s)) (t : ℝ) :
    s * NormedSpace.exp (t • W) = NormedSpace.exp ((-t) • W) * s := by
  have hi : s⁻¹ = s := Matrix.inv_eq_left_inv hs
  have e : (-t) • W = s * (t • W) * s⁻¹ := by
    rw [hi, Matrix.mul_smul, Matrix.smul_mul, hW, Matrix.neg_mul, Matrix.mul_assoc, hs, Matrix.mul_one, smul_neg,
      neg_smul]
  rw [e, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ hs), hi, Matrix.mul_assoc _ s, hs, Matrix.mul_one]
end GlobalTheory.FockKill
