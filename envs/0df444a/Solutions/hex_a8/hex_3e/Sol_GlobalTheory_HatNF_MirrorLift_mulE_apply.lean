-- Prove2me | solution 1 for GlobalTheory.HatNF.MirrorLift.mulE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:04.304713+00:00
-- url     : https://prove2.me/submissions/0fef4a7d-9d43-4708-97f7-d6f5346bf188

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Theorems.hex_80.hex_c5.Thm_GlobalTheory_HatNF_MirrorLift_good_mul
import Theorems.hex_1b.hex_fb.Thm_CCRuleCW_good_mul
import Theorems.hex_3b.hex_4a.Thm_Formalism_FourierDecayAlt_P_Fr3_hat_apply
import Theorems.hex_36.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_good0
import Theorems.hex_88.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good0
import Theorems.hex_21.hex_f2.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_good_mul
import Theorems.hex_38.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_good0
import Theorems.hex_45.hex_e3.Thm_Formalism_FourierDecayAlt_P_Mx6_good0
import Theorems.hex_dc.hex_e5.Thm_Formalism_FourierDecayAlt_P_NFRO_good_mul
import Theorems.hex_c7.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_apply
import Theorems.hex_db.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx6_good0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}
namespace GlobalTheory.HatNF.MirrorLift
theorem _root_.solution (hD : IsOpen D) {φ : Q.Mx k r → ℂ} (hφ : ContDiffOn ℝ ∞ φ D) (F : (levData E 0 hD).V)
    {g : Q.Mx k r} (hg : g ∈ Q.Glev k r 0 ∩ D) :
    ((mulE E hD φ F : (levData E 0 hD).V) : Q.Mx k r → E) g = φ g • (F : Q.Mx k r → E) g := by
  unfold mulE
  rw [HatData.hat_apply (good0 hD (good_mul hD hφ))]
  exact level_restriction_apply_on _ hg
end GlobalTheory.HatNF.MirrorLift
