-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.QQA.rAdj_XQQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:46:13.354765+00:00
-- url     : https://prove2.me/submissions/79bd8c92-1524-46d6-8450-d648b5af0f74

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj
import Theorems.hex_ec.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutSE_QQA_entry_operator_preserves_tests
import Theorems.hex_5d.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutSE_QQA_radIp_adj
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ContDiff InnerProductSpace ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.QQA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.QQA
theorem _root_.solution (hz : inWb k r z) (hz' : inWb k r z')
    (X : ActualOps k r z z' π π') {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (Y : ℂ)
    (a b : Fin 2) : RAdj μ (X.QQ Y a b) := by
  refine ⟨fun Ψ hΨ => entry_operator_preserves_tests X Y a b hΨ, fun Ψ hΨ => entry_operator_preserves_tests X (star Y) b a hΨ,
    fun Φ Ψ hΨ => radIp_adj hz hz' X hμ Φ Ψ hΨ Y a b, fun Φ Ψ hΨ => ?_⟩
  have h := radIp_adj hz hz' X hμ Φ Ψ hΨ (star Y) b a
  rw [star_star] at h
  exact h
end Formalism.FourierDecayAlt.P.CutSE.QQA
