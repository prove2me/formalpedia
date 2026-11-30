-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.det_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:10:07.682169+00:00
-- url     : https://prove2.me/submissions/7222bf9a-b71b-4631-86e8-39b190f0cbfa

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_37.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_TJM_apply
import Theorems.hex_7c.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx8_MJT_apply
import Theorems.hex_d9.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx8_smulJ_apply
import Theorems.hex_85.hex_2a.Thm_Formalism_FourierDecayAlt_P_Qx8_qE_det
import Theorems.hex_6c.hex_d5.Thm_Formalism_FourierDecayAlt_P_Qx8_ctx_of
import Theorems.hex_d8.hex_d6.Thm_Formalism_FourierDecayAlt_P_Qx8_ME_det
import Theorems.hex_82.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx8_rep_ME
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Topology Formalism.YangianSpanCharacter.T
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (hCS : ChainStep) (hRM : ResMem) (hFO : FamOps) (hP : TPreservesFF) (hT : TLinLoc)
    (hz : inWb k r z) (hz' : inWb k r z') (l : Fin r) (q : ℂ → ℂ) (hdet : DetOn k r z z' π π' l.succ q)
    {D : Set (Mx k r)} (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → (Wq →L[ℂ] Wp)}
    (hJ : J ∈ FFl k r z z' π π' l.castSucc D) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {g₁ : Mx k r} (hg₁ : g₁ ∈ Glev k r l.succ)
    (hx : w1 k r l c₀ * g₁ ∈ D) (Y : ℂ) (c d : Fin 2) :
    (tL k r z z' l.castSucc (Y + 1) 0 c (tL k r z z' l.castSucc Y 1 d J) (w1 k r l c₀ * g₁) -
      tL k r z z' l.castSucc (Y + 1) 1 c (tL k r z z' l.castSucc Y 0 d J) (w1 k r l c₀ * g₁) =
        (q Y * epsJ c d) • J (w1 k r l c₀ * g₁)) ∧
    (tL k r z z' l.castSucc Y c 0 (tL k r z z' l.castSucc (Y + 1) d 1 J) (w1 k r l c₀ * g₁) -
      tL k r z z' l.castSucc Y c 1 (tL k r z z' l.castSucc (Y + 1) d 0 J) (w1 k r l c₀ * g₁) =
        (q Y * epsJ c d) • J (w1 k r l c₀ * g₁)) := by
  have C := ctx_of hRM hz hz' l hD
  have fam : ∀ F ∈ FFl k r z z' π π' l.castSucc D, FamFF k r z z' π π' l.succ (DcOf l D) (res1 k r l F) :=
    fun F hF => (hRM Wp Wq k r z z' π π' l D hz hz' hD F hF).2
  have tF : ∀ (Y : ℂ) (a b : Fin 2), ∀ F ∈ FFl k r z z' π π' l.castSucc D,
      tL k r z z' l.castSucc Y a b F ∈ FFl k r z z' π π' l.castSucc D :=
    fun Y a b F hF => hP Wp Wq k r z z' π π' l.castSucc D Y a b hz hz' hD F hF
  have key : ∀ (Y : ℂ) (a b : Fin 2) (F : Mx k r → (Wq →L[ℂ] Wp)) (hF : F ∈ FFl k r z z' π π' l.castSucc D),
      cutF C (res1 k r l (tL k r z z' l.castSucc Y a b F)) (fam _ (tF Y a b F hF)) =
        ME C hFO hP hT l Y a b (cutF C (res1 k r l F) (fam F hF)) := by
    intro Y a b F hF
    apply FamV_ext
    intro x hx
    rw [cutF_apply C _ _ hx, hCS Wp Wq k r z z' π π' l D Y a b hz hz' hD F hF x.1 hx.1.1 x.2 hx.2 hx.1.2]
    exact (rep_ME C hFO hP hT l Y a b _ (fam F hF) _ (fun y hy => (cutF_apply C _ (fam F hF) hy).symm)).2 x hx
  have hM := ME_det C hFO hP hT l q (qE_det C hP hT q hdet)
  set x₀ : XX k r := (fun _ => c₀, g₁) with hx₀
  have hx₀m : x₀ ∈ levelPointsWithGroupElement l.succ (DcOf l D) := ⟨⟨fun _ => hc₀, hx⟩, hg₁⟩
  set ρ : ℂ := ((‖c₀‖ ^ (Mdim k r l - 1) : ℝ) : ℂ) with hρ
  have hρ0 : ρ ≠ 0 := by
    rw [hρ]
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 hc₀)
  have hval : ∀ (F : Mx k r → (Wq →L[ℂ] Wp)) (hF : F ∈ FFl k r z z' π π' l.castSucc D),
      (cutF C (res1 k r l F) (fam F hF) : Fn k r (Wq →L[ℂ] Wp)) x₀.1 x₀.2 = ρ • F (w1 k r l c₀ * g₁) :=
    fun F hF => cutF_apply C _ (fam F hF) hx₀m
  have two : ∀ (Y Y' : ℂ) (a b a' b' : Fin 2),
      (((ME C hFO hP hT l Y a b * ME C hFO hP hT l Y' a' b' :
        Module.End ℂ (FamV k r z z' π π' l.succ (DcOf l D)))) (cutF C (res1 k r l J) (fam J hJ)) :
        Fn k r (Wq →L[ℂ] Wp)) x₀.1 x₀.2 =
      ρ • tL k r z z' l.castSucc Y a b (tL k r z z' l.castSucc Y' a' b' J) (w1 k r l c₀ * g₁) := by
    intro Y Y' a b a' b'
    rw [Module.End.mul_apply, ← key Y' a' b' J hJ, ← key Y a b _ (tF Y' a' b' J hJ),
      hval _ (tF Y a b _ (tF Y' a' b' J hJ))]
  constructor
  · have e := congrFun (congrFun (hM Y).1 c) d
    rw [TJM_apply, smulJ_apply] at e
    have e' := congrFun (congrFun (congrArg (fun (Ψ : FamV k r z z' π π' l.succ (DcOf l D)) =>
      (Ψ : Fn k r (Wq →L[ℂ] Wp))) (LinearMap.congr_fun e (cutF C (res1 k r l J) (fam J hJ)))) x₀.1) x₀.2
    rw [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, two, two, Module.algebraMap_end_apply,
      Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hval J hJ, ← smul_sub, smul_comm] at e'
    exact smul_right_injective _ hρ0 e'
  · have e := congrFun (congrFun (hM Y).2 c) d
    rw [MJT_apply, smulJ_apply] at e
    have e' := congrFun (congrFun (congrArg (fun (Ψ : FamV k r z z' π π' l.succ (DcOf l D)) =>
      (Ψ : Fn k r (Wq →L[ℂ] Wp))) (LinearMap.congr_fun e (cutF C (res1 k r l J) (fam J hJ)))) x₀.1) x₀.2
    rw [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, two, two, Module.algebraMap_end_apply,
      Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hval J hJ, ← smul_sub, smul_comm] at e'
    exact smul_right_injective _ hρ0 e'
end Formalism.FourierDecayAlt.P.Qx8
