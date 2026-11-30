-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.opE_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:24:22.054719+00:00
-- url     : https://prove2.me/submissions/0bd73e72-3938-4dbe-babf-8385f9c56f01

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
import Theorems.hex_ee.hex_d8.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_p_c
import Theorems.hex_88.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx8_opE_mul
import Theorems.hex_8b.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx8_opE_apply
import Theorems.hex_6f.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx2_p_c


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
  {i : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (C : FamCtx k r z z' i Dc) (hFO : FamOps) (l : Fin r) :
    WeylRel (opE (π := π) (π' := π') C hFO l 0) (opE C hFO l 1) (opE C hFO l 2) := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro Ψ
    apply FamV_ext
    intro x hx
    rw [opE_mul C hFO l _ _ Ψ hx]
    show x.1 l • ((x.1 l)⁻¹ • (Ψ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2) = _
    rw [smul_smul, mul_inv_cancel₀ (hx.1.1 l), one_smul]
    rfl
  · apply LinearMap.ext
    intro Ψ
    apply FamV_ext
    intro x hx
    rw [opE_mul C hFO l _ _ Ψ hx]
    show (x.1 l)⁻¹ • (x.1 l • (Ψ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2) = _
    rw [smul_smul, inv_mul_cancel₀ (hx.1.1 l), one_smul]
    rfl
  · apply LinearMap.ext
    intro Ψ
    apply FamV_ext
    intro x hx
    rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, opE_mul C hFO l _ _ Ψ hx,
      opE_mul C hFO l _ _ Ψ hx, opE_apply C hFO l _ Ψ hx]
    exact (sf_Sm Ψ.2.1.1 hx).p_c l
end Formalism.FourierDecayAlt.P.Qx8
