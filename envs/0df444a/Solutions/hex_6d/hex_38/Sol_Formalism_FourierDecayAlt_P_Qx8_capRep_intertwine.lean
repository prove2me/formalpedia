-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.capRep_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:27:44.855116+00:00
-- url     : https://prove2.me/submissions/397141b2-6479-4d40-a1f9-f09e85a71a2e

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
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_fd.hex_07.Thm_Formalism_FourierDecayAlt_P_Qx8_qmF_intertwine
import Theorems.hex_5a.hex_00.Thm_Formalism_FourierDecayAlt_P_Qx8_rep_hasDeriv
import Theorems.hex_88.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx8_dRep_intertwine
import Theorems.hex_74.hex_e7.Thm_Formalism_FourierDecayAlt_P_Qx8_hpart_conj
import Theorems.hex_58.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_hpart_kill
import Theorems.hex_c7.hex_8f.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_orth
import Theorems.hex_08.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_InU
import Theorems.hex_13.hex_4b.Thm_Formalism_FourierDecayAlt_P_Qx8_exp_conj_uh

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
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wq] {m : ℕ}
    {y z' : Fin (2 * r + k + 1) → ℂ} {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} (h : IsFrameOf k r [y, z'] Bs)
    {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} (hrep' : IsCRepOn (UWset k r z') π')
    (hcont' : ContinuousOn π' (UWset k r z')) {g : Mx k r} (hg : g ∈ UH (Hpk k r)) (A : Wq →L[ℂ] Wp)
    (hint : ∀ h' ∈ UWset k r z', h' *ᵥ y = y → ∀ v, A (π' h' v) = π (g * h' * g⁻¹) (A v)) (w : ℂ) (v : Wq) :
    A (capRep k r π' Bs w v) = capRep k r π (fun a => g *ᵥ Bs a) w (A v) := by
  unfold capRep
  refine qmF_intertwine _ _ (A : Wq →ₗ[ℂ] Wp) ?_ _ _ _ v
  intro a b v
  have hU := frame_InU h (z := z') (by simp) a b
  have hky := hpart_kill Bs a b (frame_orth h (v := y) (by simp))
  have hc := hpart_conj Bs a b hg
  show A (dRep π' _ v + Complex.I • dRep π' _ v) = dRep π _ (A v) + Complex.I • dRep π _ (A v)
  rw [map_add, map_smul, hc.1, hc.2]
  congr 1
  · refine dRep_intertwine A (rep_hasDeriv hrep' hcont' hU.1 v) fun t => ?_
    rw [exp_conj_uh hg]
    exact hint _ (hU.1 t) (exp_fix hky.1 t) v
  · congr 1
    refine dRep_intertwine A (rep_hasDeriv hrep' hcont' hU.2 v) fun t => ?_
    rw [exp_conj_uh hg]
    exact hint _ (hU.2 t) (exp_fix hky.2 t) v
end Formalism.FourierDecayAlt.P.Qx8
