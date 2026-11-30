-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.det_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:40.638773+00:00
-- url     : https://prove2.me/submissions/517d787b-2896-4839-be4e-437bc2693ff2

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
import Theorems.hex_16.hex_45.Thm_Formalism_FourierDecayAlt_P_Qx8_vanish
import Theorems.hex_60.hex_ab.Thm_Formalism_FourierDecayAlt_P_Qx8_det_cell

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
    (hCD : CellDecomp) (hCl : CellDense) (hz : inWb k r z) (hz' : inWb k r z') (l : Fin r) (q : ℂ → ℂ)
    (hdet : DetOn k r z z' π π' l.succ q) : DetOn k r z z' π π' l.castSucc q := by
  intro D hD J hJ g hg Y c d
  have tF : ∀ (Y : ℂ) (a b : Fin 2), ∀ F ∈ FFl k r z z' π π' l.castSucc D,
      tL k r z z' l.castSucc Y a b F ∈ FFl k r z z' π π' l.castSucc D :=
    fun Y a b F hF => hP Wp Wq k r z z' π π' l.castSucc D Y a b hz hz' hD F hF
  have comb : ∀ A ∈ FFl k r z z' π π' l.castSucc D, ∀ B ∈ FFl k r z z' π π' l.castSucc D,
      (A + (-1 : ℂ) • B + (-(q Y * epsJ c d)) • J) ∈ FFl k r z z' π π' l.castSucc D :=
    fun A hA B hB => FFl_add (FFl_add hA (FFl_smul hB _)) (FFl_smul hJ _)
  constructor
  · have h := vanish hCD hCl l hD (comb _ (tF (Y + 1) 0 c _ (tF Y 1 d J hJ)) _ (tF (Y + 1) 1 c _ (tF Y 0 d J hJ)))
      (fun c₀ hc₀ g₁ hg₁ hx => by
        have := (det_cell hCS hRM hFO hP hT hz hz' l q hdet hD hJ hc₀ hg₁ hx Y c d).1
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_smul, one_smul]
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, this, sub_self]) g hg
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_smul, one_smul] at h
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  · have h := vanish hCD hCl l hD (comb _ (tF Y c 0 _ (tF (Y + 1) d 1 J hJ)) _ (tF Y c 1 _ (tF (Y + 1) d 0 J hJ)))
      (fun c₀ hc₀ g₁ hg₁ hx => by
        have := (det_cell hCS hRM hFO hP hT hz hz' l q hdet hD hJ hc₀ hg₁ hx Y c d).2
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_smul, one_smul]
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, this, sub_self]) g hg
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_smul, one_smul] at h
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
end Formalism.FourierDecayAlt.P.Qx8
