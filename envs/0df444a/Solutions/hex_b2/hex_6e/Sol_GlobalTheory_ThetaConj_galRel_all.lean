-- Prove2me | solution 1 for GlobalTheory.ThetaConj.galRel_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:50:15.74687+00:00
-- url     : https://prove2.me/submissions/cfc7c6ec-c604-4bff-b07c-c7039fc78194

import Mathlib
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_d5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateIStatement
import Definitions.hex_25.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntireStatement
import Definitions.hex_27.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConjStatement
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureEmbeddingExtendingOnAlgebraicStatement
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormalStatement
import Definitions.hex_69.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaIntertwinerPairEqSumCorrespondingRepresentaStatement
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedTranslateClassInvariantOfMemThetaSpaceStatement
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeEqClosureIndependentPairStatement
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpanStatement
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormalisedThetaPullbackMemTorsionTranslatesSpanAStatement
import Definitions.hex_33.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionMapCarriesTorusLatticesStatement
import Definitions.hex_df.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslatesSpanTaylorCoeffsAlgebraicStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Theorems.hex_84.hex_27.Thm_GlobalTheory_ThetaConj_dataIn
import Theorems.hex_31.hex_62.Thm_GlobalTheory_ThetaConj_exists_conj_fix
import Theorems.hex_24.hex_33.Thm_GlobalTheory_ThetaConj_galRel_fix
import Theorems.hex_bf.hex_86.Thm_GlobalTheory_ThetaConj_rhoBar_rhoBar
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_T_cmTheta_complexConjugation_compatible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
variable {D : D7} {N N' r : ℕ}
namespace GlobalTheory.ThetaConj
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) (ρ : Qbar →ₐ[ℚ] ℂ)
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb : OnB D b) {F : VC D N N' → ℂ}
    (hF : F ∈ Tr D (tor0 D cc δ) b) {k : ℕ} (hk : 0 < k) :
    ∃ F', CjF D Qbar ρ F F' ∧
      GalRel D (tor0 D cc δ) (torConj D (tor0 D cc δ) Qbar ρ) Qbar ρ b k F F' := by
  rcases (GlobalTheory.T.cmTheta_complexConjugation_compatible D cc δ hc Qbar ρ (dataIn hc)).1 with hK | hK
  · obtain ⟨F', h⟩ := exists_conj_fix hc hb hK hF
    exact ⟨F', h, galRel_fix hc hb hK hF h hk⟩
  · obtain ⟨F', h⟩ := exists_conj_fix hc hb hK hF
    obtain ⟨-, h1, h2⟩ := GlobalTheory.T.cmTheta_complexConjugation_compatible D cc δ hc Qbar (rhoBar Qbar ρ) (dataIn hc)
    have h3 := fun G => (h2 N N' ⊥ ⊥ G).1
    have h4 := (galRel_fix hc hb hK hF h hk).bar h3
    have h5 := h.bar (h3 F)
    rw [← h1] at h4
    rw [rhoBar_rhoBar] at h4 h5
    exact ⟨_, h5, h4⟩
end GlobalTheory.ThetaConj
