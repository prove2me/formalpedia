-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BurPos.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:52:25.475487+00:00
-- url     : https://prove2.me/submissions/1f9d2418-7b00-4071-a664-403ff514f31a

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_c7.hex_1d.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGapAlt
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_32.hex_d2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HermitianFormPosCongruentIdentity
import Definitions.hex_1e.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_IsFrameExistsIsotropicDualColumns
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Definitions.hex_d6.hex_99.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SylvesterInertiaSignFormCongrSplitHermitian
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
import Definitions.hex_76.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_IrreducibleUnitaryRepIsoHarishChandraType
import Definitions.hex_aa.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContragredientConjDefiniteUnitaryIsContIrred
import Definitions.hex_13.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecConjugateUnitaryGroupIff
import Definitions.hex_d2.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SobolevContOfConjGramForm
import Definitions.hex_9a.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_CasselmanWallachContFiniteSumSobolevForms
import Definitions.hex_02.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_MemBesselUnipotentRadicalOfMemCoordGroup
import Definitions.hex_69.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_IsometryConjMapsUnipotentRadical
import Definitions.hex_54.hex_7d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
import Definitions.hex_be.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecStableUnderUnitaryGroup
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_RankLeOneOfDep
import Theorems.hex_7c.hex_ff.Thm_GlobalTheory_BesselMapOne_isCharWith
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_RealBessel_IsFrame_exists_coords
import Theorems.hex_59.hex_c7.Thm_UpperTheory_Lit_Bur_isometry_conj_maps_unipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BurPos
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
theorem solution {m r : ℕ} {J Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ}
    {e : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ} {z z' : Fin (2 * r + m + 1) → ℂ} {c : Fin r → ℂ}
    {χ : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ → ℂ} (q1 : Q * Qi = 1) (q2 : Qi * Q = 1)
    (qg : Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r) (qe : Q * colE m r = e) (qz : Q *ᵥ z' = z) (hz' : Formalism.QuantumDeterminants.inWb m r z')
    (hf' : IsFrame (Formalism.QuantumDeterminants.Hpk m r) 1 ((1 : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ) * colW m r) (colE m r) z') (hχ : IsCharWith J e z c χ)
    {u : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} (hu : u ∈ unipRad (Formalism.QuantumDeterminants.Hpk m r) (colE m r)) :
    χ (Q * u * Qi) = PI.BesselMapUniq.psiGen m r z' c u := by
  obtain ⟨a, ha⟩ := hf'.exists_coords hu
  rw [isCharWith hz' c u hu a ha, hχ _ (UpperTheory.Lit.Bur.isometry_conj_maps_unipotentRadical q1 q2 qg qe hu) a fun j => ?_]
  have hfl : flagVec e z j.succ = Q *ᵥ flagVec (colE m r) z' j.succ := by
    refine Fin.lastCases ?_ (fun i => ?_) j.succ
    · simp [flagVec, qz]
    · simp only [flagVec, Fin.snoc_castSucc]
      rw [← qe]
      funext k
      simp [Matrix.mul_apply, mulVec, dotProduct]
  have hq : Q * u * Qi - 1 = Q * (u - 1) * Qi := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, q1]
  rw [hfl, hq, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, q2, Matrix.mul_one, ← mulVec_mulVec, ha j, ← qe,
    mulVec_mulVec]
