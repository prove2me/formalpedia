-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BurPos.frame_normal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:22:25.171767+00:00
-- url     : https://prove2.me/submissions/fd6c9e69-ca78-4eb1-87d3-3a3883bcf992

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
import Theorems.hex_46.hex_ee.Thm_UpperTheory_Lit_Bur_hermitian_form_pos_congruent_identity
import Theorems.hex_c3.hex_4a.Thm_UpperTheory_Lit_Bur_hyperbolic_frame_congruent_splitHermGram
import Theorems.hex_ab.hex_87.Thm_UpperTheory_Lit_Bur_isFrame_exists_isotropic_dual_columns
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution {m r : ℕ} {J : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} {J₀ : Matrix (Fin m) (Fin m) ℂ}
    {F : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ} {e : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ}
    {z : Fin (2 * r + m + 1) → ℂ} (hf : IsFrame J J₀ F e z) (hz : (Formalism.QuantumDeterminants.herm J z z).re < 0)
    (hp : ∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re) :
    ∃ (Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ) (A Ai : Matrix (Fin m) (Fin m) ℂ) (t : ℝ),
      Q * Qi = 1 ∧ Qi * Q = 1 ∧ A * Ai = 1 ∧ Ai * A = 1 ∧ Aᴴ * J₀ * A = 1 ∧ Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r ∧
      Q * colE m r = e ∧ Q * colW m r = F * A ∧ 0 < t ∧
      Q *ᵥ ((t : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI m r (Fin.last m))) = z := by
  have h0 : J₀ᴴ = J₀ := by
    rw [← hf.gram]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hf.herm, Matrix.mul_assoc]
  obtain ⟨A, Ai, a1, a2, a3⟩ := UpperTheory.Lit.Bur.hermitian_form_pos_congruent_identity h0 hp
  obtain ⟨f, f1, f2, f3, f4⟩ := UpperTheory.Lit.Bur.isFrame_exists_isotropic_dual_columns hf
  have hreal : Formalism.QuantumDeterminants.herm J z z = (((Formalism.QuantumDeterminants.herm J z z).re : ℝ) : ℂ) := by
    have hc : star (Formalism.QuantumDeterminants.herm J z z) = Formalism.QuantumDeterminants.herm J z z := by
      unfold Formalism.QuantumDeterminants.herm
      conv_rhs => rw [star_dotProduct, star_mulVec, hf.herm, ← dotProduct_mulVec]
    exact (Complex.conj_eq_iff_re.1 hc).symm
  set T : ℝ := -(Formalism.QuantumDeterminants.herm J z z).re with hT
  have hTp : 0 < T := by simpa [hT] using hz
  set t : ℝ := Real.sqrt T with ht
  have htp : 0 < t := Real.sqrt_pos.2 hTp
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
  have hsq : t * t = T := Real.mul_self_sqrt hTp.le
  obtain ⟨Q, Qi, q1, q2, qg, qe, qw, qy⟩ := UpperTheory.Lit.Bur.hyperbolic_frame_congruent_splitHermGram (Fa := F * A) (e := e) (f := f) (y := (t⁻¹ : ℂ) • z) hf.herm
    (by rw [conjTranspose_mul]; calc _ = Aᴴ * (Fᴴ * J * F) * A := by simp only [Matrix.mul_assoc]
                                     _ = 1 := by rw [hf.gram, a3])
    hf.e_iso f2 f1
    (by rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hf.e_perp]; simp)
    (by rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, f3]; simp)
    (by rw [mulVec_smul, conjTranspose_mul, Matrix.mul_assoc, ← mulVec_mulVec, hf.z_perpF]; simp)
    (by rw [mulVec_smul, hf.z_perpE]; simp)
    (by rw [mulVec_smul, f4]; simp)
    (by
      have e1 : Formalism.QuantumDeterminants.herm J ((t⁻¹ : ℂ) • z) ((t⁻¹ : ℂ) • z) = (t⁻¹ : ℂ) * (t⁻¹ : ℂ) * Formalism.QuantumDeterminants.herm J z z := by
        unfold Formalism.QuantumDeterminants.herm
        rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
        simp [mul_assoc]
      rw [e1, hreal]
      have e2 : (((Formalism.QuantumDeterminants.herm J z z).re : ℝ) : ℂ) = -((t : ℂ) * t) := by
        have : (Formalism.QuantumDeterminants.herm J z z).re = -(t * t) := by rw [hsq, hT]; ring
        rw [this]; push_cast; ring
      rw [e2]
      field_simp)
  refine ⟨Q, Qi, A, Ai, t, q1, q2, a1, a2, a3, qg, qe, qw, htp, ?_⟩
  rw [mulVec_smul, qy, smul_smul, mul_inv_cancel₀ htc, one_smul]
