-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.VV.orbJ_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:03:18.106333+00:00
-- url     : https://prove2.me/submissions/95d82c2e-c6e8-48e8-bf7e-b390950ec8c8

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_70.hex_5b.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_CinL_inv
import Theorems.hex_25.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z
import Theorems.hex_2c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z_prime
import Theorems.hex_a9.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_orbJ_pt
import Theorems.hex_81.hex_2c.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_frame_fix
import Theorems.hex_34.hex_84.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_stabilizer_decomp_unitary_mul_unipotent
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9c.hex_9e.Thm_Formalism_FourierDecayAlt_P_determinant_nonzero
import Theorems.hex_f8.hex_b8.Thm_Formalism_FourierDecayAlt_P_fibre_orbit_description
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_81.hex_b6.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.VV
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
namespace Formalism.FourierDecayAlt.P.Dx2.VV
theorem _root_.solution (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (hbase : Formalism.FourierDecayAlt.D.IsBaseFrame S ν' m₀)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (p : C.LPt) (hp : Formalism.FourierDecayAlt.D.IsLocPt p (r + 1))
    (hG : 0 < Formalism.FourierDecayAlt.D.ptG (Tz k r S.z * Tz k r S.z') r p) {σ : B.Mat k r}
    (hE : m₀ * σ ∈ B.GV k r ∧ Zhat k r S.z S.z' (m₀ * σ) = Formalism.FourierDecayAlt.D.ptMatN p (r + 1) ∧
      Formalism.FourierDecayAlt.D.IsDFrame S ν' m₀ (m₀ * σ) ∧ σ ∈ UH (Hpk k r) ∧
      (∀ x, inWb k r x → herm (Hpk k r) x S.z' = 0 → herm (Hpk k r) x ν' = 0 → σ *ᵥ x = x) ∧
      (∀ g ∈ UH (Hpk k r), (∀ a : Fin r, g *ᵥ ee k r a = ee k r a ∧ g *ᵥ es k r a = es k r a) →
        g *ᵥ S.z' = S.z' → g *ᵥ ν' = ν' → σ * g = g * σ))
    {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) (hZ : Zhat k r S.z S.z' γ = Formalism.FourierDecayAlt.D.ptMatN p (r + 1))
    (hD : Formalism.FourierDecayAlt.D.IsDFrame S ν' m₀ γ) :
    Formalism.FourierDecayAlt.D.orbJ S γ (Formalism.FourierDecayAlt.D.muR S γ (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F =
      Formalism.FourierDecayAlt.D.orbJ S (m₀ * σ) (Formalism.FourierDecayAlt.D.muR S (m₀ * σ) (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm p)) F := by
  obtain ⟨hγe, hZe, hDe, hσU, hE3, hE2⟩ := hE
  have hpos : 0 < Gf k r S.z S.z' (m₀ * σ) := by
    rw [← Formalism.FourierDecayAlt.P.ptG_spec k r S.z S.z' p _ hp hZe]; exact hG
  have hdet := Formalism.FourierDecayAlt.P.determinant_nonzero k r S.z S.z' (std_vector_z S) (std_vector_z_prime S) _ hpos
  obtain ⟨s, hs, s', hs', hγs⟩ := Formalism.FourierDecayAlt.P.fibre_orbit_description k r S.z S.z'
    ⟨S.k_pos, std_vector_z S, std_vector_z_prime S⟩ _ hγe γ hγ hpos (hZe.trans hZ.symm)
  obtain ⟨hA, hhA, nA, hnA, hfA, rfl⟩ := stabilizer_decomp_unitary_mul_unipotent (std_vector_z S) hs
  obtain ⟨hB, hhB, nB, hnB, hfB, rfl⟩ := stabilizer_decomp_unitary_mul_unipotent (std_vector_z_prime S) hs'
  subst hγs
  have hfix := frame_fix S ν' m₀ hbase hσU hE3 hE2 hγe hDe hdet hhA hnA hfA hhB hnB hfB hD
  have h1 := orbJ_pt S p hp hγe hZe hpos hhA hnA hfA hhB hnB hfB F
  have h2 := orbJ_pt S p hp hγe hZe hpos hhA WeylGroupFacts.mem_n_one (fun b => Matrix.one_mulVec _) hhB WeylGroupFacts.mem_n_one
    (fun b => Matrix.one_mulVec _) F
  rw [Matrix.mul_one, Matrix.mul_one, hfix] at h2
  rw [← h2] at h1
  have := congrArg (CinL S hA⁻¹ hB⁻¹) h1
  rwa [CinL_inv S hhA hhB, CinL_inv S hhA hhB] at this
end Formalism.FourierDecayAlt.P.Dx2.VV
