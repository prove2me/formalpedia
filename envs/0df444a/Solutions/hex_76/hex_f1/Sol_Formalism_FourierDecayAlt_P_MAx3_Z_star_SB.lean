-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.star_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:23:29.345266+00:00
-- url     : https://prove2.me/submissions/5e916e8b-bc12-4697-b6c3-ee095f8f3d54

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_5b.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memD
import Theorems.hex_63.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDi
import Theorems.hex_a3.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDb
import Theorems.hex_b6.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDbi
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_94.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memD
import Theorems.hex_e1.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDi
import Theorems.hex_6b.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDb
import Theorems.hex_0f.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbi
import Theorems.hex_5d.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_more
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution {b : A P (DQ P)} (hb : b ∈ SB L) : star b ∈ SB L := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := star_more hL hLaw
  have gen : ∀ {x}, x ∈ bddSet P L → x ∈ SB L := fun h => Submonoid.subset_closure h
  induction hb using Submonoid.closure_induction with
  | one => simp
  | mul a c _ _ ha hc => rw [star_mul]; exact Submonoid.mul_mem _ hc ha
  | mem a ha =>
    rcases ha with (((ha | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [h1]; exact gen (Or.inl (Or.inl (Or.inl (by simp))))
      · rw [h2]; exact gen (Or.inl (Or.inl (Or.inl (by simp))))
      · rw [star_mul, h4, h5]
        rw [show L.Di * L.Db = L.Db * L.Di from cl_comm L (memDi L) (memDb L)]
        exact gen (Or.inl (Or.inl (Or.inl (by simp))))
      · rw [star_mul, h3, h6]
        rw [show L.Dbi * L.D = L.D * L.Dbi from cl_comm L (memDbi L) (memD L)]
        exact gen (Or.inl (Or.inl (Or.inl (by simp))))
    · have : star (kap P (DQ P) f) = kap P (DQ P) (fun π => starRingEnd ℂ (f π)) := by
        have e : ∀ g : M.Ty P → ℂ, kap P (DQ P) g = Matrix.diagonal fun π => algebraMap ℂ (DQ P).Pr (g π) :=
          fun g => rfl
        rw [e, e]
        ext π π'
        rw [Matrix.star_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases h : π = π'
        · subst h; simp [← algebraMap_star_comm]
        · simp [h, Ne.symm h]
      rw [this]; exact gen (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))
    · exact gen (Or.inr ⟨i, hi, rfl⟩)
    · show star (star (L.Drb * L.Dri * SS P (DQ P) i)) ∈ SB L
      rw [star_star]; exact gen (Or.inl (Or.inr ⟨i, hi, rfl⟩))
end Formalism.FourierDecayAlt.P.MAx3.Z
