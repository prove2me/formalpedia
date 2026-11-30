-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.expandAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:08:37.418681+00:00
-- url     : https://prove2.me/submissions/071402b3-3260-4902-ade0-98818db68f8a

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_c3.hex_61.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_mulVec_bvec
import Theorems.hex_4b.hex_82.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_fvec_lt
import Theorems.hex_2b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_fvec_last
import Theorems.hex_25.hex_7d.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_mulVec_apply_eq_of_mem_Nset_of_inWb_of_le
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_39.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx8_mulVec_bvec
import Theorems.hex_0d.hex_45.Thm_Formalism_FourierDecayAlt_Q_EabGlW_mulVec_bvec
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec
import Theorems.hex_35.hex_8d.Thm_PI_QnLevBasicsW_mulVec_bvec
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_0c.hex_39.Thm_QnGlevImageW_mulVec_bvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z)
    (ρ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hρ : ρ ∈ Nset k r)
    (j : Fin (2 * r + k + 1)) (c : Fin (r + 1)) :
    (ρ *ᵥ fvec k r z c) j = ∑ i, fvec k r z i j * Bm k r z ρ i c := by
  obtain ⟨hN1, hN2, hN3⟩ := hρ
  by_cases hj : j.val < r
  · rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (r + 1))]
    · rw [fvec_lt z (⟨j.val, by omega⟩ : Fin (r + 1)) hj]
      have hb : bvec (eI k r ⟨j.val, hj⟩) j = 1 := by
        simp [bvec, Pi.single_apply, eI, Fin.ext_iff]
      rw [hb, one_mul]
      simp only [Bm, Matrix.of_apply]
      rw [dif_pos hj]
    · intro i _ hi
      by_cases hir : i.val < r
      · rw [fvec_lt z i hir]
        have hb : bvec (eI k r ⟨i.val, hir⟩) j = 0 := by
          simp only [bvec, Pi.single_apply]
          rw [if_neg]
          intro h
          apply hi
          have h2 := congrArg Fin.val h
          simp [eI] at h2
          exact Fin.ext (by simp; omega)
        rw [hb, zero_mul]
      · rw [fvec_last z i hir, hz j (Or.inl hj), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · push_neg at hj
    rw [Finset.sum_eq_single (Fin.last r)]
    · rw [fvec_last z (Fin.last r) (by simp)]
      simp only [Bm, Matrix.of_apply]
      rw [dif_neg (by simp)]
      by_cases hc : c.val < r
      · rw [fvec_lt z c hc, mulVec_bvec, hN2 ⟨c.val, hc⟩ j (by show c.val ≤ j.val; omega),
          if_neg (fun h => by have h2 := congrArg Fin.val h; simp [eI] at h2; omega), if_neg (by omega)]
        simp
      · rw [fvec_last z c hc, mulVec_apply_eq_of_mem_Nset_of_inWb_of_le z hz ρ ⟨hN1, hN2, hN3⟩ j hj]
        rw [if_pos (by simp at hc ⊢; omega), mul_one]
    · intro i _ hi
      have hir : i.val < r := by
        have h1 := i.isLt
        have h2 : i.val ≠ r := fun h => hi (Fin.ext (by simp [h]))
        omega
      rw [fvec_lt z i hir]
      have hb : bvec (eI k r ⟨i.val, hir⟩) j = 0 := by
        simp only [bvec, Pi.single_apply]
        rw [if_neg]
        intro h
        have h2 := congrArg Fin.val h
        simp [eI] at h2
        omega
      rw [hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
end Formalism.FourierDecayAlt.P.Dx1.Rel
