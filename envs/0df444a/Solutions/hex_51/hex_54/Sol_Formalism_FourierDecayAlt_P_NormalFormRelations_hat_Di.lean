-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.hat_Di
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:48.508868+00:00
-- url     : https://prove2.me/submissions/d6cca619-d64b-4c78-9960-11448f4ef236

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_c8.hex_d5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_D_Di
import Theorems.hex_bd.hex_92.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Drb_Di
import Theorems.hex_c3.hex_22.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_one
import Theorems.hex_15.hex_1e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mA
import Theorems.hex_15.hex_70.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mR
import Theorems.hex_81.hex_e5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mAv
import Theorems.hex_f9.hex_94.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mRv
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9f.hex_78.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_prod
import Theorems.hex_ba.hex_bd.Thm_Formalism_FourierDecayAlt_P_shiftConjugation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (X : A) (hX : X ∈ hats L) : X * L.Di ∈ NFs L B L.Di 1 := by
  have hA : ∀ y, L.Ahat y * L.Di = L.Di * L.Ahat (y - 1) := fun y => by
    have h := (shiftConjugation A r L (y - 1)).1
    rw [sub_add_cancel] at h
    rw [← h, mul_assoc, D_Di, mul_one]
  have hv : ∀ Z : A, (∀ x ∈ Set.range L.c ∪ Set.range L.ci ∪ {L.ζ, L.ζi}, x * Z = Z * x) → Z * L.Di = L.Di * Z :=
    fun Z hZ => by
      have h1 : Commute Z L.ζi := (hZ _ (by simp)).symm
      have h2 : Commute Z L.Dri := comm_prod L.ci Z fun l => (hZ _ (by simp)).symm
      exact (h1.mul_right h2).eq
  rcases hX with (((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩)
  · rw [hA]; simpa using nfs_one (P := L.Di) B.one_mem (mA (L := L) (y - 1))
  · have h := (shiftConjugation A r L (y - 1)).2.1
    rw [sub_add_cancel] at h
    have e : L.R0 y * L.Di = 1 * L.Di * L.R0 (y - 1) - L.TT • (L.ζbi * (L.Db * L.Di) * L.Di * L.Ahat (y - 1)) := by
      have e1 : L.R0 y = L.Di * L.R0 (y - 1) * L.D - L.TT • (L.Drb * L.Di * L.Ahat y) := by
        rw [h, ← Algebra.smul_def, add_sub_cancel_right]
      rw [e1, sub_mul, mul_assoc _ L.D, D_Di, mul_one, one_mul, smul_mul_assoc, mul_assoc _ (L.Ahat y), hA, Drb_Di]
      simp only [mul_assoc]
    rw [e]
    exact Submodule.sub_mem _ (nfs_one B.one_mem (mR _))
      (Submodule.smul_mem _ _ (nfs_one (B.mul_mem H.ζbi H.DbD) (mA _)))
  · rw [hv _ fun x hx => ((shiftConjugation A r L y).2.2.2.2.2 x hx).1]
    simpa using nfs_one (P := L.Di) B.one_mem (mAv (L := L) y)
  · rw [hv _ fun x hx => ((shiftConjugation A r L y).2.2.2.2.2 x hx).2]
    simpa using nfs_one (P := L.Di) B.one_mem (mRv (L := L) y)
end Formalism.FourierDecayAlt.P.NormalFormRelations
