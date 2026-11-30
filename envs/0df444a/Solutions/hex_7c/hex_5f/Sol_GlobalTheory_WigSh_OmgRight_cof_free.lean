-- Prove2me | solution 1 for GlobalTheory.WigSh.OmgRight.cof_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:15.133196+00:00
-- url     : https://prove2.me/submissions/9d13a849-c1d7-438f-988d-999886a8f070

import Mathlib
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_0f.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SBasic
import Definitions.hex_ac.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_NilpotentSubgroup
import Definitions.hex_31.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirSplitting
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HpkConjTranspose
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_WigSh_OmgRight_hpk_conjTranspose
import Theorems.hex_3b.hex_ca.Thm_GlobalTheory_WigSh_OmgRight_hpk_mulVec_esI
import Theorems.hex_27.hex_c4.Thm_GlobalTheory_LeadingMinorInv_zhat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
noncomputable section
open GlobalTheory GlobalTheory.WigSh
open GlobalTheory.LeadingMinorInv
open GlobalTheory.WigSh.OmgRight
namespace GlobalTheory.WigSh.OmgRight
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) (a : Fin r) :
    ((Hpk k r * gᴴ * Hpk k r) *ᵥ
      ∑ c, star ((Zhat k r z z' g).adjugate (Fin.last r) c) • fvec k r z c) (esI k r a) = 0 := by
  have hx : (∑ c, star ((Zhat k r z z' g).adjugate (Fin.last r) c) • fvec k r z c) =
      flagMat k r z *ᵥ star ((Zhat k r z z' g).adjugate (Fin.last r)) := by
    ext i
    simp [flagMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hF : ∀ w : Fin (2 * r + k + 1) → ℂ, w (eI k r a) = ((flagMat k r z')ᴴ *ᵥ w) a.castSucc := by
    intro w
    simp [flagMat, mulVec, dotProduct, fvec, bvec, Pi.single_apply, apply_ite]
  have hZ : (flagMat k r z')ᴴ * (gᴴ * Hpk k r * flagMat k r z) = (Zhat k r z z' g)ᴴ := by
    rw [zhat_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hpk_conjTranspose, Matrix.mul_assoc]
  rw [hx, Matrix.mul_assoc, ← mulVec_mulVec, hpk_mulVec_esI]
  refine (hF _).trans ?_
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hZ]
  erw [← star_vecMul]
  have h := congrFun (congrFun (Matrix.adjugate_mul (Zhat k r z z' g)) (Fin.last r)) a.castSucc
  simp only [Matrix.smul_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last a).symm, smul_zero] at h
  have h2 : ((Zhat k r z z' g).adjugate (Fin.last r) ᵥ* Zhat k r z z' g) a.castSucc = 0 := h
  rw [Pi.star_apply, h2, star_zero]
end GlobalTheory.WigSh.OmgRight
