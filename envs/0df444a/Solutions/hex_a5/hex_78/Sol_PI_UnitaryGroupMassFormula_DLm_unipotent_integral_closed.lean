-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:00:16.545946+00:00
-- url     : https://prove2.me/submissions/4db8cb76-e6de-434d-b446-b5d3e18d2201

import Definitions.hex_ff.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundHH
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Definitions.hex_d7.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundW
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Theorems.hex_84.hex_fe.Thm_PI_UnitaryGroupMassFormula_DLm_HBx_isClosed_N0set
import Theorems.hex_c7.hex_6a.Thm_PI_UnitaryGroupMassFormula_DLm_HBx_blk_zero
import Theorems.hex_91.hex_ab.Thm_PI_UnitaryGroupMassFormula_DLm_HBx_skew_mul
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_52.hex_0e.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_mem
import Theorems.hex_d5.hex_fe.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nbm_mul
import Theorems.hex_d9.hex_97.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_eq_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open scoped ENNReal NNReal
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
namespace PI.UnitaryGroupMassFormula.DLm
theorem _root_.solution : UnipotentSetIsClosedSubgroup := by
  intro k r z hz
  have key : ∀ (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ),
      unipotentBlockMatrix k r Bm S * unipotentBlockMatrix k r (-Bm) (-S) = 1 := by
    intro Bm S
    rw [NBk.nbm_mul]
    have e1 : Bm + -Bm = 0 := add_neg_cancel Bm
    have e2 : S + -S + (1 / 2 : ℂ) • (-Bm * Matrix.diagonal (hW k) * Bmᴴ -
        Bm * Matrix.diagonal (hW k) * (-Bm)ᴴ) = 0 := by
      simp [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg]
    rw [e1, e2, HBx.blk_zero]
  refine ⟨?_, ?_, ?_, ?_, HBx.isClosed_N0set z⟩
  · rw [← HBx.blk_zero]
    exact NBk.nb_mem _ _ hz (Matrix.zero_mulVec _) (by simp)
  · intro a ha b hb
    obtain ⟨Ba, Sa, hBa, hSa, rfl⟩ := unipotent_eq_block k r z hz a ha
    obtain ⟨B, S, hB, hS, rfl⟩ := unipotent_eq_block k r z hz b hb
    rw [NBk.nbm_mul]
    exact NBk.nb_mem _ _ hz (by rw [Matrix.add_mulVec, hBa, hB, add_zero]) (HBx.skew_mul Ba B Sa S hSa hS)
  · intro a ha
    obtain ⟨Ba, Sa, hBa, hSa, rfl⟩ := unipotent_eq_block k r z hz a ha
    rw [Matrix.inv_eq_right_inv (key Ba Sa)]
    exact NBk.nb_mem _ _ hz (by rw [Matrix.neg_mulVec, hBa, neg_zero])
      (by rw [Matrix.conjTranspose_neg, hSa])
  · intro a ha
    obtain ⟨Ba, Sa, hBa, hSa, rfl⟩ := unipotent_eq_block k r z hz a ha
    exact Matrix.isUnit_det_of_right_inverse (key Ba Sa)
end PI.UnitaryGroupMassFormula.DLm
