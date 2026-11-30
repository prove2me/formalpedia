-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_proof_f61d8bfb0d82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:22.849672+00:00
-- url     : https://prove2.me/submissions/4a4d6c8a-6a74-4a0d-adf5-539766268832

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Theorems.hex_d1.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_H_subsingleton_of_zero_04ddfc6b24d8
import Theorems.hex_ae.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_of_equiv_7a66210423b3
import Theorems.hex_2c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b
import Theorems.hex_af.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_bijective_ebe17ed8c09f
import Theorems.hex_18.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_comm_97ac83e727d0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution : _root_.GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece.Statement.{u, v, w} := by
  intro S _ Ω _ _ N x E _ _ _ _ N₀ N₁ g e pp hpp _ _ hg hN hiff Q c hH
  have hsrc : Subsingleton (SubSystem.quotH (Q.twist (twistSys S x (c - e)))
      ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)) 1) := by
    by_cases hrel : ∃ j, (X j : Poly S N) ∉ pp
    · exact hH hrel
    · push Not at hrel
      unfold SubSystem.quotH
      refine H_subsingleton_of_zero _ (fun I => ?_) 1
      obtain ⟨i, hi⟩ := I.2.1
      exact Submodule.Quotient.subsingleton_iff.mpr
        (eq_top_iff.mpr fun y _ => mem_twist_idealSys_of_X_mem _ I hi (hrel i) y.2)
  unfold SubSystem.quotH at hsrc ⊢
  exact subsingleton_H_one_of_equiv
    (fun I => LinearEquiv.ofBijective (gBar N₀ N₁ Q c hg hiff I) (gBar_bijective N₀ N₁ Q c hpp hg hN hiff I))
    (fun I J h m => gBar_comm N₀ N₁ Q c hg hiff I J h m) hsrc
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
