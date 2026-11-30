-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_one_mem_idealMod_15ce2ff38f0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:41.157357+00:00
-- url     : https://prove2.me/submissions/5377039a-9ff6-43ad-b169-4fadf4dacd72

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece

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
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution {pp : Ideal (Poly S N)} (I : Chart x) {j : Fin (N + 1)} (hj : j ∈ I.1)
    (hX : (X j : Poly S N) ∈ pp) : (1 : Ω) ∈ idealMod (x := x) pp I :=
  Submodule.subset_span ⟨X j, X j, 1, hX, X_mem_monos hj, isHomogeneous_X S j, isHomogeneous_X S j, by
    rw [aeval_X, div_self ((mem_support x).mp (I.2.2 hj))]⟩
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
