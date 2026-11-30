-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_mem_twist_e44e459fbc67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:45.40613+00:00
-- url     : https://prove2.me/submissions/2872f96f-9855-40c5-be13-2432bc865f07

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
theorem _root_.solution (Q : SubSystem S x Ω) (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) (k : ℤ)
    {q : Ω} (hq : q ∈ Q.sub I) : x i ^ k * q ∈ (Q.twist (twistSys S x k)).sub I :=
  Submodule.subset_span ⟨x i ^ k, zpow_mem_twistMod I hi k, q, hq, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
