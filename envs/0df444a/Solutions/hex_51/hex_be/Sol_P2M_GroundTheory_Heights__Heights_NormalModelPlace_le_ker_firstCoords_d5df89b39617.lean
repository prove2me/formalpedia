-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_le_ker_firstCoords_d5df89b39617
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:53:41.619142+00:00
-- url     : https://prove2.me/submissions/ab9be456-699a-4aae-82d9-7f64f259f19c

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)
namespace GroundTheory.Heights₂.Heights.NormalModelPlace
theorem _root_.solution (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    J ≤ RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) : MvPolynomial (Fin n) ℂ →+* ℂ) := by
  intro f hf
  rw [RingHom.mem_ker, ← eval_rename_inl]
  exact hw _ (rename_mem_normalModel M hf)
end GroundTheory.Heights₂.Heights.NormalModelPlace
