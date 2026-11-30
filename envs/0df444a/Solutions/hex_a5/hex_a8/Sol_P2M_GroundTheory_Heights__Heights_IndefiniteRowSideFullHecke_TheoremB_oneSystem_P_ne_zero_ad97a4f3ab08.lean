-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_oneSystem_P_ne_zero_ad97a4f3ab08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:34.068424+00:00
-- url     : https://prove2.me/submissions/d952198a-4703-43f0-bc26-53087ed82698

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution (B : ℕ) : oneSystem.P B ≠ 0 ∧ oneSystem.hFl ≠ 0 := by
  have hb : ∀ τ, gap2 (basePoint (Fin 3) 2) τ = 1 := by
    intro τ
    simp [gap2, basePoint]
  constructor
  · intro h
    have h' := congrArg (eval (basePoint (Fin 3) 2)) h
    change eval (basePoint (Fin 3) 2) (samplePoly 1) = eval (basePoint (Fin 3) 2) 0 at h'
    rw [eval_samplePoly, hb, hb, hb] at h'
    norm_num at h'
  · intro h
    have h' := congrArg (eval (basePoint (Fin 3) 2)) h
    change eval (basePoint (Fin 3) 2) ((1 : ℝ) • (antisymDelta (Fin 3) 2 * ellPoly)) =
      eval (basePoint (Fin 3) 2) 0 at h'
    rw [smul_eval, map_mul, eval_antisymDelta_three, eval_ellPoly, hb, hb, hb] at h'
    norm_num at h'
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
