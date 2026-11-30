-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_succ_93e5acba33bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:59:54.12015+00:00
-- url     : https://prove2.me/submissions/a4725d49-7219-4d9d-9ae2-bedad4b20fa5

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
import Theorems.hex_87.hex_38.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_option_succ_752de21284b9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (k c : ℕ) :
    hsymm (Fin (k + 1)) ℤ (c + 1) =
      X (Fin.last k) * hsymm (Fin (k + 1)) ℤ c + rename Fin.castSucc (hsymm (Fin k) ℤ (c + 1)) := by
  have h := congrArg (rename (finSuccEquivLast (n := k)).symm) (hsymm_option_succ (Fin k) c)
  rw [rename_hsymm, map_add, map_mul, rename_X, rename_hsymm, rename_rename] at h
  rw [h]
  have e1 : (finSuccEquivLast (n := k)).symm none = Fin.last k := finSuccEquivLast_symm_none
  have e2 : (finSuccEquivLast (n := k)).symm ∘ some = Fin.castSucc :=
    funext fun i => finSuccEquivLast_symm_some i
  rw [e1, e2]
end GroundTheory.Heights₂.Heights.NumbersDVR
