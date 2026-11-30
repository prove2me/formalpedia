-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:49:23.774053+00:00
-- url     : https://prove2.me/submissions/6765f7dc-01ea-42bb-8a3d-db11cddba314

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Theorems.hex_9c.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_blowUpOf_of_isMultiHomog_79e027f6334b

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
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {P : Ideal (MRing ι R)} [P.IsPrime] {u : J → MRing ι R}
    {Q : Ideal (MRing (extIdx ι J) R)} (hle : blowUpOf P u ≤ Q) {G : MRing (extIdx ι J) R}
    {b : Option K → ℕ} (hG : IsMultiHomog G b) (hGQ : G ∉ Q) :
    algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u G) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact fun h => hGQ (hle (mem_blowUpOf_of_isMultiHomog hG h))
end GroundTheory.Heights₂.Heights.NumbersDVR
