-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_add_expansion_396860ae8a73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:40:58.849801+00:00
-- url     : https://prove2.me/submissions/6d5afb9d-5048-46fd-8342-affbe5d66421

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber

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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {m : ℕ} (P : Ideal (MRing ι O)) (x x' : Fin m → K → ℤ)
    (f g : Fin m → MRing ι O) (Gs Hs : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℤ) (Q : List (K → ℤ)) :
    pairNum P x x' f g (Gs + Hs) Q = pairNum P x x' f g Gs Q + pairNum P x x' f g Hs Q :=
  (pairNumHom P x x' f g Q).map_add Gs Hs
end GroundTheory.Heights₂.Heights.NumbersDVR
