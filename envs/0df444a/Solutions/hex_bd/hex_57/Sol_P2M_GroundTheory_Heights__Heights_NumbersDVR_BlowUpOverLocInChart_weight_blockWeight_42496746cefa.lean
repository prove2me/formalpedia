-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_weight_blockWeight_42496746cefa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:36.045886+00:00
-- url     : https://prove2.me/submissions/9ec096fb-b279-4bc1-a11c-90aa3e7508bc

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart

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
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
theorem _root_.solution (d : (Σ o, E o) →₀ ℕ) :
    Finsupp.weight (blockWeight E) d = ⇑(d.mapDomain Sigma.fst) := by
  induction d using Finsupp.induction_linear with
  | zero => funext o; simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.mapDomain_add, Finsupp.coe_add]
  | single v n =>
    rw [Finsupp.weight_single, Finsupp.mapDomain_single]
    funext o
    by_cases h : v.1 = o
    · subst h; simp [blockWeight]
    · simp [blockWeight, Pi.single_apply, Ne.symm h]
end GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
