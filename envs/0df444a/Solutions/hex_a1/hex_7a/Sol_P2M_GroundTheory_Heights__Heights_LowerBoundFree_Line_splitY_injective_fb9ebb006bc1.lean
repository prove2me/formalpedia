-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_splitY_injective_fb9ebb006bc1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:59:48.732977+00:00
-- url     : https://prove2.me/submissions/d35146f7-0ce5-48d5-b80a-c2446541a158

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Theorems.hex_69.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_fin_N_sub_one_aed93c898dd5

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution : Function.Injective (splitY II hII) := by
  intro p p' h
  obtain ⟨k, t⟩ := p
  obtain ⟨k', t'⟩ := p'
  cases k with
  | inl u =>
    cases k' with
    | inl u' =>
      cases u; cases u'
      have : (t : Fin 2) = t' := Sum.inr.inj h
      subst this; rfl
    | inr q' => exact absurd h (by simp [splitY])
  | inr q =>
    cases k' with
    | inl u' => exact absurd h (by simp [splitY])
    | inr q' =>
      obtain ⟨⟨⟩, i⟩ := q
      obtain ⟨⟨⟩, i'⟩ := q'
      have hi : i = i' := Fin.ext (by rw [fin_N_sub_one II hII i, fin_N_sub_one II hII i'])
      subst hi
      have : (t : Fin 2) = t' := Sum.inl.inj h
      subst this; rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
