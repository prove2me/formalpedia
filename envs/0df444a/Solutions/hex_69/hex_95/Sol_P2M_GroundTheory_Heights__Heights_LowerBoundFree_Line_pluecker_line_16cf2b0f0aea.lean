-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_pluecker_line_16cf2b0f0aea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:41:58.114421+00:00
-- url     : https://prove2.me/submissions/f3d17b98-d87a-48af-8c2e-10b0b131db11

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine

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
theorem _root_.solution (q : Unit × Fin ((lineData II hII).N - 1)) (m : Fin 2) :
    (linePl II hII).pluecker q.1 q.2 m = (linePl II hII).gvar () (0 : Fin 2) m := by
  obtain ⟨⟨⟩, ⟨i, hi⟩⟩ := q
  obtain rfl : i = 0 := by change i < 1 at hi; omega
  show ∑ c : Fin 1 → Fin 2, (∏ a : Fin 1, (linePl II hII).gvar () (headIdx (show 1 ≤ 2 by decide) a) (c a)) *
      (linePl II hII).ofΩ (coordFun 1 m (exteriorPower.ιMulti Ω 1 (⇑(Pi.basisFun Ω (Fin 2)) ∘ c))) = _
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, Fin.prod_univ_one, coordFun_one, Function.comp_apply,
    Pi.basisFun_apply, Pi.single_apply]
  have h0 : ∀ h : 1 ≤ 2, headIdx h (0 : Fin 1) = (0 : Fin 2) := fun _ => rfl
  rw [Finset.sum_eq_single m]
  · simp [PlueckerData.ofΩ]
    rfl
  · intro b _ hb
    simp [Ne.symm hb, PlueckerData.ofΩ]
  · simp
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
