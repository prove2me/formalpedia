-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.dimV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:36:24.322168+00:00
-- url     : https://prove2.me/submissions/f4c1f1fc-4f20-41d7-b43d-3ebf40c01983

import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_b1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RemainingWeightVectorCount
import Theorems.hex_6a.hex_32.Thm_Formalism_MainNotions_Pf14_weylDim_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.CountingSumsFrames
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h35 : tableLineDegreeFive.FewBadOrbits D) (Kf : Type) [Field Kf] {n' m : ℕ}
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lam0) :
    ((dimV Kf lam0 : ℕ) : ℚ) = ∏ s : Fin n', weylDim (m + 1) (lam0 s) := by
  rw [h35 Kf n' m lam0 hdom]
  refine Finset.prod_congr rfl fun s _ => ?_
  have e1 : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i < j then (((lamAt lam0 s i : ℤ) : ℚ) - ((lamAt lam0 s j : ℤ) : ℚ) + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) /
        (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) else 1) = weylDim (m + 1) (lamAt lam0 s) := by
    unfold weylDim
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [e1]
  unfold lamAt
  split_ifs
  · rfl
  · exact weylDim_dual (m + 1) (lam0 s)
end Formalism.MainNotions.Pf14
