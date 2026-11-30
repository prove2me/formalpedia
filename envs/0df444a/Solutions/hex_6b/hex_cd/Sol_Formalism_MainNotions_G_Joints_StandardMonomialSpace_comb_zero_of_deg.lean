-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_zero_of_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:28.58017+00:00
-- url     : https://prove2.me/submissions/1ea7f1fe-1fea-447d-95f8-78690e54bbd9

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_a1.hex_db.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_hstrip_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {n N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (P : PPath n N LL B) (k : Fin (N + 1))
    (h : ∀ l : Fin N, l.val < k.val → B l = 0) : P.mu k = 0 := by
  induction k using Fin.induction with
  | zero => exact P.zero
  | succ l ih =>
    have ih' := ih (fun l' hl' => h l' (by
      have h1 : l'.val < l.val := hl'
      show l'.val < l.val + 1
      omega))
    have hB := h l (by show l.val < l.val + 1; omega)
    have hs := P.step l
    rw [hB] at hs
    by_cases hv : LL.vec l = true
    · rw [if_pos hv] at hs
      rw [comb_hstrip_zero hs, ih']
    · rw [if_neg hv] at hs
      rw [← comb_hstrip_zero hs, ih']
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
