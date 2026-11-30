-- Prove2me | solution 1 for Formalism.BasicNotions.posPl_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:50.132093+00:00
-- url     : https://prove2.me/submissions/041d83d0-979f-4c5c-a48f-5e16999a9be3

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
import Theorems.hex_e7.hex_fe.Thm_Formalism_BasicNotions_posPl_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) (p : ℕ) (z : Bool × HH D) (a b : ℕ) (ha : a < nP D p) (hb : b < nP D p)
    (h : posPl D p z a = posPl D p z b) : a = b := by
  have key : ∀ a b : ℕ, a ≤ b → b < nP D p → posPl D p z a = posPl D p z b → a = b := by
    intro a b hab hb h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [← posPl_add] at h
    have hd := posPl_fix D p _ c h.symm
    have hc : c = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  rcases le_total a b with hab | hab
  · exact key a b hab hb h
  · exact (key b a hab ha h.symm).symm
end Formalism.BasicNotions
