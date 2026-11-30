-- Prove2me | solution 1 for Formalism.HC.ModData.o_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:54:03.646095+00:00
-- url     : https://prove2.me/submissions/7726236c-ca2b-470b-9aa2-be0d05363e94

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_ef.hex_30.Thm_Formalism_HC_ModData_ord_eq
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_08.hex_d7.Thm_Formalism_HC_EvenData_ord_eq
import Theorems.hex_b7.hex_19.Thm_Formalism_HC_Frame_ofGroup_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)
namespace Formalism.HC.ModData
theorem _root_.solution : D.frame.o = Nat.card D.ξ.range := by
  have hker : D.p2.ker = Subgroup.zpowers D.gen := by
    ext x
    exact D.gen_spec x
  have hn0 : D.frame.n0 = Nat.card D.p2.ker := by
    rw [hker, Nat.card_zpowers, frame, Frame.ofGroup_order, addOrderOf_ofMul_eq_orderOf]
  have hs : D.p2.range = D.ξ.range := by
    ext b
    constructor
    · rintro ⟨⟨_, v, rfl⟩, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨D.eta v, v, rfl⟩, rfl⟩
  have hmul := Subgroup.card_mul_index D.p2.ker
  rw [Subgroup.index_ker, hs] at hmul
  unfold Frame.o
  rw [ord_eq, hn0, ← hmul]
  have hpos : 0 < Nat.card D.p2.ker := Nat.card_pos
  exact Nat.mul_div_cancel_left _ hpos
end Formalism.HC.ModData
