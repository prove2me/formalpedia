-- Prove2me | solution 1 for GlobalTheory.RowLev.exists_addEquiv_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:36.627947+00:00
-- url     : https://prove2.me/submissions/c41c65f7-d250-459e-9115-ae8d62ce9598

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_22.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev
namespace GlobalTheory.RowLev
theorem _root_.solution {Q : Type} [AddCommGroup Q] {p N : ℕ} [hp : Fact p.Prime] [Module (ZMod p) Q]
    (hc : Nat.card Q = p ^ N) : Nonempty (Q ≃+ (Fin N → ZMod p)) := by
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.out.ne_zero)
  have hr : Module.finrank (ZMod p) Q = N := by
    apply Nat.pow_right_injective hp.out.two_le
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q)
    rw [Nat.card_zmod, hc] at this
    exact this.symm
  exact ⟨(Module.finBasisOfFinrankEq (ZMod p) Q hr).equivFun.toAddEquiv⟩
end GlobalTheory.RowLev
