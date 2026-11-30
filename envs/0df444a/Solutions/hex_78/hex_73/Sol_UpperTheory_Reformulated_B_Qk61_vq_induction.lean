-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qk61.vq_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:10.103453+00:00
-- url     : https://prove2.me/submissions/a47c2767-ecf7-4f0a-99b7-bb0c285c4c88

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_77.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VqInduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qk61
theorem _root_.solution :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {D : GlobalTheory.UPel.HT.Datum p}
      {P : TensorProduct ℚ (GlobalTheory.LKTrip.AfP p) (UpperTheory.Reformulated.B.Qk61.VQ D) → Prop},
      P (0 : TensorProduct ℚ (GlobalTheory.LKTrip.AfP p) (UpperTheory.Reformulated.B.Qk61.VQ D)) →
        (∀ (x y : TensorProduct ℚ (GlobalTheory.LKTrip.AfP p) (UpperTheory.Reformulated.B.Qk61.VQ D)), P x → P y → P (x + y)) →
          (∀ (a : GlobalTheory.LKTrip.AfP p) (t : ℚ) (x : D.La), P (a ⊗ₜ[ℚ] (t ⊗ₜ[ℤ] x))) →
            ∀ (v : TensorProduct ℚ (GlobalTheory.LKTrip.AfP p) (UpperTheory.Reformulated.B.Qk61.VQ D)), P v := by
  intro p _ D P h0 hadd htmul v
  induction v using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact h0
    | tmul t x => exact htmul a t x
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact hadd _ _ hx hy
end UpperTheory.Reformulated.B.Qk61
