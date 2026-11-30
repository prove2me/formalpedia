-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.zeta_mul_yy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:42.133431+00:00
-- url     : https://prove2.me/submissions/254d9631-0f2e-4cbd-adec-79fe13757e0b

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_a9.hex_2b.Thm_LateralTheory_E_L_prim_locPf_prim_pow_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (x : A)
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution (a : ℕ) : ζ.1 ^ a * yy ζ x a = x := by
  obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))).symm⟩
  have hz : ζ.1 ^ (k + 1) = 1 := by rw [show k + 1 = q by omega]; exact prim_pow_q ζ
  unfold yy
  rw [show q - 1 = k by omega]
  calc ζ.1 ^ a * (x * ζ.1 ^ (a * k)) = x * ζ.1 ^ (a + a * k) := by rw [pow_add]; ring
    _ = x * (ζ.1 ^ (k + 1)) ^ a := by rw [← pow_mul]; ring_nf
    _ = x := by rw [hz, one_pow, mul_one]
end LateralTheory.E.L_prim_locPf
