-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.inner_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:09:24.33714+00:00
-- url     : https://prove2.me/submissions/2981ed11-9f6f-4d26-b366-bfcf492eeaa6

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_a9.hex_2b.Thm_LateralTheory_E_L_prim_locPf_prim_pow_q
import Theorems.hex_9c.hex_70.Thm_LateralTheory_E_L_prim_locPf_unit_sub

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
theorem _root_.solution {j : ℕ} (hj0 : 0 < j) (hjq : j < q) :
    ∑ a ∈ Finset.range q, (ζ.1 ^ ((q - 1) * j)) ^ a = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))).symm⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hz : ζ.1 ^ (k + 1) = 1 := by rw [show k + 1 = q by omega]; exact prim_pow_q ζ
  have hik : i < k := by omega
  have e1 : (q - 1) * (i + 1) = (k + 1) * i + (k - i) := by
    rw [show q - 1 = k by omega]; zify [hik.le]; ring
  have hw : ζ.1 ^ ((q - 1) * (i + 1)) = ζ.1 ^ (k - i) := by
    rw [e1, pow_add, pow_mul, hz, one_pow, one_mul]
  have hu : IsUnit (ζ.1 ^ (k - i) - 1) := unit_sub ζ (by omega) (by omega)
  have hwq : (ζ.1 ^ (k - i)) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, prim_pow_q, one_pow]
  rw [hw]
  have h2 := geom_sum_mul (ζ.1 ^ (k - i)) q
  rw [hwq, sub_self] at h2
  exact (hu.mul_left_eq_zero).1 h2
end LateralTheory.E.L_prim_locPf
