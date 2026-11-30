-- Prove2me | solution 1 for GlobalTheory.CentralExt.sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:12.664725+00:00
-- url     : https://prove2.me/submissions/96e14ea4-ab0b-4582-a7c8-e2f789c4654e

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSqStatement
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZMod
import Theorems.hex_d2.hex_2d.Thm_GlobalTheory_CentralExt_commutator_sl2_zmod
import Theorems.hex_fb.hex_1b.Thm_GlobalTheory_CentralExt_slTwo_zmod_mul_crt_exists_and_eq_one
import Theorems.hex_9b.hex_7f.Thm_GlobalTheory_CentralExt_glue
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_df.hex_0d.Thm_GlobalTheory_T_sq_eq_one_of_mem_ker_commutator_central_ext_sl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct commutatorElement
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.CentralExt
namespace GlobalTheory.CentralExt
theorem _root_.solution (l n : ℕ) (hl : l.Prime) (m : ℕ) : 0 < m → Nat.Coprime m (6 * l) →
    ∀ (E : Type) [Group E] (π : E →* Matrix.SpecialLinearGroup (Fin 2) (ZMod m)),
      Function.Surjective π → π.ker ≤ Subgroup.center E → (∀ x ∈ π.ker, x ^ (l ^ n) = 1) →
      ∀ x ∈ π.ker, x ∈ commutator E → x ^ 2 = 1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha =>
    intro _ hm
    have hp' : Nat.Coprime p (6 * l) := Nat.Coprime.coprime_dvd_left (dvd_pow_self p ha.ne') hm
    have hnd : ¬ p ∣ 6 * l := (Nat.Prime.coprime_iff_not_dvd hp).1 hp'
    refine GlobalTheory.T.sq_eq_one_of_mem_ker_commutator_central_ext_sl l n p a hl hp ?_ ?_
    · refine hp.five_le_of_ne_two_of_ne_three ?_ ?_ <;> rintro rfl <;> apply hnd <;> omega
    · rintro rfl
      exact hnd (dvd_mul_left _ _)
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _ _ E _ π _ hc _ x _ hxc
    have hcen : ∀ e : E, e ∈ Subgroup.center E := fun e => hc (by
      rw [MonoidHom.mem_ker]; ext i j; exact Subsingleton.elim _ _)
    have : commutator E = ⊥ := by
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro e _
      exact Subgroup.mem_centralizer_iff.2 fun g _ => Subgroup.mem_center_iff.1 (hcen e) g
    rw [this, Subgroup.mem_bot] at hxc
    rw [hxc, one_pow]
  | coprime a b ha hb hab iha ihb =>
    intro _ hm
    have hma : Nat.Coprime a (6 * l) := Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hm
    have hmb : Nat.Coprime b (6 * l) := Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hm
    exact glue (l ^ n) _ _ _ _ _ (slTwo_zmod_mul_crt_exists_and_eq_one a b hab).1 (slTwo_zmod_mul_crt_exists_and_eq_one a b hab).2
      (commutator_sl2_zmod a (Nat.Coprime.coprime_dvd_right (dvd_mul_right 6 l) hma))
      (iha (by omega) hma) (ihb (by omega) hmb)
end GlobalTheory.CentralExt
