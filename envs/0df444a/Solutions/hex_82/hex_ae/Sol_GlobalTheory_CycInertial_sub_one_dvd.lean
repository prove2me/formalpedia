-- Prove2me | solution 1 for GlobalTheory.CycInertial.sub_one_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:12:46.372095+00:00
-- url     : https://prove2.me/submissions/3cd4f971-0bbd-4fed-bfdb-6f82029981e8

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution [CharZero K] {l k : ℕ} [Fact l.Prime] {z : K}
    (hz : IsPrimitiveRoot z (l ^ (k + 1))) :
    gen z - 1 ∣ (l : Algebra.adjoin ℤ ({z} : Set K)) := by
  have hl := (Fact.out : l.Prime)
  have hζ : IsPrimitiveRoot (z ^ l ^ k) l := by
    have := hz.pow_of_dvd (pow_ne_zero k hl.ne_zero) (pow_dvd_pow l k.le_succ)
    rwa [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hl.pos k)] at this
  have hsum := hζ.geom_sum_eq_zero hl.one_lt
  have key : (l : Algebra.adjoin ℤ ({z} : Set K)) =
      ∑ i ∈ Finset.range l, (1 - (gen z ^ l ^ k) ^ i) := by
    apply Subtype.ext
    push_cast [coe_gen]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  rw [key]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← neg_sub ((gen z ^ l ^ k) ^ i) 1, dvd_neg, ← pow_mul]
  exact sub_one_dvd_pow_sub_one _ _
end GlobalTheory.CycInertial
