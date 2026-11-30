-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.coprime_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:21.100171+00:00
-- url     : https://prove2.me/submissions/0ffb9538-9aec-424c-92dd-5782e3a86c4c

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_FiniteOrderUnipotent_end_mul_apply
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_FiniteOrderUnipotent_inj_core
import Theorems.hex_06.hex_7c.Thm_GlobalTheory_FiniteOrderUnipotent_comm_geom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution {g : ℕ} (hprim : ∀ x : A, ∃ j : ℕ, g ^ j • x = 0)
    (B : AddMonoid.End A) (n k : ℕ) (hB : B ^ n = 1) (hng : Nat.Coprime n g)
    (hk : ∀ x : A, g • x = 0 → ((B - 1) ^ k) x = 0) : B = 1 := by
  set Z : AddMonoid.End A := ∑ i ∈ range n, ∑ j ∈ range i, B ^ j with hZ
  have hS : (∑ i ∈ range n, B ^ i) = (n : AddMonoid.End A) + (B - 1) * Z := by
    rw [hZ, Finset.mul_sum]
    simp_rw [mul_geom_sum]
    rw [Finset.sum_sub_distrib]
    simp
  have hSN : (∑ i ∈ range n, B ^ i) * (B - 1) = 0 := by
    rw [geom_sum_mul, hB, sub_self]
  have hcZ : Commute (B - 1) (-Z) := by
    refine Commute.neg_right ?_
    exact Commute.sum_right _ _ _ fun i _ => comm_geom B i
  rw [← sub_eq_zero]
  ext y
  have hx := congrArg (fun F : AddMonoid.End A => F y) hSN
  simp only [end_mul_apply] at hx
  rw [hS] at hx
  change (n : AddMonoid.End A) ((B - 1) y) + (B - 1) (Z ((B - 1) y)) = (0 : AddMonoid.End A) y at hx
  have hx' : n • ((B - 1) y) = (B - 1) ((-Z) ((B - 1) y)) := by
    have e0 : (-Z) ((B - 1) y) = -(Z ((B - 1) y)) := rfl
    rw [e0, map_neg, eq_neg_iff_add_eq_zero, ← AddMonoid.End.natCast_apply]
    exact hx
  simpa using inj_core hprim (B - 1) (-Z) hcZ k n hng hk _ hx'
end GlobalTheory.FiniteOrderUnipotent
