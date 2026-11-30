-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.filteredGreedyDiscountTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:02:30.715323+00:00
-- url     : https://prove2.me/submissions/de5c1660-d297-465c-bc9c-48e5683bd815

import Mathlib
import Theorems.hex_e2.hex_82.Thm_Kyprianou_Ch06_WorkerC1_greedyDiscountTailInterlacing
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal) (hx : ∀ n, x (n+1) = R (x n))
    (hy : ∀ n, y (n+1) = R (y n)) (hxm : Monotone x) (hym : Monotone y)
    (p : WithTop NNReal → Prop) [DecidablePred p]
    (hp : ∀ a b, a ≤ b → p a → p b)
    (he : ∃ i, p (x i))
    (hlo : ∀ i, p (x i) → y 0 ≤ x i)
    (hhi : ∀ i, ¬ p (x i) → x i ≤ y 0)
    (hzero : x 0 ≤ y 0)
    (f : WithTop NNReal → Real) (hf : Antitone f) (hn : ∀ t, 0 ≤ f t)
    (hsx : Summable (fun i => f (x i))) (hsy : Summable (fun i => f (y i))) :
    0 ≤ (∑' i, f (y i)) - (∑' i, if p (x i) then f (x i) else 0) ∧
      (∑' i, f (y i)) - (∑' i, if p (x i) then f (x i) else 0) ≤ f (y 0) := by
  let k := Nat.find he
  have hk : p (x k) := Nat.find_spec he
  have hiff (i : Nat) : p (x i) ↔ k ≤ i :=
    ⟨fun hi => Nat.find_min' he hi, fun hi => hp _ _ (hxm hi) hk⟩
  have hxy : x k ≤ y 1 := by
    cases hk0 : k with
    | zero => exact hzero.trans (hym (by omega))
    | succ j =>
      rw [hx,hy]
      apply hR
      exact hhi j (fun hpj => by have h := (hiff j).mp hpj; rw [hk0] at h; omega)
  let z (i : Nat) := x (i+k)
  have hz (i : Nat) : z (i+1) = R (z i) := by
    dsimp [z]
    rw [show i+1+k = i+k+1 by omega, hx]
  have hsz : Summable (fun i => f (z i)) :=
    hsx.comp_injective (fun a b h => Nat.add_right_cancel h)
  have hB := Kyprianou.Ch06.WorkerC1.greedyDiscountTailInterlacing R hR z y hz hy
    (by simpa [z] using hlo k hk) (by simpa [z] using hxy) f hf hn hsz hsy
  let g (i : Nat) := if p (x i) then f (x i) else 0
  have hsg : Summable g := Summable.of_nonneg_of_le
    (fun i => by dsimp [g]; split_ifs <;> simp [hn])
    (fun i => by dsimp [g]; split_ifs <;> simp [hn]) hsx
  have hprefix : ∑ i ∈ Finset.range k, g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun h => (not_le_of_gt (Finset.mem_range.mp hi)) ((hiff i).mp h))
  have htail (i : Nat) : g (i+k) = f (z i) := by
    dsimp [g,z]
    rw [if_pos ((hiff _).mpr (by omega))]
  have hsum := hsg.sum_add_tsum_nat_add k
  rw [hprefix,zero_add] at hsum
  have heq : (∑' i, g i) = ∑' i, f (z i) := by
    rw [← hsum]
    exact tsum_congr htail
  change 0 ≤ (∑' i, f (y i)) - (∑' i, g i) ∧
    (∑' i, f (y i)) - (∑' i, g i) ≤ f (y 0)
  rw [heq]
  exact hB
