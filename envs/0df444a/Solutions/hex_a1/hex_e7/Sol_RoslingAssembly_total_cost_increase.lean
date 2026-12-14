-- Prove2me | solution 1 for RoslingAssembly.total_cost_increase
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:10.709467+00:00
-- url     : https://prove2.me/submissions/1b2caf2d-e94c-4d7d-8c9b-76d5debe5605

import Mathlib
import Definitions.hex_25.hex_f9.Def_RoslingAssembly_Network_B
import Definitions.hex_90.hex_2e.Def_RoslingAssembly_Network_M
import Definitions.hex_a8.hex_98.Def_RoslingAssembly_Network_Ms
import Definitions.hex_2c.hex_c4.Def_RoslingAssembly_Network_h

open RoslingAssembly

private lemma lead_time_split {N : ℕ} (net : Network N) (ℓ : Fin N → ℕ) (x : Fin N) :
    net.M ℓ x = ℓ x + net.Ms ℓ x := by
  have first (a b : Fin N) :
      b ∈ net.A a ↔ ∃ j, net.s a = some j ∧ (b = j ∨ b ∈ net.A j) := by
    simp only [Network.A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Relation.TransGen.head'_iff]
    simp only [Relation.reflTransGen_iff_eq_or_transGen]
  have smaller (a b : Fin N) (h : b ∈ net.A a) : b < a := by
    simp only [Network.A, Finset.mem_filter, Finset.mem_univ, true_and] at h
    induction h with
    | single e => exact net.s_lt _ _ e
    | tail _ e ih => exact lt_trans (net.s_lt _ _ e) ih
  unfold Network.M Network.Ms
  cases hs : net.s x with
  | none =>
    have hA : net.A x = ∅ := by
      ext b
      simp [first x b, hs]
    simp [hA]
  | some j =>
    have hA : net.A x = insert j (net.A j) := by
      ext b
      simp [first x b, hs]
    have hj : j ∉ net.A j := fun h => lt_irrefl j (smaller j j h)
    rw [hA, Finset.sum_insert hj]
    rfl

theorem solution {N : ℕ} (net : Network N) (ℓ : Fin N → ℕ) (H : Fin N → ℝ) (α : ℝ)
    (hα : 0 < α ∧ α ≤ 1) (i : Fin N) :
    (α < 1 →
      ∑ k ∈ net.B i, net.h H k * α ^ ℓ k * (α ^ (-((net.M ℓ k : ℤ) - net.M ℓ i)) - 1) / (1 - α) +
          (net.h H i * α ^ ℓ i + ∑ k ∈ net.B i, net.h H k * α ^ ℓ k) / (1 - α) =
        α ^ ℓ i * (net.h H i +
          ∑ k ∈ net.B i, net.h H k * α ^ (-((net.Ms ℓ k : ℤ) - net.Ms ℓ i))) / (1 - α)) ∧
    (α < 1 →
      (α ^ ℓ i * (net.h H i +
          ∑ k ∈ net.B i, net.h H k * α ^ (-((net.Ms ℓ k : ℤ) - net.Ms ℓ i))) / (1 - α) < 0 ↔
        net.h H i * α ^ (-(net.Ms ℓ i : ℤ)) +
          ∑ k ∈ net.B i, net.h H k * α ^ (-(net.Ms ℓ k : ℤ)) < 0)) ∧
    (net.h H i + ∑ k ∈ net.B i, net.h H k * α ^ (-((net.Ms ℓ k : ℤ) - net.Ms ℓ i)) < 0 ↔
      net.h H i * α ^ (-(net.Ms ℓ i : ℤ)) +
        ∑ k ∈ net.B i, net.h H k * α ^ (-(net.Ms ℓ k : ℤ)) < 0) := by
  have hsign :
      net.h H i + ∑ k ∈ net.B i, net.h H k * α ^ (-((net.Ms ℓ k : ℤ) - net.Ms ℓ i)) < 0 ↔
      net.h H i * α ^ (-(net.Ms ℓ i : ℤ)) +
        ∑ k ∈ net.B i, net.h H k * α ^ (-(net.Ms ℓ k : ℤ)) < 0 := by
    have scale (k : Fin N) :
        net.h H k * α ^ (-((net.Ms ℓ k : ℤ) - net.Ms ℓ i)) * α ^ (-(net.Ms ℓ i : ℤ)) =
          net.h H k * α ^ (-(net.Ms ℓ k : ℤ)) := by
      rw [mul_assoc, ← zpow_add₀ hα.1.ne',
        show -((net.Ms ℓ k : ℤ) - net.Ms ℓ i) + -(net.Ms ℓ i : ℤ) = -(net.Ms ℓ k : ℤ) by ring]
    rw [← mul_lt_mul_iff_left₀ (zpow_pos hα.1 (-(net.Ms ℓ i : ℤ))),
      zero_mul, add_mul, Finset.sum_mul]
    simp only [scale]
  refine ⟨fun _ => ?_, fun hlt => ?_, hsign⟩
  · rw [← Finset.sum_div, ← add_div, add_left_comm, ← Finset.sum_add_distrib,
      mul_add, Finset.mul_sum, mul_comm (net.h H i)]
    apply congrArg (fun x : ℝ => (α ^ ℓ i * net.h H i + x) / (1 - α))
    refine Finset.sum_congr rfl fun k _ => ?_
    have exp_eq : (ℓ k : ℤ) + -((net.M ℓ k : ℤ) - net.M ℓ i) =
        (ℓ i : ℤ) + -((net.Ms ℓ k : ℤ) - net.Ms ℓ i) := by
      rw [lead_time_split net ℓ k, lead_time_split net ℓ i, Nat.cast_add, Nat.cast_add]
      ring
    rw [mul_sub, mul_one, sub_add_cancel, mul_assoc, mul_left_comm (α ^ ℓ i) (net.h H k),
      ← zpow_natCast α (ℓ k), ← zpow_natCast α (ℓ i), ← zpow_add₀ hα.1.ne',
      ← zpow_add₀ hα.1.ne', exp_eq]
  · have pos_factor (x : ℝ) : α ^ ℓ i * x < 0 ↔ x < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (pow_pos hα.1 (ℓ i)) (b := x) (c := 0))
    rw [div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, pos_factor, hsign]
