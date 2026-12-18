-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3_min_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:38:29.51676+00:00
-- url     : https://prove2.me/submissions/bcfa0a74-6b9b-444a-9aa2-3dd5cf3db412

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_f3.hex_26.Thm_CarbonPricingTraffic_example_4_3

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let ystar : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 1 / 2 else 3 / 4
    ystar ∈ N.feasible ∧ Inst.totalExt g () ystar = 55 / 8 ∧
      (∀ x ∈ N.feasible, 55 / 8 ≤ Inst.totalExt g () x) ∧
      ∀ t : ℝ, 1 / 2 < t → ∀ x ∈ N.WE τ g (fun _ => t),
        Inst.totalExt g () x = 64 / 55 * (55 / 8) := by
  intro N xsv xwt τ g ystar
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
  obtain ⟨f01, f02, f10, f12, f20, f21⟩ : ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0) ∧
      ((1 : Fin 3) ≠ 2) ∧ ((2 : Fin 3) ≠ 0) ∧ ((2 : Fin 3) ≠ 1) := by decide
  have hG : ∀ x : N.Flow, Inst.totalExt g () x =
      xsv x ^ 2 + xwt x ^ 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩) := by
    intro x
    simp only [Inst.totalExt]
    rw [hsum]
    simp [g, xsv, xwt, f10, f20, f21]
    ring
  have hfeas : ∀ x ∈ N.feasible, x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 2 := by
    intro x hx
    have := hx.2 ()
    rw [Fin.sum_univ_three] at this
    exact this
  refine ⟨⟨fun ip => ?_, fun i => ?_⟩, ?_, fun x hx => ?_, fun t ht x hx => ?_⟩
  · simp only [ystar]; split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    simp only [ystar, f02, f12, if_false, if_true]
    norm_num
  · rw [hG]
    simp only [xsv, xwt, ystar, f02, f12, if_false, if_true]
    norm_num
  · rw [hG]
    have h := hfeas x hx
    simp only [xsv, xwt]
    have hc : x ⟨(), 2⟩ = 2 - x ⟨(), 0⟩ - x ⟨(), 1⟩ := by linarith
    rw [hc]
    nlinarith [sq_nonneg (x ⟨(), 0⟩ - 3 / 4), sq_nonneg (x ⟨(), 1⟩ - 3 / 4)]
  · obtain ⟨hWE, h8⟩ := (example_4_3.1 t ht)
    have hx' : x ∈ ({fun ip => if (ip.2 : Fin 3) = 2 then 2 else 0} : Set N.Flow) := by
      rw [← hWE]; exact hx
    rw [Set.mem_singleton_iff] at hx'
    rw [hx']
    norm_num
    exact h8
