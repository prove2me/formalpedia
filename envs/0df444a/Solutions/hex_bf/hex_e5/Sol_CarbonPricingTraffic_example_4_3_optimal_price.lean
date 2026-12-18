-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3_optimal_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:25:16.916196+00:00
-- url     : https://prove2.me/submissions/e8291cec-92ed-47f1-adfc-61fbebe3bcc1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_f3.hex_26.Thm_CarbonPricingTraffic_example_4_3
import Theorems.hex_4f.hex_14.Thm_CarbonPricingTraffic_example_4_3_middle_regime
import Theorems.hex_4e.hex_54.Thm_CarbonPricingTraffic_example_4_3_min_budget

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
    ∀ t : ℝ, 0 < t → ∀ x ∈ N.WE τ g (fun _ => t),
      55 / 8 ≤ Inst.totalExt g () x ∧ (Inst.totalExt g () x = 55 / 8 ↔ t = 1 / 5) := by
  intro N xsv xwt τ g t ht x hx
  have hlow : 55 / 8 ≤ Inst.totalExt g () x := example_4_3_min_budget.2.2.1 x hx.1
  refine ⟨hlow, ?_⟩
  rcases lt_or_ge t (1 / 6) with h1 | h1
  · obtain ⟨hWE, h7⟩ := example_4_3.2 t ht h1
    have hx' : x ∈ ({fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1} : Set N.Flow) := by
      rw [← hWE]; exact hx
    rw [Set.mem_singleton_iff] at hx'
    rw [hx', h7]
    constructor
    · intro h; norm_num at h
    · intro h; rw [h] at h1; norm_num at h1
  rcases le_or_gt t (1 / 2) with h2 | h2
  · have hG := (example_4_3_middle_regime.1 t h1 h2).2 x hx
    rw [hG]
    have htpos : 0 < t := ht
    constructor
    · intro h
      have hu : 1 / (4 * t) = 5 / 4 := by nlinarith [sq_nonneg (1 / (4 * t) - 5 / 4)]
      field_simp at hu
      linarith
    · intro h; rw [h]; norm_num
  · obtain ⟨hWE, h8⟩ := example_4_3.1 t h2
    have hx' : x ∈ ({fun ip => if (ip.2 : Fin 3) = 2 then 2 else 0} : Set N.Flow) := by
      rw [← hWE]; exact hx
    rw [Set.mem_singleton_iff] at hx'
    rw [hx', h8]
    constructor
    · intro h; norm_num at h
    · intro h; rw [h] at h2; norm_num at h2
