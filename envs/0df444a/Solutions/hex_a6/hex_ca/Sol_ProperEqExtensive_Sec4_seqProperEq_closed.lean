-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperEq_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:23:40.550267+00:00
-- url     : https://prove2.me/submissions/443492c7-16b9-4771-ae82-a1cd349f7d3b

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_39.hex_94.Thm_ProperEqExtensive_Sec4_seqProperEq_approx
import Theorems.hex_34.hex_3c.Thm_ProperEqExtensive_Sec2_profDist_triangle
import Theorems.hex_bb.hex_b1.Thm_ProperEqExtensive_Sec2_tendsto_iff_profDist

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_closed' (Γ : EFG) (xk : ℕ → Γ.Profile) (x : Γ.Profile)
    (hk : ∀ k, Γ.IsSeqProperEq (xk k)) (hlim : Tendsto xk atTop (𝓝 x)) : Γ.IsSeqProperEq x := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose ε y hε0 hε1 hy hd using fun k : ℕ => seqProperEq_approx Γ (xk k) (hk k) _ _ (hpos k) (hpos k)
  refine ⟨y, ε, hε0, ?_, ?_, hy⟩
  · exact squeeze_zero (fun k => (hε0 k).le) (fun k => (hε1 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [Sec2.tendsto_iff_profDist]
    have h2 := (Sec2.tendsto_iff_profDist Γ xk x).1 hlim
    have hsum : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + Γ.profDist (xk k) x) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add h2
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hsum
    · have := (Sec2.profDist_triangle Γ (y k) (y k) (y k)).1
      have h := (Sec2.profDist_triangle Γ (y k) x (y k)).2.2
      have hs := (Sec2.profDist_triangle Γ (y k) x x).2.1
      linarith
    · have h := (Sec2.profDist_triangle Γ (y k) (xk k) x).2.2
      linarith [hd k]

end ProperEqExtensive.Sec4

open ProperEqExtensive Filter Topology in
theorem solution (Γ : EFG) (xk : ℕ → Γ.Profile) (x : Γ.Profile)
    (hk : ∀ k, Γ.IsSeqProperEq (xk k)) (hlim : Tendsto xk atTop (𝓝 x)) : Γ.IsSeqProperEq x :=
  ProperEqExtensive.Sec4.seqProperEq_closed' Γ xk x hk hlim
