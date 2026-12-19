-- Prove2me | solution 1 for ProperEqExtensive.Sec2.tendsto_iff_profDist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:19:10.76001+00:00
-- url     : https://prove2.me/submissions/374ac85d-ed2e-424e-82fc-0a1e15a84fae

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem coord_le_profDist (Γ : EFG) (x y : Γ.Profile) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    |x i σ - y i σ| ≤ Γ.profDist x y := by
  unfold EFG.profDist
  apply Real.abs_le_sqrt
  have h1 : (x i σ - y i σ) ^ 2 ≤ ∑ τ, (x i τ - y i τ) ^ 2 :=
    Finset.single_le_sum (f := fun τ => (x i τ - y i τ) ^ 2) (fun τ _ => sq_nonneg _)
      (Finset.mem_univ σ)
  have h2 : ∑ τ, (x i τ - y i τ) ^ 2 ≤ ∑ j, ∑ τ, (x j τ - y j τ) ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑ τ, (x j τ - y j τ) ^ 2)
      (fun j _ => Finset.sum_nonneg fun τ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

theorem tendsto_iff_profDist' (Γ : EFG) (xt : ℕ → Γ.Profile) (x : Γ.Profile) :
    Tendsto xt atTop (𝓝 x) ↔ Tendsto (fun t => Γ.profDist (xt t) x) atTop (𝓝 0) := by
  constructor
  · intro hlim
    have hc : Continuous fun y : Γ.Profile => Γ.profDist y x := by
      unfold EFG.profDist
      fun_prop
    have h0 : Γ.profDist x x = 0 := by simp [EFG.profDist]
    have := (hc.tendsto x).comp hlim
    rwa [h0] at this
  · intro hd
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun σ => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hd
    rw [Real.norm_eq_abs]
    exact coord_le_profDist Γ (xt t) x i σ

end ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology in
theorem solution (Γ : EFG) (xt : ℕ → Γ.Profile) (x : Γ.Profile) :
    Tendsto xt atTop (𝓝 x) ↔ Tendsto (fun t => Γ.profDist (xt t) x) atTop (𝓝 0) :=
  ProperEqExtensive.Sec2.tendsto_iff_profDist' Γ xt x
