-- Prove2me | solution 1 for BOLDSelect.Balance.proportions_converge_of_limit_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:10:15.957934+00:00
-- url     : https://prove2.me/submissions/b9f70ef1-6df0-4127-a387-2be85591f0f8

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {J : Type*}
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (μ : Fin M → ℝ)
    (hsum : ∀ n, ∑ x, N n x = n) (c : Fin M → ℝ) (hc : ∀ x, 0 < c x)
    (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (C : J → (Fin M → ℝ) → (Fin M → ℝ) → ℝ)
    (hC : ∀ j, Tendsto (fun n => C j (fun x => (N n x : ℝ) / n) (θ n)) atTop (𝓝 1))
    (hcont : ∀ j, ∀ q : Fin M → ℝ, (∀ x, 0 < q x) →
      ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => C j pθ.1 pθ.2) (q, μ))
    (huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, C j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, C j β μ = 1) → α = β) :
    ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, C j α μ = 1) ∧
      Tendsto (fun n => fun x => (N n x : ℝ) / n) atTop (𝓝 α) := by
  set p : ℕ → Fin M → ℝ := fun n => fun x => (N n x : ℝ) / n with hp
  set K : Set (Fin M → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, p n ∈ K := fun n => by
    intro x _
    have hle : N n x ≤ n := by
      have := single_le_sum (f := fun y => N n y) (fun _ _ => Nat.zero_le _) (mem_univ x)
      rwa [hsum n] at this
    refine ⟨by simp only [hp]; positivity, ?_⟩
    simp only [hp]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hle
  have hθv : Tendsto θ atTop (𝓝 μ) := tendsto_pi_nhds.2 hθ
  have hprop : ∀ q ∈ K, MapClusterPt q atTop p →
      ((∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧ ∀ j, C j q μ = 1) := fun q _ hq => by
    obtain ⟨ψ, hψ, hψq⟩ := hq.tendsto_subseq
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    have hcoord : ∀ x, Tendsto (fun k => p (ψ k) x) atTop (𝓝 (q x)) := fun x =>
      (continuous_apply x).continuousAt.tendsto.comp hψq
    have hlowk : ∀ x, ∀ᶠ k in atTop, c x ≤ p (ψ k) x := by
      intro x
      have h1 := hψt.eventually hlow
      have h2 := hψt.eventually (eventually_gt_atTop 0)
      filter_upwards [h1, h2] with k hk hk0
      simp only [hp]
      rw [le_div_iff₀ (by exact_mod_cast hk0)]
      exact hk x
    have hqpos : ∀ x, 0 < q x := fun x =>
      lt_of_lt_of_le (hc x) (ge_of_tendsto (hcoord x) (hlowk x))
    have hsum1 : ∀ᶠ k in atTop, ∑ x, p (ψ k) x = 1 := by
      filter_upwards [hψt.eventually (eventually_gt_atTop 0)] with k hk0
      simp only [hp]
      rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast hk0.ne')]
      exact_mod_cast hsum (ψ k)
    have hsumt : Tendsto (fun k => ∑ x, p (ψ k) x) atTop (𝓝 (∑ x, q x)) :=
      tendsto_finsetSum _ fun x _ => hcoord x
    have hq1 : ∑ x, q x = 1 :=
      tendsto_nhds_unique hsumt (tendsto_const_nhds.congr' (hsum1.mono fun k hk => hk.symm))
    refine ⟨hqpos, hq1, fun j => ?_⟩
    have hpair : Tendsto (fun k => (p (ψ k), θ (ψ k))) atTop (𝓝 (q, μ)) :=
      hψq.prodMk_nhds (hθv.comp hψt)
    have h1 := ((hcont j q hqpos).tendsto).comp hpair
    have h2 := (hC j).comp hψt
    exact tendsto_nhds_unique h1 h2
  obtain ⟨q0, hq0K, hq0⟩ := hKc.exists_mapClusterPt (f := atTop) (u := p) (by
      rw [map_le_iff_le_comap, ← tendsto_iff_comap]
      exact tendsto_principal.2 (Eventually.of_forall hmem))
  have h0 := hprop q0 hq0K hq0
  refine ⟨q0, h0, hKc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) ?_⟩
  intro q hqK hq
  exact huniq q q0 (hprop q hqK hq) h0


