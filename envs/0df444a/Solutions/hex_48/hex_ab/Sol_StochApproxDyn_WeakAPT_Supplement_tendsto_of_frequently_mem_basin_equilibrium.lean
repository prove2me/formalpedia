-- Prove2me | solution 1 for StochApproxDyn.WeakAPT.Supplement.tendsto_of_frequently_mem_basin_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:43.001077+00:00
-- url     : https://prove2.me/submissions/c32f3674-0b1c-46b6-94a9-f1d13eb66d0b

import Mathlib
import Definitions.hex_1f.hex_89.Def_StochApproxDyn_LimitSet_AsymptoticPseudotrajectory
import Definitions.hex_81.hex_65.Def_StochApproxDyn_LimitSet_Attractor

open scoped NNReal
open Filter

open StochApproxDyn

/-- Theorem 6.9 (Benaïm 1999, p. 28). Let `Φ` be a semiflow on a locally compact metric space `M`
and `X` an asymptotic pseudotrajectory of `Φ`. Let `e` be an asymptotically stable equilibrium
(an equilibrium `e` such that `{e}` is an attractor, p. 22) with basin of attraction `W`, and let
`K ⊆ W` be compact. If `X(t_k) ∈ K` for some sequence `t_k → ∞`, then `X(t) → e` as `t → ∞`. -/
theorem solution {M : Type*} [MetricSpace M]
    [LocallyCompactSpace M] (Φ : Flow ℝ≥0 M) (X : ℝ≥0 → M)
    (hX : StochApproxDyn.LimitSet.IsAsymptoticPseudotrajectory Φ X) (e : M)
    (he : StochApproxDyn.LimitSet.IsAttractor Φ {e}) (K : Set M) (hK : IsCompact K)
    (hKW : K ⊆ StochApproxDyn.LimitSet.basin Φ {e}) (τ : ℕ → ℝ≥0)
    (hτ : Tendsto τ atTop atTop) (hτK : ∀ k, X (τ k) ∈ K) :
    Tendsto X atTop (nhds e) := by
      obtain ⟨hXc, hX⟩ := hX
      obtain ⟨-, -, -, W, hW, hatt⟩ := he
      simp only [Metric.infDist_singleton] at hatt
      have hW' : W ∈ nhds e := by simpa [nhdsSet_singleton] using hW
      obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW'
      -- uniform attraction on the compact set `K`
      have hunif : ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → ∀ x ∈ K, dist (Φ t x) e < r / 2 := by
        refine hK.induction_on (p := fun s => ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → ∀ x ∈ s,
          dist (Φ t x) e < r / 2) ?_ ?_ ?_ ?_
        · exact ⟨0, fun t _ x hx => absurd hx (Set.notMem_empty x)⟩
        · rintro s t hst ⟨T, hT⟩
          exact ⟨T, fun u hu x hx => hT u hu x (hst hx)⟩
        · rintro s t ⟨T, hT⟩ ⟨T', hT'⟩
          refine ⟨max T T', fun u hu x hx => ?_⟩
          rcases hx with hx | hx
          · exact hT u ((le_max_left _ _).trans hu) x hx
          · exact hT' u ((le_max_right _ _).trans hu) x hx
        · intro x hx
          have hb : Tendsto (fun t : ℝ≥0 => dist (Φ t x) e) atTop (nhds 0) := by
            have := hKW hx
            simpa only [StochApproxDyn.LimitSet.basin, Set.mem_ofPred_eq,
              Metric.infDist_singleton] using this
          obtain ⟨s, hs⟩ := (hb.eventually (gt_mem_nhds hr)).exists
          obtain ⟨t₀, ht₀⟩ := hatt (r / 2) (half_pos hr)
          have hcont : Continuous (fun y => Φ s y) := Φ.continuous continuous_const continuous_id
          have hopen : {y | dist (Φ s y) e < r} ∈ nhds x :=
            (isOpen_lt (hcont.dist continuous_const) continuous_const).mem_nhds hs
          refine ⟨_, mem_nhdsWithin_of_mem_nhds hopen, t₀ + s, fun t ht y hy => ?_⟩
          have hts : t = (t - s) + s := (tsub_add_cancel_of_le (le_add_self.trans ht)).symm
          rw [hts, Φ.map_add]
          exact ht₀ _ (le_tsub_of_add_le_right ht) _ (hrW hy)
      obtain ⟨T, hT⟩ := hunif
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hδ : 0 < min ε r := lt_min hε hr
      obtain ⟨T₀, hT₀⟩ := hatt (min ε r / 2) (half_pos hδ)
      obtain ⟨a, ha⟩ := hX (T + 1) (by positivity) (r / 2) (half_pos hr)
      obtain ⟨b, hb⟩ := hX (2 * (T₀ + 1)) (by positivity) (min ε r / 2) (half_pos hδ)
      obtain ⟨k, hk⟩ := (hτ.eventually (eventually_ge_atTop (max a b))).exists
      have hstart : dist (X (τ k + T)) e < r := by
        have h1 := ha (τ k) ((le_max_left _ _).trans hk) T le_self_add
        have h2 := hT T le_rfl _ (hτK k)
        have h3 := dist_triangle (X (τ k + T)) (Φ T (X (τ k))) e
        linarith
      have hstep : ∀ t : ℝ≥0, b ≤ t → dist (X t) e < r → ∀ h : ℝ≥0, T₀ + 1 ≤ h →
          h ≤ 2 * (T₀ + 1) → dist (X (t + h)) e < min ε r := by
        intro t ht hd h h1 h2
        have h3 := hb t ht h h2
        have h4 := hT₀ h (le_self_add.trans h1) (X t) (hrW hd)
        have h5 := dist_triangle (X (t + h)) (Φ h (X t)) e
        linarith
      have hbs : b ≤ τ k + T := ((le_max_right _ _).trans hk).trans le_self_add
      have hind : ∀ n : ℕ, dist (X (τ k + T + n * (T₀ + 1))) e < r := by
        intro n
        induction n with
        | zero => simpa using hstart
        | succ n ih =>
          have h1 := hstep _ (hbs.trans le_self_add) ih (T₀ + 1) le_rfl
            (by rw [two_mul]; exact le_self_add)
          have h2 : τ k + T + ((n + 1 : ℕ) : ℝ≥0) * (T₀ + 1)
              = τ k + T + n * (T₀ + 1) + (T₀ + 1) := by push_cast; ring
          rw [h2]
          exact h1.trans_le (min_le_right _ _)
      refine ⟨τ k + T + (T₀ + 1), fun t ht => ?_⟩
      have hpos : (0 : ℝ≥0) < T₀ + 1 := by positivity
      obtain ⟨u, rfl⟩ := exists_add_of_le ht
      have hfl : (⌊u / (T₀ + 1)⌋₊ : ℝ≥0) * (T₀ + 1) ≤ u :=
        (le_div_iff₀ hpos).1 (Nat.floor_le zero_le)
      have hfu : u < ((⌊u / (T₀ + 1)⌋₊ : ℝ≥0) + 1) * (T₀ + 1) :=
        (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one _)
      generalize (⌊u / (T₀ + 1)⌋₊) = n at hfl hfu
      obtain ⟨v, rfl⟩ := exists_add_of_le hfl
      have hv : v ≤ T₀ + 1 := by
        rw [add_mul, one_mul] at hfu
        exact (lt_of_add_lt_add_left hfu).le
      have h1 := hstep _ (hbs.trans le_self_add) (hind n) (T₀ + 1 + v) le_self_add
        (by rw [two_mul]; exact add_le_add_right hv _)
      have h2 : τ k + T + (T₀ + 1) + (n * (T₀ + 1) + v)
          = τ k + T + n * (T₀ + 1) + (T₀ + 1 + v) := by ring
      rw [h2]
      exact h1.trans_le (min_le_left _ _)
