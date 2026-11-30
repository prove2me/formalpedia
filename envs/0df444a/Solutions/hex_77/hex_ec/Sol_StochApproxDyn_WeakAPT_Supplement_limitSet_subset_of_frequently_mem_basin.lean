-- Prove2me | solution 1 for StochApproxDyn.WeakAPT.Supplement.limitSet_subset_of_frequently_mem_basin
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:59.171123+00:00
-- url     : https://prove2.me/submissions/567d4bca-7891-4b1b-8eab-75d0527ad618

import Mathlib
import Definitions.hex_1f.hex_89.Def_StochApproxDyn_LimitSet_AsymptoticPseudotrajectory
import Definitions.hex_81.hex_65.Def_StochApproxDyn_LimitSet_Attractor

open scoped NNReal
open Filter

open StochApproxDyn

/-- Theorem 6.10 (Benaïm 1999, p. 29). Let `Φ` be a semiflow on a locally compact metric space
`M` and `X` an asymptotic pseudotrajectory of `Φ`. Let `A` be an attractor with basin `W` and let
`K ⊆ W` be compact. If `X(t_k) ∈ K` for some sequence `t_k → ∞`, then the limit set
`L(X) = ⋂_{t ≥ 0} closure X([t, ∞))` is contained in `A`. -/
theorem solution {M : Type*} [MetricSpace M]
    [LocallyCompactSpace M] (Φ : Flow ℝ≥0 M) (X : ℝ≥0 → M)
    (hX : StochApproxDyn.LimitSet.IsAsymptoticPseudotrajectory Φ X) (A : Set M)
    (hA : StochApproxDyn.LimitSet.IsAttractor Φ A) (K : Set M) (hK : IsCompact K)
    (hKW : K ⊆ StochApproxDyn.LimitSet.basin Φ A) (τ : ℕ → ℝ≥0)
    (hτ : Tendsto τ atTop atTop) (hτK : ∀ k, X (τ k) ∈ K) :
    StochApproxDyn.LimitSet.limitSet X ⊆ A := by
      obtain ⟨hAne, hAc, hAinv, W, hW, hWatt⟩ := hA
      obtain ⟨δ, hδ, hδW⟩ : ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ A ⊆ W := by
        obtain ⟨U, hUo, hAU, hUW⟩ := mem_nhdsSet_iff_exists.1 hW
        obtain ⟨δ, hδ, h⟩ := hAc.exists_thickening_subset_open hUo hAU
        exact ⟨δ, hδ, h.trans hUW⟩
      have memW : ∀ x : M, Metric.infDist x A < δ → x ∈ W := fun x hx =>
        hδW ((Metric.mem_thickening_iff_infDist_lt hAne).2 hx)
      -- uniform attraction on `K`
      have hKT : ∃ T₁ : ℝ≥0, ∀ x ∈ K, ∃ s : ℝ≥0, s ≤ T₁ ∧ Φ s x ∈ W := by
        refine hK.induction_on (p := fun S => ∃ T₁ : ℝ≥0, ∀ x ∈ S, ∃ s : ℝ≥0, s ≤ T₁ ∧ Φ s x ∈ W)
          ?_ ?_ ?_ ?_
        · exact ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩
        · rintro s t hst ⟨T₁, h⟩
          exact ⟨T₁, fun x hx => h x (hst hx)⟩
        · rintro s t ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
          refine ⟨max T₁ T₂, ?_⟩
          rintro x (hx | hx)
          · obtain ⟨r, hr, hr'⟩ := h₁ x hx
            exact ⟨r, hr.trans (le_max_left _ _), hr'⟩
          · obtain ⟨r, hr, hr'⟩ := h₂ x hx
            exact ⟨r, hr.trans (le_max_right _ _), hr'⟩
        · intro x hx
          have hx' : Tendsto (fun t : ℝ≥0 => Metric.infDist (Φ t x) A) atTop (nhds 0) := hKW hx
          obtain ⟨s, hs⟩ := (hx'.eventually_lt_const hδ).exists
          have hcont : Continuous fun y => Metric.infDist (Φ s y) A :=
            (Metric.continuous_infDist_pt A).comp (Φ.continuous_toFun s)
          have hnhds : {y | Metric.infDist (Φ s y) A < δ} ∈ nhds x :=
            (isOpen_lt hcont continuous_const).mem_nhds hs
          exact ⟨_, mem_nhdsWithin_of_mem_nhds hnhds, s, fun y hy => ⟨s, le_rfl, memW _ hy⟩⟩
      obtain ⟨T₁, hT₁⟩ := hKT
      -- main estimate
      have key : ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ t₁ : ℝ≥0, ∀ u, t₁ ≤ u → Metric.infDist (X u) A < ε := by
        intro ε hε hεδ
        obtain ⟨t₀, ht₀⟩ := hWatt (ε / 2) (half_pos hε)
        obtain ⟨T, hTdef⟩ : ∃ T : ℝ≥0, T = T₁ + t₀ + 1 := ⟨_, rfl⟩
        have hTpos : 0 < T := by rw [hTdef]; positivity
        have hflow : ∀ x ∈ W ∪ K, ∀ h : ℝ≥0, T ≤ h → Metric.infDist (Φ h x) A < ε / 2 := by
          have haux : ∀ x, (∃ s : ℝ≥0, s ≤ T₁ ∧ Φ s x ∈ W) → ∀ h : ℝ≥0, T ≤ h →
              Metric.infDist (Φ h x) A < ε / 2 := by
            rintro x ⟨s, hs, hsW⟩ h hh
            have h1 : t₀ + s ≤ h := by
              refine le_trans ?_ hh
              rw [hTdef]
              calc t₀ + s ≤ t₀ + T₁ := by gcongr
                _ = T₁ + t₀ := add_comm _ _
                _ ≤ T₁ + t₀ + 1 := le_self_add
            obtain ⟨c, rfl⟩ := exists_add_of_le h1
            have h2 : t₀ + s + c = (t₀ + c) + s := by ring
            rw [h2, Φ.map_add]
            exact ht₀ _ le_self_add _ hsW
          rintro x (hx | hx)
          · exact haux x ⟨0, zero_le, by rw [Φ.map_zero_apply]; exact hx⟩
          · exact haux x (hT₁ x hx)
        obtain ⟨t₂, ht₂⟩ := hX.2 (T + T) (add_pos hTpos hTpos) (ε / 2) (half_pos hε)
        have step : ∀ s, t₂ ≤ s → X s ∈ W ∪ K → ∀ h : ℝ≥0, T ≤ h → h ≤ T + T →
            Metric.infDist (X (s + h)) A < ε := by
          intro s hs hsW h hTh hh2
          have h1 := ht₂ s hs h hh2
          have h2 := hflow _ hsW h hTh
          have h3 := Metric.infDist_le_infDist_add_dist (s := A) (x := X (s + h)) (y := Φ h (X s))
          linarith
        obtain ⟨k, hk⟩ := (hτ.eventually_ge_atTop t₂).exists
        have ind : ∀ n : ℕ, ∀ c : ℝ≥0, c ≤ n * T → Metric.infDist (X (τ k + (T + c))) A < ε := by
          intro n
          induction n with
          | zero =>
            intro c hc
            have hc0 : c = 0 := by simpa using hc
            subst hc0
            exact step _ hk (Or.inr (hτK k)) _ le_self_add (by simp)
          | succ n ih =>
            intro c hc
            rcases le_total c T with hcT | hcT
            · exact step _ hk (Or.inr (hτK k)) _ le_self_add (by gcongr)
            · obtain ⟨d, rfl⟩ := exists_add_of_le hcT
              have hd : d ≤ n * T := by
                have : T + d ≤ T + n * T := by
                  calc T + d ≤ ((n + 1 : ℕ) : ℝ≥0) * T := hc
                    _ = T + n * T := by push_cast; ring
                exact le_of_add_le_add_left this
              have h1 := ih d hd
              have h2 := step (τ k + (T + d)) (hk.trans le_self_add)
                (Or.inl (memW _ (h1.trans_le hεδ))) T le_rfl le_self_add
              have h3 : τ k + (T + (T + d)) = τ k + (T + d) + T := by ring
              rw [h3]; exact h2
        refine ⟨τ k + T, fun u hu => ?_⟩
        obtain ⟨c, rfl⟩ := exists_add_of_le hu
        obtain ⟨n, hn⟩ := exists_nat_ge (c / T)
        rw [add_assoc]
        exact ind n c ((div_le_iff₀ hTpos).1 hn)
      intro x hx
      rw [← hAc.isClosed.closure_eq, Metric.mem_closure_iff_infDist_zero hAne]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) Metric.infDist_nonneg
      obtain ⟨t₁, ht₁⟩ := key (min ε δ) (lt_min hε hδ) (min_le_right _ _)
      have hx1 : x ∈ closure (X '' Set.Ici t₁) := Set.mem_iInter.1 hx t₁
      have hcl : IsClosed {y : M | Metric.infDist y A ≤ ε} :=
        isClosed_le (Metric.continuous_infDist_pt A) continuous_const
      have hsub : X '' Set.Ici t₁ ⊆ {y : M | Metric.infDist y A ≤ ε} := by
        rintro _ ⟨u, hu, rfl⟩
        exact ((ht₁ u hu).trans_le (min_le_left _ _)).le
      have := closure_minimal hsub hcl hx1
      simpa using this
