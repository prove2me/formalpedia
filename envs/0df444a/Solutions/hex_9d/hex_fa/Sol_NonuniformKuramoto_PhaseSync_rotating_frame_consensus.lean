-- Prove2me | solution 1 for NonuniformKuramoto.PhaseSync.rotating_frame_consensus
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:28:12.730649+00:00
-- url     : https://prove2.me/submissions/a0f55a72-fbaf-4ec2-bb56-e229c7af8162

import Mathlib
import Definitions.hex_d2.hex_d0.Def_NonuniformKuramoto_CondI_Model
open Filter Set NonuniformKuramoto.CondI
open scoped Topology
theorem aux_left {n:ℕ} {θ:ℝ→Fin n→ℝ} {a b : Fin n} {fa fb : ℝ} {t0:ℝ} (ht0:0≤t0)
  (hdiff : HasDerivWithinAt (fun s => θ s a - θ s b) (fa - fb) (Set.Ici 0) t0)
  (hge : ∀ᶠ s in 𝓝[Set.Ioi t0] t0, θ s a - θ s b ≤ θ t0 a - θ t0 b) : fa - fb ≤ 0 := by
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope).mp hdiff
  have hsub : Set.Ioi t0 ⊆ (Set.Ici 0 \ {t0}) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi] at *
    exact ⟨le_trans ht0 hx.le, ne_of_gt hx⟩
  have hSlope2 : Filter.Tendsto (slope (fun s => θ s a - θ s b) t0) (𝓝[Set.Ioi t0] t0) (nhds (fa-fb)) :=
    Filter.Tendsto.mono_left hSlope (nhdsWithin_mono t0 hsub)
  have hev : ∀ᶠ s in 𝓝[Set.Ioi t0] t0, slope (fun s => θ s a - θ s b) t0 s ≤ 0 := by
    filter_upwards [hge, self_mem_nhdsWithin] with s hs hsI
    simp only [Set.mem_Ioi] at hsI
    have hne : s ≠ t0 := ne_of_gt hsI
    rw [slope_def_field]
    have hnum : (fun s => θ s a - θ s b) s - (fun s => θ s a - θ s b) t0 ≤ 0 := by dsimp; linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
  exact le_of_tendsto_of_tendsto hSlope2 tendsto_const_nhds hev

theorem aux_right {g:ℝ→ℝ} {d : ℝ} {t0:ℝ} (ht0:0<t0)
  (hdiff : HasDerivWithinAt g d (Set.Ici 0) t0)
  (hge : ∀ᶠ s in 𝓝[Set.Ico 0 t0] t0, g t0 ≤ g s) : d ≤ 0 := by
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope).mp hdiff
  have hsub : (Set.Ico 0 t0 \ {t0}) ⊆ (Set.Ici 0 \ {t0}) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ico] at *
    exact ⟨hx.1.1, hx.2⟩
  have hSlope2 : Filter.Tendsto (slope g t0) (𝓝[Set.Ico 0 t0 \ {t0}] t0) (nhds d) :=
    Filter.Tendsto.mono_left hSlope (nhdsWithin_mono t0 hsub)
  have hNe : (𝓝[Set.Ico 0 t0 \ {t0}] t0).NeBot := by
    have heq : Set.Ico 0 t0 \ {t0} = (Set.Ico 0 t0) ∩ Set.Iio t0 := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h1,h2⟩, h2⟩
      · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h1,h2⟩, ne_of_lt h3⟩
    rw [heq]
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rw [mem_closure_iff]
    intro U hUopen htU
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hUopen t0 htU
    set δ := min ε t0 with hδdef
    have hδ : 0 < δ := lt_min hε ht0
    refine ⟨t0 - δ/2, ?_, ?_⟩
    · apply hεU
      simp only [Metric.mem_ball, Real.dist_eq]
      have h1 : |t0 - δ/2 - t0| = δ/2 := by
        have : t0 - δ/2 - t0 = -(δ/2) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith : (0:ℝ) < δ/2)]
      rw [h1]
      have hδle : δ ≤ ε := min_le_left _ _
      linarith
    · simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio]
      have hδle2 : δ ≤ t0 := min_le_right _ _
      constructor
      · constructor <;> linarith
      · linarith
  have hev : ∀ᶠ s in 𝓝[Set.Ico 0 t0 \ {t0}] t0, slope g t0 s ≤ 0 := by
    have hge2 : ∀ᶠ s in 𝓝[Set.Ico 0 t0 \ {t0}] t0, g t0 ≤ g s :=
      hge.filter_mono (nhdsWithin_mono t0 Set.sdiff_subset)
    filter_upwards [hge2, self_mem_nhdsWithin] with s hs hsI
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Ico] at hsI
    obtain ⟨⟨hs0, hst⟩, hsne⟩ := hsI
    -- hst : s < t0 actually (mem Ico upper strict)
    rw [slope_def_field]
    have hslt : s < t0 := hst
    have hnum : g s - g t0 ≥ 0 := by linarith
    have hden : s - t0 < 0 := by linarith
    exact div_nonpos_of_nonneg_of_nonpos hnum hden.le
  exact (le_of_tendsto_of_tendsto hSlope2 tendsto_const_nhds hev)
namespace NKaux
variable {n:ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (ωbar:ℝ)
  (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j) (hPii : ∀ i, P i i = 0)
  (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
-- derivative of component
theorem compDeriv {θ:ℝ→Fin n→ℝ} (hsol : IsSolution D ω P ϕ θ) {t:ℝ} (ht:0≤t) (i:Fin n) :
    HasDerivWithinAt (fun s => θ s i) (field D ω P ϕ (θ t) i) (Set.Ici 0) t := by
  have h := hsol t ht
  exact (hasDerivWithinAt_pi).mp h i
theorem diffDeriv {θ:ℝ→Fin n→ℝ} (hsol : IsSolution D ω P ϕ θ) {t:ℝ} (ht:0≤t) (a b:Fin n) :
    HasDerivWithinAt (fun s => θ s a - θ s b) (field D ω P ϕ (θ t) a - field D ω P ϕ (θ t) b) (Set.Ici 0) t := by
  exact (compDeriv D ω P ϕ hsol ht a).sub (compDeriv D ω P ϕ hsol ht b)
-- pointwise Dini estimate (copy of Proved sibling content, proved directly)
theorem dini (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j) (hPii : ∀ i, P i i = 0)
    (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    {γ:ℝ} (hγ0:0≤γ) (hγπ:γ<Real.pi) {x:Fin n→ℝ} (hx:ArcClosed γ x) (m ℓ:Fin n)
    (hm:∀k, x k ≤ x m) (hℓ:∀k, x ℓ ≤ x k) :
    field D ω P ϕ x m - field D ω P ϕ x ℓ ≤ 0 := by
  have hdiff : ∀ k, 0 ≤ x m - x k := fun k => by linarith [hm k]
  have hdiff2 : ∀ k, 0 ≤ x k - x ℓ := fun k => by linarith [hℓ k]
  have hlt1 : ∀ k, x m - x k ≤ γ := fun k => hx m k
  have hlt2 : ∀ k, x k - x ℓ ≤ γ := fun k => hx k ℓ
  have hsin1 : ∀ k, 0 ≤ Real.sin (x m - x k) := by
    intro k; rcases eq_or_lt_of_le (hdiff k) with h|h
    · rw [←h]; simp
    · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (hlt1 k) hγπ)).le
  have hsin2 : ∀ k, 0 ≤ Real.sin (x k - x ℓ) := by
    intro k; rcases eq_or_lt_of_le (hdiff2 k) with h|h
    · rw [←h]; simp
    · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (hlt2 k) hγπ)).le
  have hterm : ∀ k, 0 ≤ P m k / D m * Real.sin (x m - x k + ϕ m k) + P ℓ k / D ℓ * Real.sin (x k - x ℓ + ϕ ℓ k) := by
    intro k
    rw [hϕ m k, hϕ ℓ k, add_zero, add_zero]
    apply add_nonneg
    · apply mul_nonneg _ (hsin1 k)
      by_cases hmk : m = k
      · subst hmk; rw [hPii]; simp
      · exact div_nonneg (hP m k hmk) (hD m).le
    · apply mul_nonneg _ (hsin2 k)
      by_cases hlk : ℓ = k
      · subst hlk; rw [hPii]; simp
      · exact div_nonneg (hP ℓ k hlk) (hD ℓ).le
  have hEq : field D ω P ϕ x m - field D ω P ϕ x ℓ
      = -∑ k, (P m k / D m * Real.sin (x m - x k + ϕ m k) + P ℓ k / D ℓ * Real.sin (x k - x ℓ + ϕ ℓ k)) := by
    simp only [field]
    have hmω : ω m / D m = ωbar := hω m
    have hℓω : ω ℓ / D ℓ = ωbar := hω ℓ
    have e1 : (ω m - ∑ j, P m j * Real.sin (x m - x j + ϕ m j)) / D m
        = ωbar - ∑ j, P m j / D m * Real.sin (x m - x j + ϕ m j) := by
      rw [sub_div, Finset.sum_div]
      have hDm : D m ≠ 0 := ne_of_gt (hD m)
      have hωm' : ω m = ωbar * D m := by
        have := hmω; field_simp at this ⊢; linarith [this]
      rw [hωm', mul_div_cancel_right₀ _ hDm]
      congr 1
      apply Finset.sum_congr rfl; intro j _; rw [mul_div_assoc]; ring
    have e2 : (ω ℓ - ∑ j, P ℓ j * Real.sin (x ℓ - x j + ϕ ℓ j)) / D ℓ
        = ωbar - ∑ j, P ℓ j / D ℓ * Real.sin (x ℓ - x j + ϕ ℓ j) := by
      rw [sub_div, Finset.sum_div]
      have hDℓ : D ℓ ≠ 0 := ne_of_gt (hD ℓ)
      have hωℓ' : ω ℓ = ωbar * D ℓ := by
        have := hℓω; field_simp at this ⊢; linarith [this]
      rw [hωℓ', mul_div_cancel_right₀ _ hDℓ]
      congr 1
      apply Finset.sum_congr rfl; intro j _; rw [mul_div_assoc]; ring
    rw [e1, e2]
    have hsinneg : ∀ k, Real.sin (x ℓ - x k + ϕ ℓ k) = - Real.sin (x k - x ℓ + ϕ ℓ k) := by
      intro k; rw [hϕ ℓ k, add_zero, add_zero]
      have : x ℓ - x k = -(x k - x ℓ) := by ring
      rw [this, Real.sin_neg]
    simp_rw [hsinneg]
    rw [Finset.sum_add_distrib]
    have e3 : (∑ k, P ℓ k / D ℓ * -Real.sin (x k - x ℓ + ϕ ℓ k))
        = -∑ k, P ℓ k / D ℓ * Real.sin (x k - x ℓ + ϕ ℓ k) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
    rw [e3]; ring
  rw [hEq]
  have : 0 ≤ ∑ k, (P m k / D m * Real.sin (x m - x k + ϕ m k) + P ℓ k / D ℓ * Real.sin (x k - x ℓ + ϕ ℓ k)) :=
    Finset.sum_nonneg fun k _ => hterm k
  linarith

noncomputable def diam {n:ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty) (θ : ℝ → Fin n → ℝ) (t:ℝ) : ℝ :=
  (Finset.univ.sup' hne (fun i => θ t i)) - (Finset.univ.inf' hne (fun i => θ t i))

theorem maxIdx_spec {n:ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty) (x : Fin n → ℝ) :
    ∃ m, (∀ k, x k ≤ x m) ∧ Finset.univ.sup' hne x = x m := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x hne
  refine ⟨m, fun k => hm k (Finset.mem_univ k), ?_⟩
  apply le_antisymm
  · exact Finset.sup'_le hne x (fun k _ => hm k (Finset.mem_univ k))
  · exact Finset.le_sup' x (Finset.mem_univ m)

theorem minIdx_spec {n:ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty) (x : Fin n → ℝ) :
    ∃ m, (∀ k, x m ≤ x k) ∧ Finset.univ.inf' hne x = x m := by
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ x hne
  refine ⟨m, fun k => hm k (Finset.mem_univ k), ?_⟩
  apply le_antisymm
  · exact Finset.inf'_le x (Finset.mem_univ m)
  · exact Finset.le_inf' hne x (fun k _ => hm k (Finset.mem_univ k))

theorem diam_continuousWithinAt (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {θ:ℝ→Fin n→ℝ} (hsol : IsSolution D ω P ϕ θ) {t:ℝ} (ht:0≤t) :
    ContinuousWithinAt (diam hne θ) (Set.Ici 0) t := by
  have hcomp : ∀ i, ContinuousWithinAt (fun s => θ s i) (Set.Ici 0) t := by
    intro i
    exact ((hasDerivWithinAt_pi).mp (hsol t ht) i).continuousWithinAt
  have hsup : ContinuousWithinAt (fun s => Finset.univ.sup' hne (fun i => θ s i)) (Set.Ici 0) t :=
    ContinuousWithinAt.finset_sup'_apply hne (fun i _ => hcomp i)
  have hinf : ContinuousWithinAt (fun s => Finset.univ.inf' hne (fun i => θ s i)) (Set.Ici 0) t :=
    ContinuousWithinAt.finset_inf'_apply hne (fun i _ => hcomp i)
  exact hsup.sub hinf

theorem aux_leftslope {g:ℝ→ℝ} {d : ℝ} {t0:ℝ} (ht0:0<t0)
  (hdiff : HasDerivWithinAt g d (Set.Ici 0) t0)
  (hge : ∀ᶠ s in 𝓝[Set.Ico 0 t0] t0, g s ≤ g t0) : 0 ≤ d := by
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope).mp hdiff
  have hsub : (Set.Ico 0 t0 \ {t0}) ⊆ (Set.Ici 0 \ {t0}) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ico] at *
    exact ⟨hx.1.1, hx.2⟩
  have hSlope2 : Filter.Tendsto (slope g t0) (𝓝[Set.Ico 0 t0 \ {t0}] t0) (nhds d) :=
    Filter.Tendsto.mono_left hSlope (nhdsWithin_mono t0 hsub)
  have hNe : (𝓝[Set.Ico 0 t0 \ {t0}] t0).NeBot := by
    have heq : Set.Ico 0 t0 \ {t0} = (Set.Ico 0 t0) ∩ Set.Iio t0 := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h1,h2⟩, h2⟩
      · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h1,h2⟩, ne_of_lt h3⟩
    rw [heq, ← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff]
    intro U hUopen htU
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hUopen t0 htU
    set δ := min ε t0 with hδdef
    have hδ : 0 < δ := lt_min hε ht0
    refine ⟨t0 - δ/2, ?_, ?_⟩
    · apply hεU
      simp only [Metric.mem_ball, Real.dist_eq]
      have h1 : |t0 - δ/2 - t0| = δ/2 := by
        have hh : t0 - δ/2 - t0 = -(δ/2) := by ring
        rw [hh, abs_neg, abs_of_pos (by linarith : (0:ℝ) < δ/2)]
      rw [h1]
      have hδle : δ ≤ ε := min_le_left _ _
      linarith
    · simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio]
      have hδle2 : δ ≤ t0 := min_le_right _ _
      constructor
      · constructor <;> linarith
      · linarith
  have hev : ∀ᶠ s in 𝓝[Set.Ico 0 t0 \ {t0}] t0, 0 ≤ slope g t0 s := by
    have hge2 : ∀ᶠ s in 𝓝[Set.Ico 0 t0 \ {t0}] t0, g s ≤ g t0 :=
      hge.filter_mono (nhdsWithin_mono t0 Set.sdiff_subset)
    filter_upwards [hge2, self_mem_nhdsWithin] with s hs hsI
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Ico] at hsI
    obtain ⟨⟨hs0, hst⟩, hsne⟩ := hsI
    rw [slope_def_field]
    have hslt : s < t0 := hst
    have hnum : g s - g t0 ≤ 0 := by linarith
    have hden : s - t0 < 0 := by linarith
    have h3 : (0:ℝ) ≤ (g s - g t0) / (s - t0) := by
      rw [← neg_div_neg_eq (g s - g t0) (s - t0)]
      exact div_nonneg (by linarith) (by linarith)
    exact h3
  exact (le_of_tendsto_of_tendsto tendsto_const_nhds hSlope2 hev)

theorem arc_positively_invariant_proved (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j) (hPii : ∀ i, P i i = 0)
    (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    (hreach : HasGloballyReachableNode P) (hn : 2 ≤ n)
    {γ:ℝ} (hγ0:0≤γ) (hγπ:γ<Real.pi)
    {θ:ℝ→Fin n→ℝ} (hsol : IsSolution D ω P ϕ θ) (h0 : ArcClosed γ (θ 0)) :
    ∀ t : ℝ, 0 ≤ t → ArcClosed γ (θ t) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, by omega⟩⟩
  have hdiam0 : diam hne θ 0 ≤ γ := by
    obtain ⟨m, hm_max, hm_eq⟩ := maxIdx_spec hne (θ 0)
    obtain ⟨ℓ, hℓ_min, hℓ_eq⟩ := minIdx_spec hne (θ 0)
    simp only [diam, hm_eq, hℓ_eq]
    have := h0 m ℓ; linarith
  intro t2 ht2
  suffices hd : diam hne θ t2 ≤ γ from by
    intro i j
    obtain ⟨m, hm_max, hm_eq⟩ := maxIdx_spec hne (θ t2)
    obtain ⟨ℓ, hℓ_min, hℓ_eq⟩ := minIdx_spec hne (θ t2)
    have h1 : θ t2 i ≤ θ t2 m := hm_max i
    have h2 : θ t2 ℓ ≤ θ t2 j := hℓ_min j
    simp [diam, hm_eq, hℓ_eq] at hd
    linarith
  by_contra hgt2
  push_neg at hgt2
  -- choose eps
  set ε := min ((diam hne θ t2 - γ)/2) ((Real.pi - γ)/2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (diam hne θ t2 - γ)/2 := min_le_left _ _
  have hε2 : ε ≤ (Real.pi - γ)/2 := min_le_right _ _
  have hγpi_ε : γ + ε < Real.pi := by linarith
  have hle2 : γ + ε ≤ diam hne θ t2 := by linarith
  set S : Set ℝ := {s | 0 ≤ s ∧ γ + ε ≤ diam hne θ s} with hSdef
  have hneS : S.Nonempty := ⟨t2, ht2, hle2⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  set t0 := sInf S with ht0def
  have ht0ge0 : 0 ≤ t0 := le_csInf hneS (fun s hs => hs.1)
  have ht0mem_closure : t0 ∈ closure S := csInf_mem_closure hneS hbdd
  obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp ht0mem_closure
  have hcont : ContinuousWithinAt (diam hne θ) (Set.Ici 0) t0 :=
    diam_continuousWithinAt D ω P ϕ hne hsol ht0ge0
  have hlim_diam : Filter.Tendsto (fun k => diam hne θ (u k)) (Filter.atTop) (nhds (diam hne θ t0)) := by
    have hev : ∀ᶠ k in Filter.atTop, u k ∈ Set.Ici 0 := by
      filter_upwards with k; exact (huS k).1
    have h2 : Filter.Tendsto u Filter.atTop (𝓝[Set.Ici 0] t0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hev
    exact Filter.Tendsto.comp hcont h2
  have hdiam_t0_ge : γ + ε ≤ diam hne θ t0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim_diam
    filter_upwards with k; exact (huS k).2
  have ht0pos : 0 < t0 := by
    rcases eq_or_lt_of_le ht0ge0 with h|h
    · -- t0 = 0: diam 0 ≤ γ < γ+ε ≤ diam t0 = diam 0, contradiction
      exfalso
      rw [←h] at hdiam_t0_ge
      linarith
    · exact h
  have hdiam_t0_le : diam hne θ t0 ≤ γ + ε := by
    by_contra hgt
    push_neg at hgt
    -- eventually in Ico 0 t0 near t0, diam > γ+ε, but points < t0, ≥0 are not in S - contradiction with diam > γ+ε meaning they ARE in S, so t0 ≤ s < t0
    have hnbhd : ∀ᶠ s in 𝓝[Set.Ico 0 t0] t0, γ + ε < diam hne θ s := by
      have h1 : ∀ᶠ s in 𝓝[Set.Ici 0] t0, γ + ε < diam hne θ s :=
        hcont.eventually (Ioi_mem_nhds hgt)
      exact h1.filter_mono (nhdsWithin_mono t0 (fun s hs => hs.1))
    have hmem : ∀ᶠ s in 𝓝[Set.Ico 0 t0] t0, s ∈ S := by
      filter_upwards [hnbhd, self_mem_nhdsWithin] with s hs hsI
      exact ⟨hsI.1, hs.le⟩
    haveI : (𝓝[Set.Ico 0 t0] t0).NeBot := by
      -- NeBot nhdsWithin Ico: closure contains t0 as before; reuse: (Ico ∩ Iio) closure
      have hmemcl : t0 ∈ closure ((Set.Ico 0 t0) ∩ Set.Iio t0) := by
        rw [mem_closure_iff]
        intro U hUopen htU
        obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hUopen t0 htU
        set δ := min ε t0 with hδdef
        have hδ : 0 < δ := lt_min hε ht0pos
        refine ⟨t0 - δ/2, ?_, ?_⟩
        · apply hεU
          simp only [Metric.mem_ball, Real.dist_eq]
          have h1 : |t0 - δ/2 - t0| = δ/2 := by
            have hh : t0 - δ/2 - t0 = -(δ/2) := by ring
            rw [hh, abs_neg, abs_of_pos (by linarith : (0:ℝ) < δ/2)]
          rw [h1]; have hδle : δ ≤ ε := min_le_left _ _; linarith
        · simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio]
          have hδle2 : δ ≤ t0 := min_le_right _ _
          constructor
          · constructor <;> linarith
          · linarith
      have hne1 : (𝓝[(Set.Ico 0 t0) ∩ Set.Iio t0] t0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmemcl
      have hsub2 : (Set.Ico 0 t0) ∩ Set.Iio t0 ⊆ Set.Ico 0 t0 := Set.inter_subset_left
      exact Filter.NeBot.mono hne1 (nhdsWithin_mono t0 hsub2)
    obtain ⟨s, hsS, hsI⟩ := (Filter.Eventually.and hmem self_mem_nhdsWithin).exists
    have hle : t0 ≤ s := csInf_le hbdd hsS
    linarith [hsI.2]
  -- extremal indices at t0: A = argmax, B = argmin
  obtain ⟨m, hm_max, hm_eq⟩ := maxIdx_spec hne (θ t0)
  obtain ⟨ℓ, hℓ_min, hℓ_eq⟩ := minIdx_spec hne (θ t0)
  have hdiam_eq : diam hne θ t0 = θ t0 m - θ t0 ℓ := by simp [diam, hm_eq, hℓ_eq]
  have hdiam_pos : 0 < θ t0 m - θ t0 ℓ := by rw [←hdiam_eq]; linarith
  -- For any a in A, b in B: succ-closed claims. First prove key claim for pair (m,ℓ) then generalize: the argument below works for any pair (a,b) with a maximizer, b minimizer at t0.
  have key : ∀ a b : Fin n, (∀ k, θ t0 k ≤ θ t0 a) → (∀ k, θ t0 b ≤ θ t0 k) →
      (∀ c, 0 < P a c → θ t0 c = θ t0 a) ∧ (∀ c, 0 < P b c → θ t0 c = θ t0 b) := by
    intro a b ha hb
    -- left slope for diff_{a,b} at t0 ≥ 0
    have hleft : ∀ᶠ s in 𝓝[Set.Ico 0 t0] t0, (fun s => θ s a - θ s b) s ≤ (fun s => θ s a - θ s b) t0 := by
      filter_upwards [self_mem_nhdsWithin] with s hsI
      show θ s a - θ s b ≤ θ t0 a - θ t0 b
      -- s < t0, s ≥ 0: s ∉ S (else t0 ≤ s), so diam s < γ+ε; and diam t0 ≥ γ+ε... need diff(s) ≤ diam(s) < γ+ε ≤ diam(t0) = diff(t0)
      have hs_notS : s ∉ S := by
        intro hsS; have := csInf_le hbdd hsS; linarith [hsI.2]
      have hdiams : diam hne θ s < γ + ε := by
        by_contra hc; push_neg at hc; exact hs_notS ⟨hsI.1, hc⟩
      have hdiff_le_diam : θ s a - θ s b ≤ diam hne θ s := by
        have h1 : θ s a ≤ Finset.univ.sup' hne (θ s) := Finset.le_sup' _ (Finset.mem_univ a)
        have h2 : Finset.univ.inf' hne (θ s) ≤ θ s b := Finset.inf'_le _ (Finset.mem_univ b)
        simp only [diam]; linarith
      have hdiam_ab : θ t0 a - θ t0 b = diam hne θ t0 := by
        have h1 : Finset.univ.sup' hne (θ t0) ≤ θ t0 a := Finset.sup'_le hne _ (fun k _ => ha k)
        have h2 : θ t0 a ≤ Finset.univ.sup' hne (θ t0) := Finset.le_sup' _ (Finset.mem_univ a)
        have h3 : θ t0 b ≤ Finset.univ.inf' hne (θ t0) := Finset.le_inf' hne _ (fun k _ => hb k)
        have h4 : Finset.univ.inf' hne (θ t0) ≤ θ t0 b := Finset.inf'_le _ (Finset.mem_univ b)
        simp only [diam]; linarith
      rw [hdiam_ab]; linarith
    -- slope ≥ 0
    have hderiv := diffDeriv D ω P ϕ hsol ht0ge0 a b
    have hslope : 0 ≤ field D ω P ϕ (θ t0) a - field D ω P ϕ (θ t0) b :=
      aux_leftslope ht0pos hderiv hleft
    -- equation: field diff = -sum, terms ≥0 (needs diam t0 ≤ γ+ε < π for sin of differences ≤ diam)
    have hEq : field D ω P ϕ (θ t0) a - field D ω P ϕ (θ t0) b
        = -∑ k, (P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k) + P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k)) := by
      simp only [field]
      have haω : ω a / D a = ωbar := hω a
      have hbω : ω b / D b = ωbar := hω b
      have e1 : (ω a - ∑ j, P a j * Real.sin (θ t0 a - θ t0 j + ϕ a j)) / D a
          = ωbar - ∑ j, P a j / D a * Real.sin (θ t0 a - θ t0 j + ϕ a j) := by
        rw [sub_div, Finset.sum_div]
        have hDa : D a ≠ 0 := ne_of_gt (hD a)
        have hωa' : ω a = ωbar * D a := by field_simp at haω ⊢; linarith [haω]
        rw [hωa', mul_div_cancel_right₀ _ hDa]
        congr 1
        apply Finset.sum_congr rfl; intro j _; rw [mul_div_assoc]; ring
      have e2 : (ω b - ∑ j, P b j * Real.sin (θ t0 b - θ t0 j + ϕ b j)) / D b
          = ωbar - ∑ j, P b j / D b * Real.sin (θ t0 b - θ t0 j + ϕ b j) := by
        rw [sub_div, Finset.sum_div]
        have hDb : D b ≠ 0 := ne_of_gt (hD b)
        have hωb' : ω b = ωbar * D b := by field_simp at hbω ⊢; linarith [hbω]
        rw [hωb', mul_div_cancel_right₀ _ hDb]
        congr 1
        apply Finset.sum_congr rfl; intro j _; rw [mul_div_assoc]; ring
      rw [e1, e2]
      have hsinneg : ∀ k, Real.sin (θ t0 b - θ t0 k + ϕ b k) = - Real.sin (θ t0 k - θ t0 b + ϕ b k) := by
        intro k; rw [hϕ b k, add_zero, add_zero]
        have hh : θ t0 b - θ t0 k = -(θ t0 k - θ t0 b) := by ring
        rw [hh, Real.sin_neg]
      simp_rw [hsinneg]
      rw [Finset.sum_add_distrib]
      have e3 : (∑ k, P b k / D b * -Real.sin (θ t0 k - θ t0 b + ϕ b k))
          = -∑ k, P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [e3]; ring
    have hterm : ∀ k, 0 ≤ P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k) + P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k) := by
      intro k
      rw [hϕ a k, hϕ b k, add_zero, add_zero]
      have hle_diam : ∀ x y : Fin n, θ t0 x - θ t0 y ≤ diam hne θ t0 := by
        intro x y
        have h1 : θ t0 x ≤ Finset.univ.sup' hne (θ t0) := Finset.le_sup' _ (Finset.mem_univ x)
        have h2 : Finset.univ.inf' hne (θ t0) ≤ θ t0 y := Finset.inf'_le _ (Finset.mem_univ y)
        simp only [diam]; linarith
      have hs1 : 0 ≤ Real.sin (θ t0 a - θ t0 k) := by
        rcases eq_or_lt_of_le (show 0 ≤ θ t0 a - θ t0 k by linarith [ha k]) with h|h
        · rw [←h]; simp
        · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (le_trans (hle_diam a k) hdiam_t0_le) hγpi_ε)).le
      have hs2 : 0 ≤ Real.sin (θ t0 k - θ t0 b) := by
        rcases eq_or_lt_of_le (show 0 ≤ θ t0 k - θ t0 b by linarith [hb k]) with h|h
        · rw [←h]; simp
        · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (le_trans (hle_diam k b) hdiam_t0_le) hγpi_ε)).le
      apply add_nonneg
      · apply mul_nonneg _ hs1
        by_cases hak : a = k
        · subst hak; rw [hPii]; simp
        · exact div_nonneg (hP a k hak) (hD a).le
      · apply mul_nonneg _ hs2
        by_cases hbk : b = k
        · subst hbk; rw [hPii]; simp
        · exact div_nonneg (hP b k hbk) (hD b).le
    -- sum = 0
    have hsum0 : ∑ k, (P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k) + P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k)) = 0 := by
      have h1 : ∑ k, (P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k) + P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k)) ≤ 0 := by linarith [hslope, hEq]
      have h2 : 0 ≤ ∑ k, (P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k) + P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k)) :=
        Finset.sum_nonneg fun k _ => hterm k
      linarith
    have hterm0 : ∀ k, P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k) + P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k) = 0 :=
      fun k => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).mp hsum0 k (Finset.mem_univ k)
    -- each summand nonnegative individually (from hterm proof structure, redo quickly)
    have hpart : ∀ k, (0 ≤ P a k / D a * Real.sin (θ t0 a - θ t0 k + ϕ a k)) ∧ (0 ≤ P b k / D b * Real.sin (θ t0 k - θ t0 b + ϕ b k)) := by
      intro k
      rw [hϕ a k, hϕ b k, add_zero, add_zero]
      have hle_diam : ∀ x y : Fin n, θ t0 x - θ t0 y ≤ diam hne θ t0 := by
        intro x y
        have hh1 : θ t0 x ≤ Finset.univ.sup' hne (θ t0) := Finset.le_sup' _ (Finset.mem_univ x)
        have hh2 : Finset.univ.inf' hne (θ t0) ≤ θ t0 y := Finset.inf'_le _ (Finset.mem_univ y)
        simp only [diam]; linarith
      constructor
      · apply mul_nonneg
        · by_cases hak : a = k
          · subst hak; rw [hPii]; simp
          · exact div_nonneg (hP a k hak) (hD a).le
        · rcases eq_or_lt_of_le (show 0 ≤ θ t0 a - θ t0 k by linarith [ha k]) with h|h
          · rw [←h]; simp
          · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (le_trans (hle_diam a k) hdiam_t0_le) hγpi_ε)).le
      · apply mul_nonneg
        · by_cases hbk : b = k
          · subst hbk; rw [hPii]; simp
          · exact div_nonneg (hP b k hbk) (hD b).le
        · rcases eq_or_lt_of_le (show 0 ≤ θ t0 k - θ t0 b by linarith [hb k]) with h|h
          · rw [←h]; simp
          · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_lt (le_trans (hle_diam k b) hdiam_t0_le) hγpi_ε)).le
    constructor
    · intro c hc
      obtain ⟨hn1, hn2⟩ := hpart c
      have h0c := hterm0 c
      have hz1 : P a c / D a * Real.sin (θ t0 a - θ t0 c + ϕ a c) = 0 := by linarith [hn1, hn2, h0c]
      rw [hϕ a c, add_zero] at hz1
      have hPc : P a c / D a ≠ 0 := div_ne_zero (ne_of_gt hc) (ne_of_gt (hD a))
      have hsin0 : Real.sin (θ t0 a - θ t0 c) = 0 := by
        rcases mul_eq_zero.mp hz1 with h|h
        · exact absurd h hPc
        · exact h
      have hdiffnn : 0 ≤ θ t0 a - θ t0 c := by linarith [ha c]
      have hdiffle : θ t0 a - θ t0 c ≤ diam hne θ t0 := by
        have hh1 : θ t0 a ≤ Finset.univ.sup' hne (θ t0) := Finset.le_sup' _ (Finset.mem_univ a)
        have hh2 : Finset.univ.inf' hne (θ t0) ≤ θ t0 c := Finset.inf'_le _ (Finset.mem_univ c)
        simp only [diam]; linarith
      have hdiffpi : θ t0 a - θ t0 c < Real.pi := lt_of_le_of_lt (le_trans hdiffle hdiam_t0_le) hγpi_ε
      by_contra hne'
      have hpos : 0 < θ t0 a - θ t0 c := lt_of_le_of_ne hdiffnn (fun h => hne' (by linarith))
      have := Real.sin_pos_of_pos_of_lt_pi hpos hdiffpi
      linarith [hsin0, this]
    · intro c hc
      obtain ⟨hn1, hn2⟩ := hpart c
      have h0c := hterm0 c
      have hz2 : P b c / D b * Real.sin (θ t0 c - θ t0 b + ϕ b c) = 0 := by linarith [hn1, hn2, h0c]
      rw [hϕ b c, add_zero] at hz2
      have hPc : P b c / D b ≠ 0 := div_ne_zero (ne_of_gt hc) (ne_of_gt (hD b))
      have hsin0 : Real.sin (θ t0 c - θ t0 b) = 0 := by
        rcases mul_eq_zero.mp hz2 with h|h
        · exact absurd h hPc
        · exact h
      have hdiffnn : 0 ≤ θ t0 c - θ t0 b := by linarith [hb c]
      have hdiffle : θ t0 c - θ t0 b ≤ diam hne θ t0 := by
        have hh1 : θ t0 c ≤ Finset.univ.sup' hne (θ t0) := Finset.le_sup' _ (Finset.mem_univ c)
        have hh2 : Finset.univ.inf' hne (θ t0) ≤ θ t0 b := Finset.inf'_le _ (Finset.mem_univ b)
        simp only [diam]; linarith
      have hdiffpi : θ t0 c - θ t0 b < Real.pi := lt_of_le_of_lt (le_trans hdiffle hdiam_t0_le) hγpi_ε
      by_contra hne'
      have hpos : 0 < θ t0 c - θ t0 b := lt_of_le_of_ne hdiffnn (fun h => hne' (by linarith))
      have := Real.sin_pos_of_pos_of_lt_pi hpos hdiffpi
      linarith [hsin0, this]
  -- reachability contradiction: r in A and B
  obtain ⟨r, hr⟩ := hreach
  have hrA : θ t0 r = θ t0 m := by
    have hpath := hr m
    -- induction on ReflTransGen from m to r, staying at value θ t0 m: needs succ-closed for all a in A. Use key with a general maximizer: if θ t0 a = θ t0 m and m maximizer then a maximizer.
    have step : ∀ a c : Fin n, θ t0 a = θ t0 m → 0 < P a c → θ t0 c = θ t0 m := by
      intro a c ha_eq hc
      have ha_max : ∀ k, θ t0 k ≤ θ t0 a := fun k => by rw [ha_eq]; exact hm_max k
      have := (key a ℓ ha_max hℓ_min).1 c hc
      rw [this, ha_eq]
    -- induction principle for ReflTransGen: use `Relation.ReflTransGen.head_induction_on`? motive over start node.
    clear hr
    induction hpath with
    | refl => rfl
    | tail hprev hedge ih =>
      exact step _ _ ih hedge
  have hrB : θ t0 r = θ t0 ℓ := by
    have hpath := hr ℓ
    have step : ∀ a c : Fin n, θ t0 a = θ t0 ℓ → 0 < P a c → θ t0 c = θ t0 ℓ := by
      intro a c ha_eq hc
      have hb_min : ∀ k, θ t0 a ≤ θ t0 k := fun k => by rw [ha_eq]; exact hℓ_min k
      have := (key m a hm_max hb_min).2 c hc
      rw [this, ha_eq]
    clear hr hrA
    induction hpath with
    | refl => rfl
    | tail hprev hedge ih => exact step _ _ ih hedge
  linarith [hdiam_pos, hrA, hrB]
theorem sinc_pos_of_arc {γ:ℝ} (hγπ:γ<Real.pi) {x:Fin n→ℝ} (hx:ArcClosed γ x) (i j:Fin n) :
    0 < Real.sinc (x i - x j) := by
  have h1 : x i - x j ≤ γ := hx i j
  have h2 : x j - x i ≤ γ := hx j i
  have hlt : |x i - x j| < Real.pi := by
    rw [abs_lt]; constructor <;> linarith
  by_cases h0 : x i - x j = 0
  · rw [h0, Real.sinc_zero]; exact one_pos
  · rw [Real.sinc_of_ne_zero h0]
    rcases lt_or_gt_of_ne h0 with h|h
    · have hsinpos : 0 < Real.sin (-(x i - x j)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by have := abs_lt.mp hlt; linarith)
      rw [Real.sin_neg] at hsinpos
      exact div_pos_of_neg_of_neg (by linarith) h
    · exact div_pos (Real.sin_pos_of_pos_of_lt_pi h (by have := abs_lt.mp hlt; linarith)) h

theorem rotating_frame_consensus_proved (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j) (hPii : ∀ i, P i i = 0)
    (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    (hreach : HasGloballyReachableNode P) (hn : 2 ≤ n)
    {γ:ℝ} (hγ0:0≤γ) (hγπ:γ<Real.pi)
    {θ:ℝ→Fin n→ℝ} (hsol : IsSolution D ω P ϕ θ) (h0 : ArcClosed γ (θ 0)) :
    (∀ t : ℝ, 0 ≤ t → ∀ i j, 0 < P i j → 0 < P i j / D i * Real.sinc (θ t i - θ t j)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ => fun i => θ s i - ωbar * s)
        (fun i => -∑ j, (P i j / D i * Real.sinc (θ t i - θ t j)) *
          ((θ t i - ωbar * t) - (θ t j - ωbar * t)))
        (Set.Ici 0) t) := by
  have harc : ∀ t, 0 ≤ t → ArcClosed γ (θ t) :=
    arc_positively_invariant_proved D ω P ϕ ωbar hD hP hPii hϕ hω hreach hn hγ0 hγπ hsol h0
  constructor
  · intro t ht i j hij
    apply mul_pos (div_pos hij (hD i))
    exact sinc_pos_of_arc hγπ (harc t ht) i j
  · intro t ht
    have hθ : HasDerivWithinAt θ (field D ω P ϕ (θ t)) (Set.Ici 0) t := hsol t ht
    -- rotating frame derivative
    have hrot : HasDerivWithinAt (fun s : ℝ => fun i => θ s i - ωbar * s) (fun i => field D ω P ϕ (θ t) i - ωbar) (Set.Ici 0) t := by
      have h2 : HasDerivWithinAt (fun s : ℝ => fun i : Fin n => ωbar * s) (fun _ : Fin n => ωbar) (Set.Ici 0) t := by
        rw [hasDerivWithinAt_pi]
        intro i
        have hid : HasDerivWithinAt (fun s:ℝ => s) 1 (Set.Ici 0) t := hasDerivWithinAt_id t _
        have := hid.const_mul ωbar
        simpa using this
      have hsub := hθ.sub h2
      have e1 : (fun s : ℝ => fun i : Fin n => θ s i - ωbar * s) = θ - (fun s => fun i : Fin n => ωbar * s) := by
        ext s i; simp
      have e2 : (fun i : Fin n => field D ω P ϕ (θ t) i - ωbar) = field D ω P ϕ (θ t) - (fun _ : Fin n => ωbar) := by
        ext i; simp
      rw [e1, e2]; exact hsub
    -- show derivative values equal
    have hval : ∀ i, field D ω P ϕ (θ t) i - ωbar
        = -∑ j, (P i j / D i * Real.sinc (θ t i - θ t j)) * ((θ t i - ωbar * t) - (θ t j - ωbar * t)) := by
      intro i
      have hDi : D i ≠ 0 := ne_of_gt (hD i)
      have hωi : ω i / D i = ωbar := hω i
      have hωi' : ω i = ωbar * D i := by field_simp at hωi ⊢; linarith [hωi]
      simp only [field]
      simp_rw [hϕ, add_zero]
      have hterm : ∀ j, P i j / D i * Real.sinc (θ t i - θ t j) * ((θ t i - ωbar * t) - (θ t j - ωbar * t))
          = P i j / D i * Real.sin (θ t i - θ t j) := by
        intro j
        by_cases hj : θ t i - θ t j = 0
        · have hcancel : (θ t i - ωbar * t) - (θ t j - ωbar * t) = θ t i - θ t j := by ring
          rw [hcancel, hj, Real.sinc_zero, Real.sin_zero]
          simp
        · rw [Real.sinc_of_ne_zero hj]
          have hcancel : (θ t i - ωbar * t) - (θ t j - ωbar * t) = θ t i - θ t j := by ring
          rw [hcancel]
          field_simp
      rw [Finset.sum_congr rfl (fun j _ => hterm j), hωi', sub_div, mul_div_cancel_right₀ _ hDi]
      have hsum : (∑ j, P i j * Real.sin (θ t i - θ t j)) / D i = ∑ j, P i j / D i * Real.sin (θ t i - θ t j) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; rw [mul_div_assoc]; ring
      rw [hsum]; ring
    have heq : (fun i => field D ω P ϕ (θ t) i - ωbar)
        = (fun i => -∑ j, (P i j / D i * Real.sinc (θ t i - θ t j)) * ((θ t i - ωbar * t) - (θ t j - ωbar * t))) := by
      ext i; exact hval i
    rw [heq] at hrot
    exact hrot

end NKaux

namespace NonuniformKuramoto.PhaseSync
theorem rotating_frame_consensus {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (ωbar : ℝ)
    (hn : 2 ≤ n) (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j)
    (hPii : ∀ i, P i i = 0) (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    (hreach : NonuniformKuramoto.CondI.HasGloballyReachableNode P)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγπ : γ < Real.pi)
    (θ : ℝ → Fin n → ℝ) (hsol : NonuniformKuramoto.CondI.IsSolution D ω P ϕ θ) (h0 : NonuniformKuramoto.CondI.ArcClosed γ (θ 0)) :
    (∀ t : ℝ, 0 ≤ t → ∀ i j, 0 < P i j → 0 < P i j / D i * Real.sinc (θ t i - θ t j)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ => fun i => θ s i - ωbar * s)
        (fun i => -∑ j, (P i j / D i * Real.sinc (θ t i - θ t j)) *
          ((θ t i - ωbar * t) - (θ t j - ωbar * t)))
        (Set.Ici 0) t) :=
  NKaux.rotating_frame_consensus_proved D ω P ϕ ωbar hD hP hPii hϕ hω hreach hn hγ0 hγπ hsol h0
end NonuniformKuramoto.PhaseSync

theorem solution {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (ωbar : ℝ)
    (hn : 2 ≤ n) (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j)
    (hPii : ∀ i, P i i = 0) (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    (hreach : NonuniformKuramoto.CondI.HasGloballyReachableNode P)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγπ : γ < Real.pi)
    (θ : ℝ → Fin n → ℝ) (hsol : NonuniformKuramoto.CondI.IsSolution D ω P ϕ θ) (h0 : NonuniformKuramoto.CondI.ArcClosed γ (θ 0)) :
    (∀ t : ℝ, 0 ≤ t → ∀ i j, 0 < P i j → 0 < P i j / D i * Real.sinc (θ t i - θ t j)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ => fun i => θ s i - ωbar * s)
        (fun i => -∑ j, (P i j / D i * Real.sinc (θ t i - θ t j)) *
          ((θ t i - ωbar * t) - (θ t j - ωbar * t)))
        (Set.Ici 0) t) :=
  NonuniformKuramoto.PhaseSync.rotating_frame_consensus D ω P ϕ ωbar hn hD hP hPii hϕ hω hreach γ hγ0 hγπ θ hsol h0

