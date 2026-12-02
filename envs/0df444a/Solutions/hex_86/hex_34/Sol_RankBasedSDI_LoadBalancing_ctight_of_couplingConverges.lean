-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.ctight_of_couplingConverges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:05:22.471081+00:00
-- url     : https://prove2.me/submissions/212bc576-bf1d-4427-85c0-4893eaf2522e

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_ccct
open RankBasedSDI.LoadBalancing

/-- The countable grid `{t} ∪ (ℚ ∩ [0, t])`. -/
def grid (t : ℝ) : Set ℝ := insert t ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t})

theorem grid_countable (t : ℝ) : (grid t).Countable :=
  (Set.countable_range _ |>.mono (Set.image_subset_range _ _)).insert t

theorem grid_sub {t : ℝ} (ht : 0 ≤ t) : grid t ⊆ Set.Icc 0 t := by
  intro s hs
  rcases hs with rfl | ⟨q, hq, rfl⟩
  · exact ⟨ht, le_rfl⟩
  · exact hq

instance (t : ℝ) : Countable (grid t) := (grid_countable t).to_subtype

/-- Right-continuous paths are approximated from the grid. -/
theorem grid_approx {m : ℕ} (f : ℝ → Fin m → ℝ) {t : ℝ}
    (hf : ∀ i : Fin m, ∀ s : ℝ, 0 ≤ s → ContinuousWithinAt (fun r => f r i) (Set.Ici s) s)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ s' ∈ grid t, |s' - s| ≤ η ∧ ∀ i, |f s' i - f s i| ≤ ε := by
  rcases hs.2.lt_or_eq with hst | hst
  · have hev : ∀ᶠ r in 𝓝[≥] s, ∀ i, |f r i - f s i| < ε := by
      refine Filter.eventually_all.2 fun i => ?_
      have := (hf i s hs.1).tendsto
      have h2 := (this.sub_const (f s i)).abs
      simp only [sub_self, abs_zero] at h2
      exact h2.eventually (gt_mem_nhds hε)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_min hu (lt_add_of_pos_right s hη)) hst)
    refine ⟨q, Set.mem_insert_of_mem _ ⟨q, ⟨hs.1.trans hq1.le, (hq2.trans_le
      (min_le_right _ _)).le⟩, rfl⟩, ?_, fun i => (hsub ⟨hq1.le, ?_⟩ i).le⟩
    · rw [abs_of_pos (by linarith)]
      have := hq2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    · exact hq2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · refine ⟨t, Set.mem_insert _ _, by rw [hst]; simp [hη.le], fun i => ?_⟩
    rw [hst]; simp [hε.le]


/-- Grid sup-norm of a path on `ℝ≥0`. -/
noncomputable def Φ {m : ℕ} (t : ℝ) (G : ℝ≥0 → Fin m → ℝ) : ℝ≥0∞ :=
  ⨆ s : grid t, ENNReal.ofReal (∑ i, |G (s : ℝ).toNNReal i|)

/-- Grid modulus of a path on `ℝ≥0`. -/
noncomputable def Ψ {m : ℕ} (t w : ℝ) (G : ℝ≥0 → Fin m → ℝ) : ℝ≥0∞ :=
  ⨆ p : grid t × grid t, if |(p.1 : ℝ) - p.2| ≤ w then
    ENNReal.ofReal (∑ i, |G (p.1 : ℝ).toNNReal i - G (p.2 : ℝ).toNNReal i|) else 0

/-- Grid sup-distance of two paths on `ℝ≥0`. -/
noncomputable def Δ {m : ℕ} (t : ℝ) (GH : (ℝ≥0 → Fin m → ℝ) × (ℝ≥0 → Fin m → ℝ)) : ℝ≥0∞ :=
  ⨆ s : grid t, ENNReal.ofReal (∑ i, |GH.1 (s : ℝ).toNNReal i - GH.2 (s : ℝ).toNNReal i|)

theorem meas_eval {m : ℕ} (r : ℝ≥0) (i : Fin m) :
    Measurable (fun G : ℝ≥0 → Fin m → ℝ => G r i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply r)

theorem meas_Φ {m : ℕ} (t : ℝ) : Measurable (Φ (m := m) t) := by
  unfold Φ
  refine Measurable.iSup fun s => ENNReal.measurable_ofReal.comp ?_
  exact Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp (meas_eval _ i)

theorem meas_Ψ {m : ℕ} (t w : ℝ) : Measurable (Ψ (m := m) t w) := by
  unfold Ψ
  refine Measurable.iSup fun p => ?_
  split_ifs
  · refine ENNReal.measurable_ofReal.comp ?_
    exact Finset.measurable_sum _ fun i _ =>
      continuous_abs.measurable.comp ((meas_eval _ i).sub (meas_eval _ i))
  · exact measurable_const

theorem meas_Δ {m : ℕ} (t : ℝ) : Measurable (Δ (m := m) t) := by
  unfold Δ
  refine Measurable.iSup fun s => ENNReal.measurable_ofReal.comp ?_
  exact Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp
    (((meas_eval _ i).comp measurable_fst).sub ((meas_eval _ i).comp measurable_snd))

theorem pv {m : ℕ} (f : ℝ → Fin m → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (fun r : ℝ≥0 => f (r : ℝ)) s.toNNReal = f s := by
  simp only [Real.coe_toNNReal _ hs]

theorem supDist_le_Φ {m : ℕ} (f : ℝ → Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i : Fin m, ∀ s : ℝ, 0 ≤ s → ContinuousWithinAt (fun r => f r i) (Set.Ici s) s) :
    supDist f (fun _ _ => 0) t ≤ Φ t (fun r : ℝ≥0 => f r) := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε / (m + 1) := by positivity
  obtain ⟨s', hs', _, hclose⟩ := grid_approx f hf hs hε' one_pos
  have h1 : ∑ i, |f s i - 0| ≤ ∑ i, |f s' i| + ε := by
    calc ∑ i, |f s i - 0| ≤ ∑ i, (|f s' i| + ε / (m + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sub_zero]
          have := hclose i
          have := abs_sub_abs_le_abs_sub (f s i) (f s' i)
          rw [abs_sub_comm] at this
          linarith
      _ = ∑ i, |f s' i| + m * (ε / (m + 1)) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ i, |f s' i| + ε := by
          have : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          linarith
  calc ENNReal.ofReal (∑ i, |f s i - 0|) ≤ ENNReal.ofReal (∑ i, |f s' i| + ε) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (∑ i, |f s' i|) + ε := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)]
        simp
    _ ≤ Φ t (fun r : ℝ≥0 => f r) + ε := by
        gcongr
        unfold Φ
        refine le_iSup_of_le ⟨s', hs'⟩ (le_of_eq ?_)
        rw [pv f (grid_sub ht hs').1]

theorem modulus_le_Ψ {m : ℕ} (f : ℝ → Fin m → ℝ) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hf : ∀ i : Fin m, ∀ s : ℝ, 0 ≤ s → ContinuousWithinAt (fun r => f r i) (Set.Ici s) s) :
    modulus f t δ ≤ Ψ t (2 * δ) (fun r : ℝ≥0 => f r) := by
  unfold modulus
  refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε / (2 * (m + 1)) := by positivity
  obtain ⟨u', hu', hud, hucl⟩ := grid_approx f hf h.1 hε' (half_pos hδ)
  obtain ⟨s', hs', hsd, hscl⟩ := grid_approx f hf h.2.1 hε' (half_pos hδ)
  have hd : |u' - s'| ≤ 2 * δ := by
    calc |u' - s'| = |(u' - u) + (u - s) + (s - s')| := by ring_nf
      _ ≤ |u' - u| + |u - s| + |s - s'| := abs_add_three _ _ _
      _ ≤ δ / 2 + δ + δ / 2 := by
          rw [abs_sub_comm s s']; linarith [h.2.2]
      _ = 2 * δ := by ring
  have h1 : ∑ i, |f u i - f s i| ≤ ∑ i, |f u' i - f s' i| + ε := by
    calc ∑ i, |f u i - f s i| ≤ ∑ i, (|f u' i - f s' i| + 2 * (ε / (2 * (m + 1)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hucl i
          have h2 := hscl i
          calc |f u i - f s i| = |(f u' i - f s' i) - (f u' i - f u i) + (f s' i - f s i)| := by
                ring_nf
            _ ≤ |(f u' i - f s' i) - (f u' i - f u i)| + |f s' i - f s i| := abs_add_le _ _
            _ ≤ |f u' i - f s' i| + |f u' i - f u i| + |f s' i - f s i| := by
                linarith [abs_sub (f u' i - f s' i) (f u' i - f u i)]
            _ ≤ _ := by linarith
      _ = ∑ i, |f u' i - f s' i| + m * (2 * (ε / (2 * (m + 1)))) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ i, |f u' i - f s' i| + ε := by
          have : (m : ℝ) * (2 * (ε / (2 * (m + 1)))) ≤ ε := by
            rw [show (2 : ℝ) * (ε / (2 * (m + 1))) = ε / (m + 1) by field_simp]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          linarith
  calc ENNReal.ofReal (∑ i, |f u i - f s i|) ≤ ENNReal.ofReal (∑ i, |f u' i - f s' i| + ε) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (∑ i, |f u' i - f s' i|) + ε := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)]
        simp
    _ ≤ Ψ t (2 * δ) (fun r : ℝ≥0 => f r) + ε := by
        gcongr
        unfold Ψ
        refine le_iSup_of_le (⟨u', hu'⟩, ⟨s', hs'⟩) ?_
        rw [if_pos hd, pv f (grid_sub ht hu').1, pv f (grid_sub ht hs').1]

theorem Φ_tri {m : ℕ} (t : ℝ) (G H : ℝ≥0 → Fin m → ℝ) : Φ t G ≤ Φ t H + Δ t (G, H) := by
  refine iSup_le fun s => ?_
  have hle : ∑ i, |G (s : ℝ).toNNReal i| ≤ ∑ i, |H (s : ℝ).toNNReal i| +
      ∑ i, |G (s : ℝ).toNNReal i - H (s : ℝ).toNNReal i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_add_le (H (s : ℝ).toNNReal i) (G (s : ℝ).toNNReal i - H (s : ℝ).toNNReal i)
    simp only [add_sub_cancel] at this
    exact this
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  exact add_le_add (le_iSup (fun s : grid t => ENNReal.ofReal (∑ i, |H (s : ℝ).toNNReal i|)) s)
    (le_iSup (fun s : grid t => ENNReal.ofReal
      (∑ i, |G (s : ℝ).toNNReal i - H (s : ℝ).toNNReal i|)) s)

theorem Ψ_tri {m : ℕ} (t w : ℝ) (G H : ℝ≥0 → Fin m → ℝ) :
    Ψ t w G ≤ Ψ t w H + Δ t (G, H) + Δ t (G, H) := by
  refine iSup_le fun p => ?_
  split_ifs with hp
  · set a := (p.1 : ℝ).toNNReal
    set b := (p.2 : ℝ).toNNReal
    have hle : ∑ i, |G a i - G b i| ≤ ∑ i, |H a i - H b i| + ∑ i, |G a i - H a i| +
        ∑ i, |G b i - H b i| := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      calc |G a i - G b i| = |(H a i - H b i) + (G a i - H a i) - (G b i - H b i)| := by ring_nf
        _ ≤ |(H a i - H b i) + (G a i - H a i)| + |G b i - H b i| := abs_sub _ _
        _ ≤ _ := by linarith [abs_add_le (H a i - H b i) (G a i - H a i)]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact le_iSup_of_le p (by rw [if_pos hp])
    · exact le_iSup (fun s : grid t => ENNReal.ofReal
        (∑ i, |G (s : ℝ).toNNReal i - H (s : ℝ).toNNReal i|)) p.1
    · exact le_iSup (fun s : grid t => ENNReal.ofReal
        (∑ i, |G (s : ℝ).toNNReal i - H (s : ℝ).toNNReal i|)) p.2
  · exact zero_le'

theorem Ψ_mono {m : ℕ} (t : ℝ) {w w' : ℝ} (hw : w ≤ w') (G : ℝ≥0 → Fin m → ℝ) :
    Ψ t w G ≤ Ψ t w' G := by
  refine iSup_le fun p => ?_
  split_ifs with hp
  · exact le_iSup_of_le p (by rw [if_pos (hp.trans hw)])
  · exact zero_le'

theorem Δ_le_supDist {m : ℕ} (f g : ℝ → Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Δ t ((fun r : ℝ≥0 => f r), (fun r : ℝ≥0 => g r)) ≤ supDist f g t := by
  refine iSup_le fun s => ?_
  have h0 := (grid_sub ht s.2)
  unfold supDist
  refine le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) => ENNReal.ofReal (∑ i, |f r i - g r i|))
    (s : ℝ) h0 (le_of_eq ?_)
  simp only [Real.coe_toNNReal _ h0.1]

theorem Φ_bdd {m : ℕ} (f : ℝ → Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Set.Icc 0 t)) : Φ t (fun r : ℝ≥0 => f r) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := m * C)) (iSup_le fun s => ?_)
  have h0 := grid_sub ht s.2
  rw [pv f h0.1]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i, |f s i| ≤ ∑ _i : Fin m, C :=
        Finset.sum_le_sum fun i _ => (norm_le_pi_norm (f s) i).trans (hC s h0)
    _ = m * C := by simp

theorem Ψ_small {m : ℕ} (f : ℝ → Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Set.Icc 0 t)) {e : ℝ} (he : 0 < e) :
    ∃ w > 0, Ψ t w (fun r : ℝ≥0 => f r) ≤ ENNReal.ofReal e := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (e / (m + 1)) (by positivity)
  refine ⟨δ / 2, half_pos hδ, iSup_le fun p => ?_⟩
  split_ifs with hp
  · have h1 := grid_sub ht p.1.2
    have h2 := grid_sub ht p.2.2
    rw [pv f h1.1, pv f h2.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : dist (f p.1) (f p.2) < e / (m + 1) :=
      hδ' _ h1 _ h2 (by rw [Real.dist_eq]; linarith)
    calc ∑ i, |f p.1 i - f p.2 i| ≤ ∑ _i : Fin m, e / (m + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := dist_le_pi_dist (f p.1) (f p.2) i
          rw [Real.dist_eq] at this
          linarith
      _ = m * (e / (m + 1)) := by simp
      _ ≤ e := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · exact zero_le'

theorem tail_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : ℕ → Ω → ℝ≥0∞) (hg : ∀ n, AEMeasurable (g n) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 0)) {c : ℝ≥0∞} (hc : 0 < c) :
    Tendsto (fun n => μ {ω | c < g n ω}) atTop (𝓝 0) := by
  set B : ℕ → Set Ω := fun n => ⋃ k ≥ n, {ω | c < g k ω}
  have hB : Tendsto (μ ∘ B) atTop (𝓝 (μ (⋂ n, B n))) := by
    refine tendsto_measure_iInter_atTop (fun n => ?_) ?_ ⟨0, measure_ne_top _ _⟩
    · exact NullMeasurableSet.biUnion (Set.to_countable _) fun k _ =>
        (hg k).nullMeasurable measurableSet_Ioi
    · intro a b hab
      exact Set.biUnion_mono (fun k hk => le_trans hab hk) fun _ _ => le_rfl
  have h0 : μ (⋂ n, B n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually (gt_mem_nhds hc))
    intro hmem
    obtain ⟨k, hk, hk'⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hmem N)
    exact absurd hk' (not_lt.2 (hN k hk).le)
  rw [h0] at hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun n => zero_le')
    fun n => measure_mono ?_
  exact fun ω hω => Set.mem_iUnion₂.2 ⟨n, le_rfl, hω⟩

theorem antitone_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, NullMeasurableSet (A n) μ) (hm : Antitone A)
    (h0 : ∀ᵐ ω ∂μ, ∃ n, ω ∉ A n) : Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
  have := tendsto_measure_iInter_atTop hA hm ⟨0, measure_ne_top _ _⟩
  have hz : μ (⋂ n, A n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with ω ⟨n, hn⟩ hmem
    exact hn (Set.mem_iInter.1 hmem n)
  rw [hz] at this
  exact this


end Aux_RankBasedSDI_ccct

open Aux_RankBasedSDI_ccct RankBasedSDI.LoadBalancing in
theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P'] {m : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ)
    (hZ : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (fun s => Z n ω s i) (Set.Ici t) t)
    (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0))
    (h : CouplingConverges P P' Z Zlim) :
    IsCTight P Z := by
  obtain ⟨Ω'', _, P'', Y, Ylim, hP, hYn, hYl, -, hconv⟩ := h
  set pY : ℕ → Ω'' → ℝ≥0 → Fin m → ℝ := fun n ω r => Y n ω r with hpY
  set pL : Ω'' → ℝ≥0 → Fin m → ℝ := fun ω r => Ylim ω r with hpL
  set pZ : ℕ → Ω → ℝ≥0 → Fin m → ℝ := fun n ω r => Z n ω r with hpZ
  set qL : Ω' → ℝ≥0 → Fin m → ℝ := fun ω r => Zlim ω r with hqL
  have hpLm : AEMeasurable pL P'' := hYl.aemeasurable_fst
  have hqLm : AEMeasurable qL P' := hYl.aemeasurable_snd
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hYn
  have hcont : ∀ᵐ ω ∂P', ∀ t, 0 ≤ t → ContinuousOn (fun s => Zlim ω s) (Set.Icc 0 t) := by
    filter_upwards [hlim] with ω hω t _
    exact continuousOn_pi.2 fun i => (hω i).mono Set.Icc_subset_Ici_self
  -- the coupling error tends to zero in probability
  have hΔ : ∀ t, 0 ≤ t → ∀ c : ℝ≥0∞, 0 < c →
      Tendsto (fun n => P'' {ω | c < Δ t (pY n ω, pL ω)}) atTop (𝓝 0) := by
    intro t ht c hc
    rw [← tendsto_add_atTop_iff_nat n0]
    refine tail_tendsto (fun n ω => Δ t (pY (n + n0) ω, pL ω)) (fun n =>
      (meas_Δ t).comp_aemeasurable ((hn0 (n + n0) (by omega)).aemeasurable_fst.prodMk hpLm))
      ?_ hc
    filter_upwards [hconv] with ω hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hω t ht).comp (tendsto_add_atTop_nat n0)) (fun n => zero_le')
      fun n => Δ_le_supDist (Y (n + n0) ω) (Ylim ω) ht
  constructor
  · intro t ht η hη
    have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (half_pos hη)
    have hlimtail : Tendsto (fun k : ℕ => P' {ω | ENNReal.ofReal k < Φ t (qL ω)}) atTop (𝓝 0) := by
      refine antitone_tendsto _ (fun k => ((meas_Φ t).comp_aemeasurable hqLm).nullMeasurable
        measurableSet_Ioi) ?_ ?_
      · intro a b hab ω hω
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hab)) hω
      · filter_upwards [hcont] with ω hω
        have hne := Φ_bdd (Zlim ω) ht (hω t ht)
        obtain ⟨k, hk⟩ := exists_nat_gt (Φ t (qL ω)).toReal
        refine ⟨k, fun hmem => ?_⟩
        have hmem' : ENNReal.ofReal k < Φ t (qL ω) := hmem
        rw [← ENNReal.ofReal_toReal hne] at hmem'
        exact absurd ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hmem') (not_lt.2 hk.le)
    obtain ⟨K0, hK0⟩ := (hlimtail.eventually (Iic_mem_nhds hη2)).exists
    have hev := (hΔ t ht 1 one_pos).eventually (Iic_mem_nhds hη2)
    refine ⟨(K0 : ℝ) + 1, ?_⟩
    filter_upwards [hev, eventually_ge_atTop n0] with n hn hn'
    have hID := hn0 n hn'
    calc P {ω | ENNReal.ofReal ((K0 : ℝ) + 1) < supDist (Z n ω) (fun _ _ => 0) t}
        ≤ P {ω | ENNReal.ofReal ((K0 : ℝ) + 1) < Φ t (pZ n ω)} := by
          refine measure_mono_ae ?_
          filter_upwards [hZ n] with ω hω hmem
          exact lt_of_lt_of_le hmem (supDist_le_Φ (Z n ω) ht hω)
      _ = P'' {ω | ENNReal.ofReal ((K0 : ℝ) + 1) < Φ t (pY n ω)} :=
          (hID.measure_mem_eq (measurableSet_lt measurable_const (meas_Φ t))).symm
      _ ≤ P'' ({ω | ENNReal.ofReal K0 < Φ t (pL ω)} ∪ {ω | 1 < Δ t (pY n ω, pL ω)}) := by
          refine measure_mono fun ω hω => ?_
          by_contra hcon
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon hω
          have := (Φ_tri t (pY n ω) (pL ω)).trans (add_le_add hcon.1 hcon.2)
          rw [ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_one] at hω
          exact absurd hω (not_lt.2 this)
      _ ≤ P'' {ω | ENNReal.ofReal K0 < Φ t (pL ω)} + P'' {ω | 1 < Δ t (pY n ω, pL ω)} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
          gcongr
          · exact le_of_eq_of_le (hYl.measure_mem_eq (s := {G | ENNReal.ofReal K0 < Φ t G})
              (measurableSet_lt measurable_const (meas_Φ t))) hK0
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  · intro t ht ε hε η hη
    have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (half_pos hη)
    have hlimtail : Tendsto (fun k : ℕ => P' {ω | ENNReal.ofReal (ε / 2) <
        Ψ t (1 / ((k : ℝ) + 1)) (qL ω)}) atTop (𝓝 0) := by
      refine antitone_tendsto _ (fun k => ((meas_Ψ t _).comp_aemeasurable hqLm).nullMeasurable
        measurableSet_Ioi) ?_ ?_
      · intro a b hab ω hω
        refine lt_of_lt_of_le hω (Ψ_mono t ?_ _)
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · filter_upwards [hcont] with ω hω
        obtain ⟨w, hw, hw'⟩ := Ψ_small (Zlim ω) ht (hω t ht) (by positivity : (0 : ℝ) < ε / 4)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hw
        refine ⟨k, fun hmem => ?_⟩
        have hmem' : ENNReal.ofReal (ε / 2) < Ψ t (1 / ((k : ℝ) + 1)) (qL ω) := hmem
        have h1 := (Ψ_mono t hk.le (qL ω)).trans hw'
        have h2 : ENNReal.ofReal (ε / 4) ≤ ENNReal.ofReal (ε / 2) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        exact absurd hmem' (not_lt.2 (h1.trans h2))
    obtain ⟨k0, hk0⟩ := (hlimtail.eventually (Iic_mem_nhds hη2)).exists
    have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by positivity)
    have hev := (hΔ t ht _ hε4).eventually (Iic_mem_nhds hη2)
    have hw0 : (0 : ℝ) < 1 / ((k0 : ℝ) + 1) := by positivity
    refine ⟨(1 / ((k0 : ℝ) + 1)) / 2, half_pos hw0, ?_⟩
    filter_upwards [hev, eventually_ge_atTop n0] with n hn hn'
    have hID := hn0 n hn'
    have h2w : 2 * ((1 / ((k0 : ℝ) + 1)) / 2) = 1 / ((k0 : ℝ) + 1) := by ring
    calc P {ω | ENNReal.ofReal ε < modulus (Z n ω) t ((1 / ((k0 : ℝ) + 1)) / 2)}
        ≤ P {ω | ENNReal.ofReal ε < Ψ t (1 / ((k0 : ℝ) + 1)) (pZ n ω)} := by
          refine measure_mono_ae ?_
          filter_upwards [hZ n] with ω hω hmem
          have := modulus_le_Ψ (Z n ω) ht (half_pos hw0) hω
          rw [h2w] at this
          exact lt_of_lt_of_le hmem this
      _ = P'' {ω | ENNReal.ofReal ε < Ψ t (1 / ((k0 : ℝ) + 1)) (pY n ω)} :=
          (hID.measure_mem_eq (measurableSet_lt measurable_const (meas_Ψ t _))).symm
      _ ≤ P'' ({ω | ENNReal.ofReal (ε / 2) < Ψ t (1 / ((k0 : ℝ) + 1)) (pL ω)} ∪
            {ω | ENNReal.ofReal (ε / 4) < Δ t (pY n ω, pL ω)}) := by
          refine measure_mono fun ω hω => ?_
          by_contra hcon
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon hω
          have := (Ψ_tri t _ (pY n ω) (pL ω)).trans
            (add_le_add (add_le_add hcon.1 hcon.2) hcon.2)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)] at this
          have he : ε / 2 + ε / 4 + ε / 4 = ε := by ring
          rw [he] at this
          exact absurd hω (not_lt.2 this)
      _ ≤ P'' {ω | ENNReal.ofReal (ε / 2) < Ψ t (1 / ((k0 : ℝ) + 1)) (pL ω)} +
            P'' {ω | ENNReal.ofReal (ε / 4) < Δ t (pY n ω, pL ω)} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
          gcongr
          · exact le_of_eq_of_le (hYl.measure_mem_eq
              (s := {G | ENNReal.ofReal (ε / 2) < Ψ t (1 / ((k0 : ℝ) + 1)) G})
              (measurableSet_lt measurable_const (meas_Ψ t _))) hk0
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
