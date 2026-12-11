-- Prove2me | solution 2 for FiniteEnergyPlane.tendstoUniformlyOn_comp_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:52:12.420261+00:00
-- url     : https://prove2.me/submissions/ee4607b5-7e82-4f58-8343-943090d742d4

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk



/-! Children U and F of P fb9b3dbb. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- U: uniform convergence of `e ∘ a i` transfers to `E ∘ a i` when `e` is injective and continuous on a
compact set `K` containing all values and `E` is continuous on `K`. -/
theorem tendstoUniformlyOn_comp_of_injOn_aux {α β γ ι X : Type*} [MetricSpace α] [MetricSpace β]
    [MetricSpace γ] {e : α → β} {E : α → γ} {K : Set α} (hK : IsCompact K)
    (he : ContinuousOn e K) (hinj : InjOn e K) (hE : ContinuousOn E K)
    {S : Set X} {l : Filter ι} {a : ι → X → α} {b : X → α}
    (ha : ∀ i, ∀ x ∈ S, a i x ∈ K) (hb : ∀ x ∈ S, b x ∈ K)
    (hconv : TendstoUniformlyOn (fun i x => e (a i x)) (fun x => e (b x)) l S) :
    TendstoUniformlyOn (fun i x => E (a i x)) (fun x => E (b x)) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  -- a modulus: `dist (e p) (e q) < δ → dist (E p) (E q) < ε` on `K`
  have hmod : ∃ δ > 0, ∀ p ∈ K, ∀ q ∈ K, dist (e p) (e q) < δ → dist (E p) (E q) < ε := by
    have hKK : IsCompact (K ×ˢ K) := hK.prod hK
    have hE1 : ContinuousOn (fun pq : α × α => E pq.1) (K ×ˢ K) :=
      hE.comp continuousOn_fst fun pq (h : pq ∈ K ×ˢ K) => h.1
    have hE2 : ContinuousOn (fun pq : α × α => E pq.2) (K ×ˢ K) :=
      hE.comp continuousOn_snd fun pq (h : pq ∈ K ×ˢ K) => h.2
    have he1 : ContinuousOn (fun pq : α × α => e pq.1) (K ×ˢ K) :=
      he.comp continuousOn_fst fun pq (h : pq ∈ K ×ˢ K) => h.1
    have he2 : ContinuousOn (fun pq : α × α => e pq.2) (K ×ˢ K) :=
      he.comp continuousOn_snd fun pq (h : pq ∈ K ×ˢ K) => h.2
    have hfc : ContinuousOn (fun pq : α × α => dist (E pq.1) (E pq.2)) (K ×ˢ K) :=
      continuous_dist.comp_continuousOn (hE1.prodMk hE2)
    have hgc : ContinuousOn (fun pq : α × α => dist (e pq.1) (e pq.2)) (K ×ˢ K) :=
      continuous_dist.comp_continuousOn (he1.prodMk he2)
    set A : Set (α × α) := K ×ˢ K ∩ (fun pq : α × α => dist (E pq.1) (E pq.2)) ⁻¹' Ici ε with hA
    have hAc : IsCompact A :=
      hKK.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed hKK.isClosed isClosed_Ici)
        inter_subset_left
    rcases A.eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun p hp q hq _ => ?_⟩
      by_contra hc
      push_neg at hc
      have : (p, q) ∈ A := ⟨⟨hp, hq⟩, hc⟩
      rw [h0] at this; exact this
    · obtain ⟨pq₀, hpq₀, hmin⟩ := hAc.exists_isMinOn hne (hgc.mono inter_subset_left)
      refine ⟨dist (e pq₀.1) (e pq₀.2), ?_, fun p hp q hq hpq => ?_⟩
      · rcases (dist_nonneg (x := e pq₀.1) (y := e pq₀.2)).lt_or_eq with h | h
        · exact h
        · exfalso
          have hpe : e pq₀.1 = e pq₀.2 := dist_eq_zero.1 h.symm
          have := hinj hpq₀.1.1 hpq₀.1.2 hpe
          have hε' := hpq₀.2
          simp only [mem_preimage, mem_Ici] at hε'
          rw [this, dist_self] at hε'
          linarith
      · by_contra hc
        push_neg at hc
        have hmem : (p, q) ∈ A := ⟨⟨hp, hq⟩, hc⟩
        have := hmin hmem
        simp only [mem_setOf_eq] at this
        linarith
  obtain ⟨δ, hδ, hδε⟩ := hmod
  filter_upwards [hconv δ hδ] with i hi x hx
  exact hδε _ (hb x hx) _ (ha i x hx) (hi x hx)

/-- F: the positive `dλ₀`-area of a `C¹` disk is finite. -/
theorem diskArea_lt_top_aux (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : diskArea e < ⊤ := by
  have hj0 : Continuous (j0 : V 1 → V 1) := by
    refine continuous_pi fun k => ?_
    by_cases h : (k : ℕ) % 2 = 0
    · simp only [j0, h, dif_pos]; fun_prop
    · simp only [j0, h, dif_neg, not_false_eq_true]; fun_prop
  have hom : Continuous (fun p : V 1 × V 1 => omega0 p.1 p.2) := by
    unfold omega0 dot
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp (hj0.comp continuous_fst)).mul
        ((continuous_apply k).comp continuous_snd)
  have hd : Continuous (fderiv ℝ e) := he.continuous_fderiv (by simp)
  have hf : Continuous (fun z => omega0 (ds e z) (dt e z)) := by
    unfold ds dt
    exact hom.comp ((hd.clm_apply continuous_const).prodMk (hd.clm_apply continuous_const))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  unfold diskArea
  calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (omega0 (ds e z) (dt e z))
      ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal M := by
        refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal ?_
        exact (le_abs_self _).trans (hM z (ball_subset_closedBall hz))
    _ = ENNReal.ofReal M * volume (ball (0 : ℂ) 1) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {α β γ ι X : Type*} [MetricSpace α] [MetricSpace β]
    [MetricSpace γ] {e : α → β} {E : α → γ} {K : Set α} (hK : IsCompact K)
    (he : ContinuousOn e K) (hinj : InjOn e K) (hE : ContinuousOn E K)
    {S : Set X} {l : Filter ι} {a : ι → X → α} {b : X → α}
    (ha : ∀ i, ∀ x ∈ S, a i x ∈ K) (hb : ∀ x ∈ S, b x ∈ K)
    (hconv : TendstoUniformlyOn (fun i x => e (a i x)) (fun x => e (b x)) l S) :
    TendstoUniformlyOn (fun i x => E (a i x)) (fun x => E (b x)) l S :=
  tendstoUniformlyOn_comp_of_injOn_aux hK he hinj hE ha hb hconv
