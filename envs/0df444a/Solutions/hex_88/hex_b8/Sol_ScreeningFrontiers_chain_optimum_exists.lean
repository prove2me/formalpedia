-- Prove2me | solution 1 for ScreeningFrontiers.chain_optimum_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:41.80358+00:00
-- url     : https://prove2.me/submissions/0f307a76-f9ac-42ef-8418-ed40f9a577f4

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery
import Theorems.hex_8a.hex_34.Thm_ScreeningFrontiers_helly_selection_on

open MeasureTheory Set ScreeningFrontiers Filter Topology

namespace COEAux

lemma alloc_mono {α : Type*} (T : Set ℝ) (v : α → ℝ → ℝ) (Y : Set α) (ψ : α → ℝ)
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, ψ y < ψ y' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v y' t - v y t < v y' t' - v y t')
    (m : Mech α) (hR : RangeIn T Y m) (hIC : IC v T m) :
    MonotoneOn (fun t => ψ (m.alloc t)) T := by
  intro t ht t' ht' htt
  rcases eq_or_lt_of_le htt with h | h
  · subst h; exact le_rfl
  by_contra hc
  push Not at hc
  have h1 := hsid (m.alloc t') (hR t' ht') (m.alloc t) (hR t ht) hc t ht t' ht' h
  have h2 := hIC t ht t' ht'
  have h3 := hIC t' ht' t ht
  linarith

lemma U_mono {α : Type*} (T : Set ℝ) (v : α → ℝ → ℝ) (Y : Set α)
    (hmono : ∀ y ∈ Y, MonotoneOn (v y) T)
    (m : Mech α) (hR : RangeIn T Y m) (hIC : IC v T m) :
    MonotoneOn (fun t => v (m.alloc t) t - m.pay t) T := by
  intro t ht t' ht' htt
  have h1 := hIC t' ht' t ht
  have h2 := hmono (m.alloc t) (hR t ht) ht ht' htt
  simp only
  linarith

lemma bounds {α : Type*} [MeasurableSpace α] (T : Set ℝ) (v : α → ℝ → ℝ) (Y : Set α) (μ : Measure ℝ)
    (m : Mech α) (hF : Feasible v T Y μ m) (t0 : ℝ) (ht0 : t0 ∈ T)
    (hn : m.pay t0 = v (m.alloc t0) t0) (M : ℝ) (hM : ∀ y ∈ Y, ∀ t ∈ T, |v y t| ≤ M) :
    ∀ t ∈ T, 0 ≤ v (m.alloc t) t - m.pay t ∧ v (m.alloc t) t - m.pay t ≤ 2 * M ∧
      |m.pay t| ≤ 3 * M := by
  intro t ht
  have hIR := hF.2.2.2 t ht
  have hIC := hF.2.2.1 t0 ht0 t ht
  have a1 := abs_le.1 (hM _ (hF.2.1 t ht) t ht)
  have a2 := abs_le.1 (hM _ (hF.2.1 t ht) t0 ht0)
  have a3 : v (m.alloc t) t0 - m.pay t ≤ 0 := by linarith
  refine ⟨hIR, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma normalize {α : Type*} [MeasurableSpace α] (T : Set ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (lam : ℝ → ℝ) (hlamint : Integrable lam μ)
    (hlam1 : ∫ t, lam t ∂μ ≤ 1) (Λ : ℝ) (hlamb : ∀ᵐ t ∂μ, ‖lam t‖ ≤ Λ)
    (hlamae : AEStronglyMeasurable lam μ)
    (v : α → ℝ → ℝ) (Y : Set α) (hmono : ∀ y ∈ Y, MonotoneOn (v y) T)
    (t0 : ℝ) (ht0 : IsLeast T t0) (m : Mech α) (hF : Feasible v T Y μ m) :
    ∃ m' : Mech α, Feasible v T Y μ m' ∧ m'.pay t0 = v (m'.alloc t0) t0 ∧
      objective v μ lam m ≤ objective v μ lam m' := by
  set c := v (m.alloc t0) t0 - m.pay t0 with hc
  have hc0 : 0 ≤ c := hF.2.2.2 t0 ht0.1
  refine ⟨⟨m.alloc, fun t => m.pay t + c⟩, ⟨⟨hF.1.1, hF.1.2.1.add measurable_const, hF.1.2.2.1,
    hF.1.2.2.2.add (integrable_const c)⟩, hF.2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht s hs
    have := hF.2.2.1 t ht s hs
    simp only
    linarith
  · intro t ht
    have h1 := hF.2.2.1 t ht t0 ht0.1
    have h2 := hmono (m.alloc t0) (hF.2.1 t0 ht0.1) ht0.1 ht (ht0.2 ht)
    simp only
    linarith
  · simp only [hc]; ring
  · unfold objective
    have hf : Integrable (fun t => lam t * (v (m.alloc t) t - m.pay t) + m.pay t) μ :=
      ((hF.1.2.2.1.sub hF.1.2.2.2).bdd_mul hlamae hlamb).add hF.1.2.2.2
    have heq : (fun t => lam t * (v (m.alloc t) t - (m.pay t + c)) + (m.pay t + c)) =
        fun t => (lam t * (v (m.alloc t) t - m.pay t) + m.pay t) + (c - c * lam t) := by
      funext t; ring
    have hg : Integrable (fun t => c - c * lam t) μ :=
      (integrable_const c).sub (hlamint.const_mul c)
    have hgi : ∫ t, (c - c * lam t) ∂μ = c - c * ∫ t, lam t ∂μ := by
      rw [integral_sub (integrable_const c) (hlamint.const_mul c), integral_const_mul,
        integral_const]
      simp
    simp only
    rw [heq, integral_add hf hg, hgi]
    nlinarith

lemma obj_bound {α : Type*} [MeasurableSpace α] (T : Set ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hTae : ∀ᵐ t ∂μ, t ∈ T) (lam : ℝ → ℝ) (Λ : ℝ) (hΛ : ∀ t ∈ T, ‖lam t‖ ≤ Λ)
    (v : α → ℝ → ℝ) (Y : Set α) (M : ℝ) (hM : ∀ y ∈ Y, ∀ t ∈ T, |v y t| ≤ M)
    (t0 : ℝ) (ht0 : t0 ∈ T) (m : Mech α) (hF : Feasible v T Y μ m)
    (hn : m.pay t0 = v (m.alloc t0) t0) :
    objective v μ lam m ≤ Λ * (2 * M) + 3 * M := by
  unfold objective
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun t => lam t * (v (m.alloc t) t - m.pay t) + m.pay t) (C := Λ * (2 * M) + 3 * M)
    (hTae.mono fun t ht => by
      obtain ⟨b1, b2, b3⟩ := bounds T v Y μ m hF t0 ht0 hn M hM t ht
      have h1 := hΛ t ht
      rw [Real.norm_eq_abs] at h1 ⊢
      have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans h1
      have h2 : |v (m.alloc t) t - m.pay t| ≤ 2 * M := abs_le.2 ⟨by linarith, b2⟩
      calc |lam t * (v (m.alloc t) t - m.pay t) + m.pay t|
          ≤ |lam t * (v (m.alloc t) t - m.pay t)| + |m.pay t| := abs_add_le _ _
        _ = |lam t| * |v (m.alloc t) t - m.pay t| + |m.pay t| := by rw [abs_mul]
        _ ≤ Λ * (2 * M) + 3 * M := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hΛ0) b3)
  simp only [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

lemma compact {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.MetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
    (T : Set ℝ) (hT : IsCompact T) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hTae : ∀ᵐ t ∂μ, t ∈ T)
    (lam : ℝ → ℝ) (hlamae : AEStronglyMeasurable lam μ) (Λ : ℝ) (hΛ : ∀ t ∈ T, ‖lam t‖ ≤ Λ)
    (v : α → ℝ → ℝ) (Y : Set α) (hY : IsCompact Y)
    (hv : ContinuousOn (fun z : α × ℝ => v z.1 z.2) (Y ×ˢ T))
    (hmono : ∀ y ∈ Y, MonotoneOn (v y) T)
    (ψ : α → ℝ) (hψ : ContinuousOn ψ Y) (hψinj : InjOn ψ Y)
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, ψ y < ψ y' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v y' t - v y t < v y' t' - v y t')
    (M : ℝ) (hM : ∀ y ∈ Y, ∀ t ∈ T, |v y t| ≤ M) (t0 : ℝ) (ht0 : t0 ∈ T)
    (y0 : α) (ms : ℕ → Mech α) (hms : ∀ k, Feasible v T Y μ (ms k))
    (hn : ∀ k, (ms k).pay t0 = v ((ms k).alloc t0) t0) :
    ∃ m : Mech α, Feasible v T Y μ m ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => objective v μ lam (ms (φ k))) atTop (𝓝 (objective v μ lam m)) := by
  classical
  have hαne : Nonempty α := ⟨y0⟩
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ ((hms 0).2.1 t0 ht0) t0 ht0)
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ t0 ht0)
  have hrange : ∀ k, ∀ t ∈ T, (ms k).alloc t ∈ Y := fun k => (hms k).2.1
  have hUb := fun k => bounds T v Y μ (ms k) (hms k) t0 ht0 (hn k) M hM
  obtain ⟨Ψ, hΨ⟩ := hY.exists_bound_of_continuousOn hψ
  obtain ⟨φ1, hφ1, hG⟩ := helly_selection_on T (fun k t => ψ ((ms k).alloc t)) Ψ
    (fun k => alloc_mono T v Y ψ hsid (ms k) (hms k).2.1 (hms k).2.2.1)
    (fun k t ht => by simpa [Real.norm_eq_abs] using hΨ _ (hrange k t ht))
  obtain ⟨φ2, hφ2, hW⟩ := helly_selection_on T
    (fun k t => v ((ms (φ1 k)).alloc t) t - (ms (φ1 k)).pay t) (2 * M)
    (fun k => U_mono T v Y hmono (ms (φ1 k)) (hms _).2.1 (hms _).2.2.1)
    (fun k t ht => abs_le.2 ⟨by linarith [(hUb (φ1 k) t ht).1], (hUb (φ1 k) t ht).2.1⟩)
  choose! G hG using hG
  choose! W hW using hW
  set φ : ℕ → ℕ := φ1 ∘ φ2 with hφdef
  have hφ : StrictMono φ := hφ1.comp hφ2
  have hG' : ∀ t ∈ T, Tendsto (fun k => ψ ((ms (φ k)).alloc t)) atTop (𝓝 (G t)) :=
    fun t ht => (hG t ht).comp hφ2.tendsto_atTop
  have hGmem : ∀ t ∈ T, ∃ y ∈ Y, ψ y = G t := fun t ht =>
    (hY.image_of_continuousOn hψ).isClosed.mem_of_tendsto (hG' t ht)
      (Eventually.of_forall fun k => ⟨_, hrange _ t ht, rfl⟩)
  choose! Aℓ hAℓY hAℓG using hGmem
  have hcY : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  have hemb : IsClosedEmbedding (Y.domRestrict ψ) :=
    Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hψ)
      (injOn_iff_injective.1 hψinj)
  have hAconv : ∀ t ∈ T, Tendsto (fun k => (ms (φ k)).alloc t) atTop (𝓝 (Aℓ t)) := by
    intro t ht
    have key := (hemb.tendsto_nhds_iff (g := fun k => (⟨(ms (φ k)).alloc t, hrange _ t ht⟩ : Y))
      (x := ⟨Aℓ t, hAℓY t ht⟩)).2 (by
        simpa [Function.comp_def, Set.domRestrict, hAℓG t ht] using hG' t ht)
    exact (continuous_subtype_val.tendsto _).comp key
  have hvc : ∀ s ∈ T, ∀ t ∈ T,
      Tendsto (fun k => v ((ms (φ k)).alloc s) t) atTop (𝓝 (v (Aℓ s) t)) := by
    intro s hs t ht
    have h1 := (hv (Aℓ s, t) ⟨hAℓY s hs, ht⟩).tendsto
    have h2 : Tendsto (fun k => ((ms (φ k)).alloc s, t)) atTop (𝓝[Y ×ˢ T] (Aℓ s, t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hAconv s hs).prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun k => ⟨hrange _ s hs, ht⟩⟩
    exact h1.comp h2
  have hW' : ∀ t ∈ T, Tendsto (fun k => v ((ms (φ k)).alloc t) t - (ms (φ k)).pay t)
      atTop (𝓝 (W t)) := fun t ht => hW t ht
  have hPconv : ∀ t ∈ T, Tendsto (fun k => (ms (φ k)).pay t) atTop
      (𝓝 (v (Aℓ t) t - W t)) := by
    intro t ht
    refine ((hvc t ht t ht).sub (hW' t ht)).congr (fun k => ?_)
    ring
  have hW0 : ∀ t ∈ T, 0 ≤ W t := fun t ht =>
    ge_of_tendsto' (hW' t ht) (fun k => (hUb (φ k) t ht).1)
  have hW2 : ∀ t ∈ T, W t ≤ 2 * M := fun t ht =>
    le_of_tendsto' (hW' t ht) (fun k => (hUb (φ k) t ht).2.1)
  let m : Mech α := ⟨fun t => if t ∈ T then Aℓ t else y0,
    fun t => if t ∈ T then v (Aℓ t) t - W t else 0⟩
  have hmA : ∀ t ∈ T, m.alloc t = Aℓ t := fun t ht => if_pos ht
  have hmP : ∀ t ∈ T, m.pay t = v (Aℓ t) t - W t := fun t ht => if_pos ht
  have hAm : Measurable m.alloc := by
    refine measurable_of_tendsto_metrizable
      (f := fun k t => if t ∈ T then (ms (φ k)).alloc t else y0)
      (fun k => Measurable.ite hTm (hms _).1.1 measurable_const) ?_
    rw [tendsto_pi_nhds]
    intro t
    by_cases ht : t ∈ T
    · simp only [ht, if_true, m]; exact hAconv t ht
    · simp only [ht, if_false, m]; exact tendsto_const_nhds
  have hPm : Measurable m.pay := by
    refine measurable_of_tendsto_metrizable
      (f := fun k t => if t ∈ T then (ms (φ k)).pay t else 0)
      (fun k => Measurable.ite hTm (hms _).1.2.1 measurable_const) ?_
    rw [tendsto_pi_nhds]
    intro t
    by_cases ht : t ∈ T
    · simp only [ht, if_true, m]; exact hPconv t ht
    · simp only [ht, if_false, m]; exact tendsto_const_nhds
  have hvae : AEStronglyMeasurable (fun t => v (m.alloc t) t) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k t => v ((ms (φ k)).alloc t) t)
      (fun k => (hms _).1.2.2.1.aestronglyMeasurable)
      (hTae.mono fun t ht => by rw [hmA t ht]; exact hvc t ht t ht)
  have hvint : Integrable (fun t => v (m.alloc t) t) μ :=
    Integrable.of_bound hvae M (hTae.mono fun t ht => by
      rw [Real.norm_eq_abs, hmA t ht]; exact hM _ (hAℓY t ht) t ht)
  have hPint : Integrable m.pay μ :=
    Integrable.of_bound hPm.aestronglyMeasurable (3 * M) (hTae.mono fun t ht => by
      rw [Real.norm_eq_abs, hmP t ht]
      have := abs_le.1 (hM _ (hAℓY t ht) t ht)
      have := hW0 t ht
      have := hW2 t ht
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  have hmF : Feasible v T Y μ m := by
    refine ⟨⟨hAm, hPm, hvint, hPint⟩, fun t ht => by rw [hmA t ht]; exact hAℓY t ht, ?_, ?_⟩
    · intro t ht s hs
      rw [hmA t ht, hmA s hs, hmP t ht, hmP s hs]
      have h := le_of_tendsto_of_tendsto' ((hvc s hs t ht).sub (hPconv s hs)) (hW' t ht)
        (fun k => (hms (φ k)).2.2.1 t ht s hs)
      linarith
    · intro t ht
      rw [hmA t ht, hmP t ht]
      linarith [hW0 t ht]
  refine ⟨m, hmF, φ, hφ, ?_⟩
  unfold objective
  refine tendsto_integral_of_dominated_convergence (fun _ => Λ * (2 * M) + 3 * M)
    (fun k => (hlamae.mul ((hms _).1.2.2.1.aestronglyMeasurable.sub
      (hms _).1.2.1.aestronglyMeasurable)).add (hms _).1.2.1.aestronglyMeasurable)
    (integrable_const _) (fun k => hTae.mono fun t ht => ?_) (hTae.mono fun t ht => ?_)
  · obtain ⟨b1, b2, b3⟩ := hUb (φ k) t ht
    have h1 := hΛ t ht
    rw [Real.norm_eq_abs] at h1 ⊢
    have h2 : |v ((ms (φ k)).alloc t) t - (ms (φ k)).pay t| ≤ 2 * M := abs_le.2 ⟨by linarith, b2⟩
    calc |lam t * (v ((ms (φ k)).alloc t) t - (ms (φ k)).pay t) + (ms (φ k)).pay t|
        ≤ |lam t * (v ((ms (φ k)).alloc t) t - (ms (φ k)).pay t)| + |(ms (φ k)).pay t| :=
          abs_add_le _ _
      _ = |lam t| * |v ((ms (φ k)).alloc t) t - (ms (φ k)).pay t| + |(ms (φ k)).pay t| := by
          rw [abs_mul]
      _ ≤ Λ * (2 * M) + 3 * M := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hΛ0) b3
  · rw [hmA t ht, hmP t ht]
    have e : v (Aℓ t) t - (v (Aℓ t) t - W t) = W t := by ring
    rw [e]
    exact (tendsto_const_nhds.mul (hW' t ht)).add (hPconv t ht)

end COEAux

open COEAux in
theorem solution {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.MetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
    (T : Set ℝ) (hT : IsCompact T) (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (v : α → ℝ → ℝ) (Y : Set α) (hY : IsCompact Y) (hYne : Y.Nonempty)
    (hv : ContinuousOn (fun z : α × ℝ => v z.1 z.2) (Y ×ˢ T))
    (hmono : ∀ y ∈ Y, MonotoneOn (v y) T)
    (ψ : α → ℝ) (hψ : ContinuousOn ψ Y) (hψinj : InjOn ψ Y)
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, ψ y < ψ y' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v y' t - v y t < v y' t' - v y t') :
    ∃ m : Mech α, Feasible v T Y μ m ∧
      ∀ m' : Mech α, Feasible v T Y μ m' → objective v μ lam m' ≤ objective v μ lam m := by
  classical
  have hP : IsProbabilityMeasure μ := hμ.1
  have hTae : ∀ᵐ t ∂μ, t ∈ T := ae_iff.2 hμ.2
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h2 := hμ.2
    rw [h, Set.compl_empty] at h2
    simp at h2
  obtain ⟨t0, ht0⟩ := hT.exists_isLeast hTne
  obtain ⟨y0, hy0⟩ := hYne
  obtain ⟨M0, hM0⟩ := (hY.prod hT).exists_bound_of_continuousOn hv
  have hM : ∀ y ∈ Y, ∀ t ∈ T, |v y t| ≤ M0 := fun y hy t ht => by
    simpa [Real.norm_eq_abs] using hM0 (y, t) ⟨hy, ht⟩
  obtain ⟨Λ, hΛ⟩ := hT.exists_bound_of_continuousOn hlam.1
  have hlamae : AEStronglyMeasurable lam μ := by
    have := hlam.1.aestronglyMeasurable (μ := μ) hTm
    rwa [Measure.restrict_eq_self_of_ae_mem hTae] at this
  have hlamb : ∀ᵐ t ∂μ, ‖lam t‖ ≤ Λ := hTae.mono fun t ht => hΛ t ht
  have hlamint : Integrable lam μ := Integrable.of_bound hlamae Λ hlamb
  let N : Set ℝ := {x | ∃ m : Mech α, Feasible v T Y μ m ∧ m.pay t0 = v (m.alloc t0) t0 ∧
    x = objective v μ lam m}
  have hNne : N.Nonempty := by
    refine ⟨_, ⟨⟨fun _ => y0, fun _ => v y0 t0⟩, ⟨⟨measurable_const, measurable_const, ?_,
      integrable_const _⟩, fun t _ => hy0, fun t _ s _ => le_rfl, fun t ht => ?_⟩, rfl, rfl⟩⟩
    · have hc : ContinuousOn (v y0) T :=
        hv.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy0, ht⟩)
      have hae := hc.aestronglyMeasurable (μ := μ) hTm
      rw [Measure.restrict_eq_self_of_ae_mem hTae] at hae
      exact Integrable.of_bound hae M0 (hTae.mono fun t ht => by
        rw [Real.norm_eq_abs]; exact hM y0 hy0 t ht)
    · have := hmono y0 hy0 ht0.1 ht (ht0.2 ht)
      simp only
      linarith
  have hNbdd : BddAbove N := ⟨Λ * (2 * M0) + 3 * M0, by
    rintro _ ⟨m, hF, hn, rfl⟩
    exact obj_bound T μ hTae lam Λ hΛ v Y M0 hM t0 ht0.1 m hF hn⟩
  obtain ⟨u, -, hu, huN⟩ := exists_seq_tendsto_sSup hNne hNbdd
  choose ms hms hmsn hmsobj using huN
  obtain ⟨m, hmF, φ, hφ, hconv⟩ := compact T hT μ hTae lam hlamae Λ hΛ v Y hY hv hmono ψ hψ
    hψinj hsid M0 hM t0 ht0.1 y0 ms hms hmsn
  have hconv2 : Tendsto (fun k => objective v μ lam (ms (φ k))) atTop (𝓝 (sSup N)) :=
    (hu.comp hφ.tendsto_atTop).congr (fun k => hmsobj (φ k))
  have hobj : objective v μ lam m = sSup N := tendsto_nhds_unique hconv hconv2
  refine ⟨m, hmF, fun m' hm' => ?_⟩
  obtain ⟨m'', h1, h2, h3⟩ := normalize T μ lam hlamint hlam.2.2.2 Λ hlamb hlamae v Y hmono
    t0 ht0 m' hm'
  rw [hobj]
  exact h3.trans (le_csSup hNbdd ⟨m'', h1, h2, rfl⟩)
