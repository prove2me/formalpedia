-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictKilledOccupationIntegratesInclusiveLeftLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:16:22.97278+00:00
-- url     : https://prove2.me/submissions/0e581bf3-1172-4451-a57c-10f513c7ae98

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

private theorem weighted_survival_occupation {T Ω E : Type}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure T) (P : Measure Ω) [SFinite P]
    (q : T → ℝ≥0∞) (hq : Measurable q)
    (Y : T × Ω → E) (hY : Measurable Y)
    (S : Set (T × Ω)) (hS : MeasurableSet S) (U : Measure E)
    (hU : ∀ A : Set E, MeasurableSet A →
      U A = ∫⁻ t, q t * P {w | (t,w) ∈ S ∧ Y (t,w) ∈ A} ∂ν)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂U) =
      ∫⁻ t, q t * (∫⁻ w, S.indicator (g ∘ Y) (t,w) ∂P) ∂ν := by
  classical
  let F : T × Ω → ℝ≥0∞ := S.indicator (fun p => q p.1)
  let V : Measure (T × Ω) := (ν.prod P).withDensity F
  have hF : Measurable F := (hq.comp measurable_fst).indicator hS
  have hpush (f : E → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ y, f y ∂V.map Y) =
        ∫⁻ t, q t * (∫⁻ w, S.indicator (f ∘ Y) (t,w) ∂P) ∂ν := by
    rw [lintegral_map hf hY]
    change (∫⁻ p, f (Y p) ∂(ν.prod P).withDensity F) = _
    have hmfY : Measurable (fun p : T × Ω => f (Y p)) := hf.comp hY
    rw [lintegral_withDensity_eq_lintegral_mul _ hF hmfY]
    rw [lintegral_prod _ (hF.mul hmfY).aemeasurable]
    apply lintegral_congr
    intro t
    have hsec : Measurable (fun w : Ω => (t,w)) :=
      measurable_const.prodMk measurable_id
    have hmf : Measurable (fun w : Ω => S.indicator (f ∘ Y) (t,w)) :=
      ((hf.comp hY).indicator hS).comp hsec
    rw [← lintegral_const_mul _ hmf]
    apply lintegral_congr
    intro w
    simp only [Pi.mul_apply, F, Set.indicator_apply, Function.comp_apply]
    by_cases hw : (t,w) ∈ S <;> simp [hw]
  have hUV : U = V.map Y := by
    ext A hA
    have htest : Measurable (A.indicator (1 : E → ℝ≥0∞)) :=
      measurable_const.indicator hA
    have hOne := hpush _ htest
    rw [lintegral_indicator_one hA] at hOne
    rw [hU A hA, hOne]
    apply lintegral_congr
    intro t
    have hsec : Measurable (fun w : Ω => (t,w)) :=
      measurable_const.prodMk measurable_id
    have hsA : MeasurableSet {w : Ω | (t,w) ∈ S ∧ Y (t,w) ∈ A} :=
      (hS.preimage hsec).inter (hA.preimage (hY.comp hsec))
    rw [← lintegral_indicator_one hsA]
    congr 1
    apply lintegral_congr
    intro w
    by_cases hw : (t,w) ∈ S <;> by_cases hwa : Y (t,w) ∈ A <;>
      simp [Set.indicator_apply, Function.comp_apply, hw, hwa]
  rw [hUV]
  exact hpush g hg

/-- Any measurable test of the pre-jump reserve with the inclusive ruin mask
    integrates against the strict killed occupation measure. The two
    changes at a null set of physical times are justified path by path. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [T2Space E]
    (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν]
    (P : Measure Ω) [SFinite P]
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q)
    (Y L : ℝ≥0 × Ω → E) (hY : Measurable Y) (hL : Measurable L)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hCount : ∀ w : Ω, {t : ℝ≥0 | ¬ ContinuousAt (fun s => Y (s,w)) t}.Countable)
    (hLeft : ∀ (w : Ω) (t : ℝ≥0), 0 < t →
      Tendsto (fun s => Y (s,w)) (𝓝[<] t) (𝓝 (L (t,w))))
    (U : Measure E)
    (hU : ∀ A : Set E, MeasurableSet A →
      U A = ∫⁻ t, q t * P {w | (t : WithTop ℝ≥0) < τ w ∧ Y (t,w) ∈ A} ∂ν)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂U) =
      ∫⁻ t, q t * (∫⁻ w,
        if (t : WithTop ℝ≥0) ≤ τ w then g (L (t,w)) else 0 ∂P) ∂ν := by
  classical
  let S : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) < τ p.2}
  let B : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) ≤ τ p.2}
  have hC : Measurable (fun p : ℝ≥0 × Ω => (p.1 : WithTop ℝ≥0)) :=
    WithTop.measurable_coe.comp measurable_fst
  have hS : MeasurableSet S := measurableSet_lt hC (hτ.comp measurable_snd)
  have hB : MeasurableSet B := measurableSet_le hC (hτ.comp measurable_snd)
  let fY : ℝ≥0 × Ω → ℝ≥0∞ := S.indicator (g ∘ Y)
  let fL : ℝ≥0 × Ω → ℝ≥0∞ := fun p =>
    if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then g (L p) else 0
  have hfY : Measurable fY := (hg.comp hY).indicator hS
  have hfL : Measurable fL := (hg.comp hL).ite hB measurable_const
  have hLY (w : Ω) : (fun t => L (t,w)) =ᵐ[ν] (fun t => Y (t,w)) := by
    let Bad : Set ℝ≥0 := {t | ¬ ContinuousAt (fun s => Y (s,w)) t} ∪ {0}
    have hBad : Bad.Countable := (hCount w).union (Set.countable_singleton 0)
    have hAE : ∀ᵐ (t : ℝ≥0) ∂ν, t ∉ Bad := by
      rw [ae_iff]
      simpa using hBad.measure_zero ν
    filter_upwards [hAE] with t ht
    have hcont : ContinuousAt (fun s => Y (s,w)) t := by
      by_contra hn
      exact ht (Or.inl hn)
    have ht0 : 0 < t := pos_iff_ne_zero.mpr (fun he => ht (Or.inr he))
    have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    exact tendsto_nhds_unique (hLeft w t ht0) hcont.continuousWithinAt
  have hAe (w : Ω) :
      ∀ᵐ (t : ℝ≥0) ∂ν, (t : WithTop ℝ≥0) ≠ τ w := by
    rcases eq_or_ne (τ w) ⊤ with h | h
    · rw [h]
      exact Eventually.of_forall (fun _ => WithTop.coe_ne_top)
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
      rw [← hr]
      filter_upwards [ν.ae_ne r] with t ht
      exact fun he => ht (WithTop.coe_injective he)
  have hW : (∫⁻ y, g y ∂U) = ∫⁻ t, q t * (∫⁻ w, fY (t,w) ∂P) ∂ν :=
    weighted_survival_occupation ν P q hq Y hY S hS U hU g hg
  rw [hW]
  change _ = ∫⁻ t, q t * (∫⁻ w, fL (t,w) ∂P) ∂ν
  let G : (ℝ≥0 × Ω → ℝ≥0∞) → ℝ≥0 × Ω → ℝ≥0∞ :=
    fun f p => q p.1 * f p
  have hG (f : ℝ≥0 × Ω → ℝ≥0∞) (hf : Measurable f) : Measurable (G f) :=
    (hq.comp measurable_fst).mul hf
  have hprod (f : ℝ≥0 × Ω → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ p, G f p ∂ν.prod P) = ∫⁻ t, q t * (∫⁻ w, f (t,w) ∂P) ∂ν := by
    rw [lintegral_prod _ (hG f hf).aemeasurable]
    apply lintegral_congr
    intro t
    have hmf : Measurable (fun w : Ω => f (t,w)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ w, q t * f (t,w) ∂P) = _
    exact lintegral_const_mul _ hmf
  rw [← hprod fY hfY, ← hprod fL hfL]
  rw [lintegral_prod_symm _ (hG fY hfY).aemeasurable,
    lintegral_prod_symm _ (hG fL hfL).aemeasurable]
  apply lintegral_congr
  intro w
  apply lintegral_congr_ae
  filter_upwards [hAe w, hLY w] with t hne hEq
  by_cases hw : (t : WithTop ℝ≥0) ≤ τ w
  · have hs : (t,w) ∈ S := lt_of_le_of_ne hw hne
    simp only [G, fY, fL, Set.indicator_of_mem hs, Function.comp_apply, if_pos hw, hEq]
  · have hs : (t,w) ∉ S := fun h => hw (le_of_lt h)
    simp only [G, fY, fL, Set.indicator_of_notMem hs, if_neg hw]
