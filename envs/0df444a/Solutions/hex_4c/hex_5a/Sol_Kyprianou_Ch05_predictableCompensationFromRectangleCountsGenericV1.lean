-- Prove2me | solution 1 for Kyprianou.Ch05.predictableCompensationFromRectangleCountsGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:27:58.446839+00:00
-- url     : https://prove2.me/submissions/097844b0-4ed2-40f6-8883-8a2d75b2b8ce

import Theorems.hex_8b.hex_ad.Thm_AvramDividend_Classical_ripple_predictable_le_ambient_product
import Theorems.hex_2c.hex_0a.Thm_Kyprianou_Ch05_closedTimeBandIntensityFiniteGenericV1
import Theorems.hex_c8.hex_e1.Thm_Kyprianou_Ch05_predictableCompensationFiniteBandFromRectangleCountsGenericV1
import Theorems.hex_f3.hex_db.Thm_Kyprianou_Ch05_markedExpectedIntegralExhaustionGenericV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson
open Kyprianou.Ch05

/-- Generic mark-space extension: predictableCompensationFromRectangleCounts. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (psi : Real → E → Omega → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Omega) × E => psi (z.1.1 : Real) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ omega, (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
        psi z.1 z.2 omega ∂(N.N omega)) ∂P) =
      (∫⁻ omega, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
        (∫⁻ x, psi s x omega ∂levyMeasure) ∂volume) ∂P) := by
  intro t
  let f : ((NNReal × Omega) × E) → ENNReal := fun z =>
    psi (z.1.1 : Real) z.2 z.1.2
  let B : Nat → Set E := spanningSets levyMeasure
  have hB : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets levyMeasure
  have hm : Monotone B := fun _ _ h => spanningSets_mono h
  have hc : (⋃ n, B n) = Set.univ := iUnion_spanningSets levyMeasure
  have hfin (n : Nat) : referenceIntensity levyMeasure
      (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤ :=
    closedTimeBandIntensityFiniteGenericV1 levyMeasure t (B n) (measure_spanningSets_lt_top levyMeasure n)
  have hraw (n : Nat) : ∀ᵐ w ∂P, N.N w (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤ := by
    filter_upwards [N.integer_valued (measurableSet_Icc.prod (hB n)) (hfin n)] with w hw
    obtain ⟨k, hk⟩ := hw
    simp [hk]
  have hdet (n : Nat) : ∀ᵐ (_ : Omega) ∂P, referenceIntensity levyMeasure
      (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤ :=
    Filter.Eventually.of_forall (fun _ => hfin n)
  have hleft := markedExpectedIntegralExhaustionGenericV1 P F N.N
    (fun S hS => N.measurable_eval hS) t B hB hm hc hraw f hPsi
  have hright := markedExpectedIntegralExhaustionGenericV1 P F (fun _ => referenceIntensity levyMeasure)
    (fun _ _ => measurable_const) t B hB hm hc hdet f hPsi
  have hfull : (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
      f ((z.1.toNNReal, w), z.2) ∂(N.N w) ∂P) =
      (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
        f ((z.1.toNNReal, w), z.2) ∂(referenceIntensity levyMeasure) ∂P) := by
    rw [hleft, hright]
    congr 1
    funext n
    exact predictableCompensationFiniteBandFromRectangleCountsGenericV1 P levyMeasure F N hRect
      t (B n) (hB n) (measure_spanningSets_lt_top levyMeasure n) f hPsi
  have hPred := AvramDividend.Classical.ripple_predictable_le_ambient_product F
  have hfst : @Measurable ((NNReal × Omega) × E) (NNReal × Omega)
      inferInstance F.predictable Prod.fst :=
    fun S hS => (hPred S hS).preimage measurable_fst
  have hpair : @Measurable ((NNReal × Omega) × E) ((NNReal × Omega) × E)
      inferInstance (F.predictable.prod inferInstance) (fun z => (z.1, z.2)) :=
    hfst.prodMk measurable_snd
  have hle : F.predictable.prod inferInstance ≤
      (inferInstance : MeasurableSpace ((NNReal × Omega) × E)) := by
    intro S hS
    simpa using hpair hS
  have hf0 : Measurable f := hPsi.mono hle le_rfl
  have hregion : (referenceIntensity levyMeasure).restrict
      (Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ) =
      ((volume : Measure Real).restrict (Set.Icc 0 (t : Real))).prod levyMeasure := by
    rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (fun _ hs => hs.1)]
  calc
    _ = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
          f ((z.1.toNNReal, w), z.2) ∂(N.N w) ∂P) := by
      apply lintegral_congr
      intro w
      apply setLIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
      intro z hz
      simp [f, Real.coe_toNNReal', max_eq_left hz.1.1]
    _ = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
          f ((z.1.toNNReal, w), z.2) ∂(referenceIntensity levyMeasure) ∂P) := hfull
    _ = _ := by
      apply lintegral_congr
      intro w
      have hfg : Measurable (fun z : Real × E => f ((z.1.toNNReal, w), z.2)) :=
        hf0.comp (((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          measurable_const).prodMk measurable_snd)
      rw [hregion, lintegral_prod _ hfg.aemeasurable]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s hs
      simp [f, Real.coe_toNNReal', max_eq_left hs.1]
