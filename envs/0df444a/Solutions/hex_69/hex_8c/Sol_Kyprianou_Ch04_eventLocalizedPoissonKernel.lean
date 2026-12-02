-- Prove2me | solution 1 for Kyprianou.Ch04.eventLocalizedPoissonKernel
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T06:58:51.208619+00:00
-- url     : https://prove2.me/submissions/817f5287-91a6-4ea7-8571-0309bc80dd39

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
open MeasureTheory Filter LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch04

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure Real) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (phi : Real -> Real -> Omega -> Real)
    (hPhi : IsAdmissiblePoissonKernel P F phi)
    (u t : NNReal) (hut : u ≤ t)
    (A : Set Omega) (hA : MeasurableSet[F u] A) :
    ∃ psi : Real -> Real -> Omega -> Real,
      IsAdmissiblePoissonKernel P F psi ∧
      (∫⁻ omega,
        (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
          ENNReal.ofReal (psi z.1 z.2 omega) ∂(N.N omega)) ∂P) =
      (∫⁻ omega in A,
        (∫⁻ z in Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ,
          ENNReal.ofReal (phi z.1 z.2 omega) ∂(N.N omega)) ∂P) ∧
      (∫⁻ omega,
        (∫⁻ s in Set.Icc (0 : Real) (t : Real),
          (∫⁻ x, ENNReal.ofReal (psi s x omega) ∂levyMeasure)
          ∂volume) ∂P) =
      (∫⁻ omega in A,
        (∫⁻ s in Set.Ioc (u : Real) (t : Real),
          (∫⁻ x, ENNReal.ofReal (phi s x omega) ∂levyMeasure)
          ∂volume) ∂P) := by
  classical
  have hAmeas : MeasurableSet A := (F.le u) A hA
  have hu0 : (0 : Real) ≤ (u : Real) := by positivity
  have hIocIcc : Set.Ioc (u : Real) (t : Real) ⊆ Set.Icc (0 : Real) (t : Real) := by
    intro s hs
    exact ⟨le_trans hu0 (le_of_lt hs.1), hs.2⟩
  have hIccProdM : MeasurableSet (Set.prod (Set.Icc (0 : Real) (t : Real)) (Set.univ : Set Real)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hIocProdM : MeasurableSet (Set.prod (Set.Ioc (u : Real) (t : Real)) (Set.univ : Set Real)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hIccM : MeasurableSet (Set.Icc (0 : Real) (t : Real)) := measurableSet_Icc
  have hIocM : MeasurableSet (Set.Ioc (u : Real) (t : Real)) := measurableSet_Ioc
  have hIocProd : Set.prod (Set.Ioc (u : Real) (t : Real)) (Set.univ : Set Real) ⊆
      Set.prod (Set.Icc (0 : Real) (t : Real)) (Set.univ : Set Real) :=
    Set.prod_mono hIocIcc (Set.Subset.rfl : (Set.univ : Set Real) ⊆ Set.univ)
  refine ⟨fun s x ω => if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real) then phi s x ω else 0,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- nonnegativity
    intro s x ω
    dsimp only
    split_ifs with h
    · exact hPhi.1 s x ω
    · exact le_refl 0
  · -- joint measurability
    dsimp only
    have hS : MeasurableSet {z : (Real × Real) × Omega |
        z.2 ∈ A ∧ z.1.1 ∈ Set.Ioc (u : Real) (t : Real)} :=
      (hAmeas.preimage measurable_snd).inter
        (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
    exact Measurable.ite hS hPhi.2.1 measurable_const
  · -- frozen-time adaptedness
    intro t'
    dsimp only
    by_cases h : (t' : Real) ∈ Set.Ioc (u : Real) (t : Real)
    · have hut' : u < t' := by exact_mod_cast h.1
      have hA' : MeasurableSet[F t'] A := (F.mono hut'.le) A hA
      have hfun : (fun z : Omega × Real => if z.1 ∈ A ∧ (t' : Real) ∈ Set.Ioc (u : Real) (t : Real)
            then phi (t' : Real) z.2 z.1 else 0)
          = (Set.prod A Set.univ).indicator (fun z : Omega × Real => phi (t' : Real) z.2 z.1) := by
        funext z
        by_cases hz : z.1 ∈ A
        · rw [Set.indicator_of_mem (show z ∈ Set.prod A Set.univ from ⟨hz, trivial⟩)]
          simp [hz, h]
        · rw [Set.indicator_of_notMem (show z ∉ Set.prod A Set.univ from fun hh => hz hh.1)]
          simp [hz]
      rw [hfun]
      exact Measurable.indicator (hPhi.2.2.1 t') (hA'.prod MeasurableSet.univ)
    · have hfun : (fun z : Omega × Real => if z.1 ∈ A ∧ (t' : Real) ∈ Set.Ioc (u : Real) (t : Real)
            then phi (t' : Real) z.2 z.1 else 0) = 0 := by
        funext z
        simp only [Pi.zero_apply]
        exact if_neg (fun hh => h hh.2)
      rw [hfun]
      exact measurable_const
  · -- almost-sure left-continuity in time
    intro x
    filter_upwards [hPhi.2.2.2 x] with ω hω
    intro t₀ ht₀
    by_cases hAω : ω ∈ A
    · by_cases h1 : (t₀ : Real) ≤ (u : Real)
      · have hni : (t₀ : Real) ∉ Set.Ioc (u : Real) (t : Real) :=
          fun hh => (not_lt.mpr h1) hh.1
        have hval : (if ω ∈ A ∧ (t₀ : Real) ∈ Set.Ioc (u : Real) (t : Real)
            then phi (t₀ : Real) x ω else 0) = 0 := if_neg (fun hh => hni hh.2)
        have hev : (fun s => if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
              then phi s x ω else 0) =ᶠ[nhdsWithin (t₀ : Real) (Set.Iio (t₀ : Real))] (fun _ => 0) := by
          apply eventually_nhdsWithin_of_forall
          intro s hs
          have hsni : s ∉ Set.Ioc (u : Real) (t : Real) :=
            fun hh => (not_lt.mpr (le_trans (le_of_lt hs) h1)) hh.1
          exact if_neg (fun hh => hsni hh.2)
        rw [hval]
        exact tendsto_const_nhds.congr' hev.symm
      · push_neg at h1
        by_cases h2 : (t₀ : Real) ≤ (t : Real)
        · have hmem : (t₀ : Real) ∈ Set.Ioc (u : Real) (t : Real) := ⟨h1, h2⟩
          have hval : (if ω ∈ A ∧ (t₀ : Real) ∈ Set.Ioc (u : Real) (t : Real)
              then phi (t₀ : Real) x ω else 0) = phi (t₀ : Real) x ω :=
            if_pos ⟨hAω, hmem⟩
          have hev : (fun s => phi s x ω) =ᶠ[nhdsWithin (t₀ : Real) (Set.Iio (t₀ : Real))]
              (fun s => if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
                then phi s x ω else 0) := by
            have hIoi : ∀ᶠ s in nhds (t₀ : Real), (u : Real) < s := Ioi_mem_nhds h1
            filter_upwards [hIoi.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
              with s hs hsio
            exact (if_pos ⟨hAω, hs, le_trans (le_of_lt hsio) h2⟩).symm
          rw [hval]
          exact (hω t₀ ht₀).congr' hev
        · push_neg at h2
          have hni : (t₀ : Real) ∉ Set.Ioc (u : Real) (t : Real) :=
            fun hh => (not_le.mpr h2) hh.2
          have hval : (if ω ∈ A ∧ (t₀ : Real) ∈ Set.Ioc (u : Real) (t : Real)
              then phi (t₀ : Real) x ω else 0) = 0 := if_neg (fun hh => hni hh.2)
          have hev : (fun s => if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
                then phi s x ω else 0) =ᶠ[nhdsWithin (t₀ : Real) (Set.Iio (t₀ : Real))] (fun _ => 0) := by
            have hIoi : ∀ᶠ s in nhds (t₀ : Real), (t : Real) < s := Ioi_mem_nhds h2
            filter_upwards [hIoi.filter_mono nhdsWithin_le_nhds] with s hs
            have hsni : s ∉ Set.Ioc (u : Real) (t : Real) :=
              fun hh => (not_le.mpr hs) hh.2
            exact if_neg (fun hh => hsni hh.2)
          rw [hval]
          exact tendsto_const_nhds.congr' hev.symm
    · have hfun : (fun s => if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
          then phi s x ω else 0) = (fun _ => 0) :=
        funext fun s => if_neg (fun hh => hAω hh.1)
      have hval : (if ω ∈ A ∧ (t₀ : Real) ∈ Set.Ioc (u : Real) (t : Real)
          then phi (t₀ : Real) x ω else 0) = 0 := if_neg (fun hh => hAω hh.1)
      rw [hfun, hval]
      exact tendsto_const_nhds
  · -- first integral identity (Poisson random measure)
    dsimp only
    have key1 : ∀ ω, (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
          ENNReal.ofReal (if ω ∈ A ∧ z.1 ∈ Set.Ioc (u : Real) (t : Real)
            then phi z.1 z.2 ω else 0) ∂(N.N ω))
        = if ω ∈ A then (∫⁻ z in Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ,
            ENNReal.ofReal (phi z.1 z.2 ω) ∂(N.N ω)) else 0 := by
      intro ω
      by_cases hAω : ω ∈ A
      · rw [if_pos hAω]
        have hpt : ∀ z : Real × Real, ENNReal.ofReal (if ω ∈ A ∧ z.1 ∈ Set.Ioc (u : Real) (t : Real)
              then phi z.1 z.2 ω else 0)
            = (Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ).indicator
                (fun z => ENNReal.ofReal (phi z.1 z.2 ω)) z := by
          intro z
          by_cases hz : z.1 ∈ Set.Ioc (u : Real) (t : Real)
          · rw [Set.indicator_of_mem (show z ∈ Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ
              from ⟨hz, trivial⟩)]
            simp [hAω, hz]
          · rw [Set.indicator_of_notMem (show z ∉ Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ
              from fun hh => hz hh.1)]
            simp [hz]
        rw [lintegral_congr hpt, ← lintegral_indicator hIccProdM
          ((Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ).indicator
            (fun z => ENNReal.ofReal (phi z.1 z.2 ω)))]
        have hind : ∀ z : Real × Real,
            (Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ).indicator
              ((Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ).indicator
                (fun z => ENNReal.ofReal (phi z.1 z.2 ω))) z
            = (Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ).indicator
                (fun z => ENNReal.ofReal (phi z.1 z.2 ω)) z := by
          intro z
          rw [Set.indicator_indicator, Set.inter_eq_right.mpr hIocProd]
        rw [lintegral_congr hind, lintegral_indicator hIocProdM
          (fun z => ENNReal.ofReal (phi z.1 z.2 ω))]
      · rw [if_neg hAω]
        have hpt : ∀ z : Real × Real, ENNReal.ofReal (if ω ∈ A ∧ z.1 ∈ Set.Ioc (u : Real) (t : Real)
              then phi z.1 z.2 ω else 0) = 0 := by
          intro z
          rw [if_neg (fun hh => hAω hh.1)]
          simp
        rw [lintegral_congr hpt]
        simp
    rw [← lintegral_indicator hAmeas
      (fun ω => ∫⁻ z in Set.prod (Set.Ioc (u : Real) (t : Real)) Set.univ,
        ENNReal.ofReal (phi z.1 z.2 ω) ∂(N.N ω))]
    exact lintegral_congr key1
  · -- second integral identity (compensator)
    dsimp only
    have key2 : ∀ ω, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
          (∫⁻ x, ENNReal.ofReal (if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
            then phi s x ω else 0) ∂levyMeasure) ∂volume)
        = if ω ∈ A then (∫⁻ s in Set.Ioc (u : Real) (t : Real),
            (∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure) ∂volume) else 0 := by
      intro ω
      by_cases hAω : ω ∈ A
      · rw [if_pos hAω]
        have hpt : ∀ s : Real, (∫⁻ x, ENNReal.ofReal (if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
              then phi s x ω else 0) ∂levyMeasure)
            = (Set.Ioc (u : Real) (t : Real)).indicator
                (fun s => ∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure) s := by
          intro s
          by_cases hs : s ∈ Set.Ioc (u : Real) (t : Real)
          · rw [Set.indicator_of_mem hs]
            apply lintegral_congr
            intro x
            simp [hAω, hs]
          · rw [Set.indicator_of_notMem hs]
            have hz : ∀ x : Real, ENNReal.ofReal (if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
                then phi s x ω else 0) = 0 := by
              intro x
              rw [if_neg (fun hh => hs hh.2)]
              simp
            rw [lintegral_congr hz]
            simp
        rw [lintegral_congr hpt, ← lintegral_indicator hIccM
          ((Set.Ioc (u : Real) (t : Real)).indicator
            (fun s => ∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure))]
        have hind : ∀ s : Real,
            (Set.Icc (0 : Real) (t : Real)).indicator
              ((Set.Ioc (u : Real) (t : Real)).indicator
                (fun s => ∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure)) s
            = (Set.Ioc (u : Real) (t : Real)).indicator
                (fun s => ∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure) s := by
          intro s
          rw [Set.indicator_indicator, Set.inter_eq_right.mpr hIocIcc]
        rw [lintegral_congr hind, lintegral_indicator hIocM
          (fun s => ∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure)]
      · rw [if_neg hAω]
        have hpt : ∀ s : Real, (∫⁻ x, ENNReal.ofReal (if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
              then phi s x ω else 0) ∂levyMeasure) = 0 := by
          intro s
          have hz : ∀ x : Real, ENNReal.ofReal (if ω ∈ A ∧ s ∈ Set.Ioc (u : Real) (t : Real)
              then phi s x ω else 0) = 0 := by
            intro x
            rw [if_neg (fun hh => hAω hh.1)]
            simp
          rw [lintegral_congr hz]
          simp
        rw [lintegral_congr hpt]
        simp
    rw [← lintegral_indicator hAmeas
      (fun ω => ∫⁻ s in Set.Ioc (u : Real) (t : Real),
        (∫⁻ x, ENNReal.ofReal (phi s x ω) ∂levyMeasure) ∂volume)]
    exact lintegral_congr key2
