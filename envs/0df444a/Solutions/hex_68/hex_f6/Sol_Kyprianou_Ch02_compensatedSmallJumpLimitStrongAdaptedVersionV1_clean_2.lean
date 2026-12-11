-- Prove2me | solution 2 for Kyprianou.Ch02.compensatedSmallJumpLimitStrongAdaptedVersionV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:48:53.360668+00:00
-- url     : https://prove2.me/submissions/f6a4d86b-eb23-41fd-9600-37d318fcad00

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.compensatedSmallJumpLimitStrongAdaptedVersionV1
-- Original proof   : submission fd6967e8-1e07-4eb6-a50c-7b24cd5b5d6d by pageman (2026-12-10T02:12:01.148938+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of pageman.
--

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_67.hex_d8.Thm_Kyprianou_Ch02_compensatedBandL2MartingaleFixedCompletedV1_clean
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section

/-- A strongly adapted version of the compensated small-jump limit, still a uniform limit of the bands.

The uniform limit `M` of the compensated small-jump bands admits a version `M'` which is strongly
adapted to the completed Poisson filtration `F` and which is *itself* an almost surely uniform
limit of the band processes on compact time windows.

The construction is the one of `compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1`: for each
integer window `j` the hypothesis supplies a scale sequence `e j` whose band processes converge to
`M` almost surely and uniformly on `[0, j+1]`; fixing for each time `t` a natural number `k t` with
`t ≤ k t`, put

$$M'(t,\omega) = \limsup_{n \to \infty} B_{e\,(k\ t)\ n}(t,\omega) .$$

Each band process is a martingale with respect to `F` (the proved card
`compensatedBandL2MartingaleFixedCompletedV1_clean`), so `B_e n t` is `F t`-measurable; a limsup of
`F t`-measurable functions is `F t`-measurable, hence `M' t` is `F t`-measurable for every `t` and
`M'` is strongly adapted to `F`.  The limsup agrees with `M` almost everywhere, because the band
sequence for the window `k t` converges to `M t ω`.

The last conjunct — that `M'` is still an a.s. uniform limit of the bands — is immediate: take the
witness `ε` supplied by the hypothesis for a window that contains `[0, T]`; the band processes
`B_{ε n}` converge uniformly on `[0, T]` to `M`, and `M' = M` almost everywhere, so they converge
uniformly on `[0, T]` to `M'` as well.

-/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ))
    :
    ∃ (M' : ℝ≥0 → Ω → ℝ),
      (M' 0 = fun _ => 0) ∧
      MeasureTheory.StronglyAdapted ℱ M' ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, M' t ω = M t ω) ∧
            ∀ T : ℝ≥0, 0 < T →
              ∃ ε : ℕ → ℝ,
                StrictAnti ε ∧
                (∀ n, 0 < ε n ∧ ε n < 1) ∧
                Tendsto ε Filter.atTop (nhds 0) ∧
                (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
                  ∃ n₀ : ℕ, ∀ n ≥ n₀,
                    ∀ t : ℝ≥0, t ≤ T →
                      |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                          M' t ω| < δ) := by
  -- (1) one scale sequence per integer window
  have hseq : ∀ j : ℕ, ∃ (e : ℕ → ℝ),
      (∀ n, 0 < e n ∧ e n < 1) ∧
      (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (e n) t ω - M t ω| < δ) := by
    intro j
    obtain ⟨e, _hanti, hbound, _hlim, hconv⟩ := huniform ((j : ℝ≥0) + 1) (by positivity)
    exact ⟨e, hbound, hconv⟩
  obtain ⟨ee, hee⟩ : ∃ (ee : ℕ → ℕ → ℝ), ∀ j : ℕ,
      (∀ n, 0 < ee j n ∧ ee j n < 1) ∧
      (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω| < δ) := by
    exact ⟨fun j => Classical.choose (hseq j), fun j => Classical.choose_spec (hseq j)⟩
  -- (1b) an index of the window that contains each time
  obtain ⟨k, hk⟩ : ∃ (k : ℝ≥0 → ℕ), ∀ t : ℝ≥0, (t : ℝ) ≤ (k t : ℝ) := by
    refine ⟨fun t => Classical.choose (exists_nat_ge (t : ℝ)),
      fun t => Classical.choose_spec (exists_nat_ge (t : ℝ))⟩
  -- (2) the version
  let M' : ℝ≥0 → Ω → ℝ := fun t ω =>
    limsup (fun n =>
      Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k t) n) t ω) atTop
  -- (3) M' agrees with M almost everywhere
  have hall : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
      Tendsto (fun n =>
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) atTop (nhds (M t ω)) := by
    intro j
    filter_upwards [(hee j).2] with ω hω
    intro t ht
    refine Metric.tendsto_atTop.2 ?_
    intro δ hδ
    obtain ⟨n₀, hn₀⟩ := hω δ hδ
    refine ⟨n₀, fun n hn => ?_⟩
    have h := hn₀ n hn t ht
    simpa [Real.dist_eq] using h
  have hcomb : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
      Tendsto (fun n =>
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) atTop (nhds (M t ω)) := by
    filter_upwards [ae_all_iff.mpr (fun j : ℕ => hall j)] with ω hω
    intro j t ht
    exact hω j t ht
  have haeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M' t ω = M t ω := by
    filter_upwards [hcomb] with ω hω
    intro t
    have hk' := hω (k t)
    have ht' : t ≤ (k t : ℝ≥0) + 1 := by
      have h1 : (t : ℝ) ≤ ((k t : ℕ) : ℝ) + 1 := le_trans (hk t) (by linarith)
      exact NNReal.coe_le_coe.mp h1
    have hten := hk' t ht'
    simp only [M']
    exact hten.limsup_eq
  refine ⟨M', ?_, ?_, ?_, ?_⟩
  · -- M' 0 = 0
    funext ω
    simp only [M']
    have hz : (fun n =>
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k 0) n) 0 ω) = fun _ => 0 := by
      funext n
      simp [Kyprianou.compensatedSmallJumpBand]
    rw [hz]
    exact (tendsto_const_nhds).limsup_eq
  · -- M' is strongly adapted
    letI : ∀ i : ℝ≥0, MeasurableSpace ℝ := fun _ => inferInstance
    letI : ∀ i : ℝ≥0, OpensMeasurableSpace ℝ := fun _ => inferInstance
    letI : ∀ i : ℝ≥0, TopologicalSpace.PseudoMetrizableSpace ℝ := fun _ => inferInstance
    letI : ∀ i : ℝ≥0, SecondCountableTopology ℝ := fun _ => inferInstance
    have hAdapt : ∀ t : ℝ≥0, Measurable[ℱ t] (M' t) := by
      intro t
      have hf : ∀ n : ℕ, Measurable[ℱ t] (fun ω =>
          Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k t) n) t ω) := by
        intro n
        have hmart : MeasureTheory.Martingale
            (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k t) n)) ℱ P :=
          (Kyprianou.Ch02.compensatedBandL2MartingaleFixedCompletedV1_clean P levyMeasure hlevyMeasure N ℱ hℱ
            (ee (k t) n) ((hee _).1 n).1 ((hee _).1 n).2).1
        have hstrong : MeasureTheory.StronglyAdapted ℱ
            (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k t) n)) := hmart.1
        exact hstrong.adapted t
      letI : MeasurableSpace Ω := ℱ t
      exact Measurable.limsup hf
    exact Adapted.stronglyAdapted hAdapt
  · -- M' agrees with M almost everywhere
    exact haeq
  · -- M' is still an a.s. uniform limit of the band processes
    intro T _hT
    obtain ⟨j, hj⟩ := exists_nat_ge (T : ℝ)
    obtain ⟨ε, hanti, hbound, hlim, hconv⟩ := huniform ((j : ℝ≥0) + 1) (by positivity)
    refine ⟨ε, hanti, hbound, hlim, ?_⟩
    filter_upwards [hconv, haeq] with ω hω hω'
    intro δ hδ
    obtain ⟨n₀, hn₀⟩ := hω δ hδ
    refine ⟨n₀, fun n hn => ?_⟩
    intro t ht
    have htj : t ≤ (j : ℝ≥0) + 1 := by
      have h2 : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mp ht
      have h3 : (T : ℝ) ≤ ((j : ℕ) : ℝ) := hj
      have h1 : (t : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by linarith
      exact NNReal.coe_le_coe.mp h1
    have hb := hn₀ n hn t htj
    have ha := hω' t
    rw [ha]
    exact hb
