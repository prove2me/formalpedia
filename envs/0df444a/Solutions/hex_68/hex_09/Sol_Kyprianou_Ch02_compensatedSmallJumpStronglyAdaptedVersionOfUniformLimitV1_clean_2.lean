-- Prove2me | solution 2 for Kyprianou.Ch02.compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:49:43.70364+00:00
-- url     : https://prove2.me/submissions/f27c9dad-78c6-4baa-bf6d-2278fb2fdefb

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.compensatedSmallJumpStronglyAdaptedVersionOfUniformLimitV1
-- Original proof   : submission 7533c5d1-8e96-4fc5-89a0-88e36efbd157 by pageman (2026-12-10T02:09:39.149663+00:00)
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

/-- A strongly adapted version of the compensated small-jump limit exists.

The uniform limit `M₀` of the compensated small-jump bands is, up to a null set, the limit of
the band processes.  For each integer window `j` the hypothesis provides a scale sequence `e j`
whose band processes converge to `M₀` almost surely and uniformly on `[0, j+1]`.  Fixing for each
time `t` an index `k t` with `t ≤ k t`, put

$$M(t,\omega) = \limsup_{n \to \infty} B_{e\,(k\ t)\ n}(t,\omega) .$$

Each band process is a martingale with respect to the completed Poisson filtration (the proved card
`compensatedBandL2MartingaleFixedCompletedV1_clean`), hence `B_e n t` is `ℱ t`-measurable; a limsup of
`ℱ t`-measurable functions is `ℱ t`-measurable, so `M t` is `ℱ t`-measurable for every `t` and `M`
is strongly adapted to `ℱ`.  The limsup agrees with `M₀ t ω` almost everywhere, because the band
sequence for the window `k t` converges to `M₀ t ω` there.

The hypothesis `hzero` is not used: the band processes vanish at time `0`.
-/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M₀ : ℝ≥0 → Ω → ℝ)
    (hzero : M₀ 0 = fun _ => 0)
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
                    M₀ t ω| < δ))
    :
    ∃ (M : ℝ≥0 → Ω → ℝ),
      (M 0 = fun _ => 0) ∧
      MeasureTheory.StronglyAdapted ℱ M ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = M₀ t ω) := by
  -- (1) one scale sequence per integer window
  have hseq : ∀ j : ℕ, ∃ (e : ℕ → ℝ),
      (∀ n, 0 < e n ∧ e n < 1) ∧
      (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (e n) t ω - M₀ t ω| < δ) := by
    intro j
    obtain ⟨e, _hanti, hbound, _hlim, hconv⟩ := huniform ((j : ℝ≥0) + 1) (by positivity)
    exact ⟨e, hbound, hconv⟩
  obtain ⟨ee, hee⟩ : ∃ (ee : ℕ → ℕ → ℝ), ∀ j : ℕ,
      (∀ n, 0 < ee j n ∧ ee j n < 1) ∧
      (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M₀ t ω| < δ) := by
    exact ⟨fun j => Classical.choose (hseq j), fun j => Classical.choose_spec (hseq j)⟩
  -- (1b) an index of the window that contains each time
  obtain ⟨k, hk⟩ : ∃ (k : ℝ≥0 → ℕ), ∀ t : ℝ≥0, (t : ℝ) ≤ (k t : ℝ) := by
    refine ⟨fun t => Classical.choose (exists_nat_ge (t : ℝ)),
      fun t => Classical.choose_spec (exists_nat_ge (t : ℝ))⟩
  -- (2) the version
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    limsup (fun n =>
      Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k t) n) t ω) atTop
  refine ⟨M, ?_, ?_, ?_⟩
  · -- M 0 = 0
    funext ω
    simp only [M]
    have hz : (fun n =>
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee (k 0) n) 0 ω) = fun _ => 0 := by
      funext n
      simp [Kyprianou.compensatedSmallJumpBand]
    rw [hz]
    exact (tendsto_const_nhds).limsup_eq
  · -- M is strongly adapted
    letI : ∀ i : ℝ≥0, MeasurableSpace ℝ := fun _ => inferInstance
    letI : ∀ i : ℝ≥0, OpensMeasurableSpace ℝ := fun _ => inferInstance
    letI : ∀ i : ℝ≥0, TopologicalSpace.PseudoMetrizableSpace ℝ := fun _ => inferInstance
    letI : ∀ i : ℝ≥0, SecondCountableTopology ℝ := fun _ => inferInstance
    have hAdapt : ∀ t : ℝ≥0, Measurable[ℱ t] (M t) := by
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
  · -- M agrees with M₀ almost everywhere
    have hall : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        Tendsto (fun n =>
          Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) atTop (nhds (M₀ t ω)) := by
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
          Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) atTop (nhds (M₀ t ω)) := by
      filter_upwards [ae_all_iff.mpr (fun j : ℕ => hall j)] with ω hω
      intro j t ht
      exact hω j t ht
    filter_upwards [hcomb] with ω hω
    intro t
    have hk' := hω (k t)
    have ht' : t ≤ (k t : ℝ≥0) + 1 := by
      have h1 : (t : ℝ) ≤ ((k t : ℕ) : ℝ) + 1 := le_trans (hk t) (by linarith)
      exact NNReal.coe_le_coe.mp h1
    have hten := hk' t ht'
    simp only [M]
    exact hten.limsup_eq
