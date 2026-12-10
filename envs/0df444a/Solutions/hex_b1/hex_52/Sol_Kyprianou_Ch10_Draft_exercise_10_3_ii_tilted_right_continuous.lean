-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:01:13.485682+00:00
-- url     : https://prove2.me/submissions/9c9267f8-21ed-4c76-802d-e12310f49da0

/- Parallel-3000 F20 repair — assembled single-file proof.
Target node: b1529310-a8dc-593f-81a2-03ec8aabe470
`Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_right_continuous` — Open.
Assembled from the seven worker toolkit files (setup, m0, ef, conv_super,
ville, mesh_dyadic, assembly) by the coordinator. All helpers are local to
this file; donors cited are only their published theorems (M3, L1, L2,
first-moment, density_integrates_to_one). The Ville/maximal bound is rebuilt
from first principles (`ville_maximal`); `lemma_6` is NOT imported. Never
cites c0230f76 / 89aff328. Never imports ScaleFramework. -/

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_e1.hex_9f.Def_Kyprianou_Ch10_Core05
import Definitions.hex_2b.hex_e8.Def_Kyprianou_Ch10_TiltedTransitionKernel
import Definitions.hex_ce.hex_45.Def_Kyprianou_Ch10_SizeBiasedTransition
import Theorems.hex_05.hex_d8.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_markov_repaired
import Theorems.hex_2a.hex_5c.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_uniform_escape
import Theorems.hex_6b.hex_d3.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_supermartingale
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

/-- The escape test function `f(m) = 1 / (1 + m.toReal)` as a real number. -/
noncomputable def tiltEscapeFun (m : Mass) : ℝ := 1 / (1 + m.toReal)

/-! ### Worker setup (`toolkit/setup.lean`) -/

theorem setup_hCt :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ)
        (hB : HasBranching Y) (hM : HasPathMarkov Y) (hCad : HasCadlagPaths Y)
        (hCons : ConservativePopulation Y) (hT : HasIdentifiedMechanism Y T)
        (hSlope : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hrho : 0 ≤ rho)
        (hk : T.killing = 0)
        (hDeriv : Tendsto
          (fun θ : Time =>
            deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
          atTop atTop)
        (hTail : ∃ a : Time, 0 < a ∧
          (∫⁻ s in Set.Ici (a : ℝ),
            (if 0 < Mechanism.psi T (Real.toNNReal s) then
              ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
             else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤)
        (hρ0 : rho = 0) (x : Time) (hx : 0 < x)
        (C : Conditioning.CandidateLaw Ω)
        (hCnd : IsPopulationConditioning Y rho x C),
        IsProbabilityMeasure C.tilted := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd
  -- The goal is `C.tilted univ = 1`: the single field of the class.
  constructor
  -- Stage 1: the first-moment donor at time `1`, under the original law.
  have hFM := Kyprianou.Ch10.Grey.actual_population_first_moment
    Y T hT hk rho hSlope hrho x 1 hx
  -- Stage 1a: `Y_1` is integrable under `Y.law x`.
  have hInt0 : Integrable (fun ω => (Y.process 1 ω).toReal) (Y.law x) := hFM.1
  -- Stage 1b: the mean formula from the donor.
  have hMean0 : (∫ ω, (Y.process 1 ω).toReal ∂ Y.law x)
      = (x : ℝ) * Real.exp (-rho * ((1 : Time) : ℝ)) := hFM.2
  -- Stage 2: at `rho = 0` the exponential factor is `exp 0 = 1`,
  -- so the mean of `Y_1` is exactly `x`.
  have hMean : (∫ ω, (Y.process 1 ω).toReal ∂ Y.law x) = (x : ℝ) := by
    rw [hρ0] at hMean0
    -- `hMean0` is now `... = x * Real.exp (-0 * 1)`; simplify the exponential.
    simpa using hMean0
  -- Stage 2a: scale the integrable function by `exp (rho * 1)` and divide by `x`.
  -- This is the exact integrand the Round9 donor expects.
  have hInt : Integrable
      (fun ω => Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ))
      (Y.law x) :=
    (hInt0.const_mul (Real.exp (rho * (1 : ℝ)))).div_const (x : ℝ)
  -- Stage 2b: the scaled mean is `x`: at `rho = 0` the factor `exp (rho * 1)` is 1.
  have hMean2 : (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal ∂ Y.law x)
      = (x : ℝ) := by
    rw [hρ0]
    simp only [zero_mul, Real.exp_zero, one_mul]
    exact hMean
  -- Stage 3: the Round9 donor: the population density integrates to one.
  have h1 : (∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x) = 1 :=
    Kyprianou.Ch10.Round9.population_density_integrates_to_one Y rho x 1 hx hInt hMean2
  -- Stage 3a: the conditioning clause identifies `C.tilted univ` with that integral.
  have h2 : C.tilted Set.univ
      = ∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x := by
    have h2raw := hCnd.2.2 1 Set.univ one_pos MeasurableSet.univ
    rwa [setLIntegral_univ] at h2raw
  -- Stage 3b: chain the two equalities to close the goal.
  rw [h2, h1]

/-!
## Path-map and coordinate measurability

`naturalPast Y u` is, by definition, the comap of the path map
`ω ↦ (v ↦ Y_{v.1} ω)` along the pi measurable space on `{v : Time // v ≤ u}`.
So coordinate sets are measurable in the natural past exactly when they are
preimages of measurable cylinder sets, and a natural-past-measurable set is
ambient-measurable because the path map itself is measurable.
-/

/-- The path map `ω ↦ (v ↦ Y_{v.1} ω)` is measurable for every horizon `u`. -/
theorem setup_hpiMeas :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (u : Time),
        Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) := by
  intro Ω m Y u
  -- Measurability into a pi type is measurability of every coordinate.
  apply measurable_pi_lambda
  intro v
  -- Each coordinate `ω ↦ Y_{v.1} ω` is measurable by the raw data.
  exact Y.measurable_coordinate v.1

/-- Coordinate sets are measurable in the natural past (comap argument). -/
theorem setup_hcoord :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (u : Time) (B : Set Mass), MeasurableSet B →
        MeasurableSet[naturalPast Y u] {ω | Y.process u ω ∈ B} := by
  intro Ω m Y u B hB
  -- Unfold the natural past: it is the comap of the path map.
  unfold naturalPast
  -- Step 1: the coordinate set is the preimage of a cylinder set under the
  -- path map. The cylinder picks out the coordinate `⟨u, le_refl u⟩`.
  have hpre : (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) ⁻¹'
        {p : {v : Time // v ≤ u} → Mass | p ⟨u, le_refl u⟩ ∈ B}
        = {ω | Y.process u ω ∈ B} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  -- Step 2: the cylinder set is measurable: it is the preimage of `B`
  -- under evaluation at `⟨u, le_refl u⟩`, and evaluation is measurable.
  -- (The index needs an explicit subtype ascription: without it the
  -- anonymous constructor `⟨u, le_refl u⟩` has no expected type.)
  have hmeas : MeasurableSet
      {p : {v : Time // v ≤ u} → Mass | p ⟨u, le_refl u⟩ ∈ B} :=
    (measurable_pi_apply (⟨u, le_refl u⟩ : {v : Time // v ≤ u})) hB
  -- Step 3: a comap-measurable set is a preimage of a measurable set.
  exact MeasurableSpace.measurableSet_comap.mpr ⟨_, hmeas, hpre⟩

/-- The coordinate `Y_u` is measurable with respect to its own natural past. -/
theorem setup_hcoordMeas :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω)
        (hcoord : ∀ (u : Time) (B : Set Mass), MeasurableSet B →
          MeasurableSet[naturalPast Y u] {ω | Y.process u ω ∈ B})
        (u : Time),
        Measurable[naturalPast Y u] (Y.process u) := by
  intro Ω m Y hcoord u B hB
  -- The preimage `{ω | Y_u ω ∈ B}` is exactly the coordinate set.
  -- (`Measurable` unfolds definitionally to the preimage condition, so
  -- `intro` sees through the definition; there is no `measurable_def`
  -- iff-lemma in this Mathlib revision.)
  exact hcoord u B hB

/-- A `naturalPast`-measurable set is ambient-measurable. -/
theorem setup_hAmb :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω)
        (hπmeas : ∀ u : Time,
          Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω))
        {u : Time} {E : Set Ω},
        MeasurableSet[naturalPast Y u] E → MeasurableSet E := by
  intro Ω m Y hπmeas u E hE
  -- Unfold the natural past: `E` is a comap-preimage of some set `E'`.
  unfold naturalPast at hE
  obtain ⟨E', hE', hEq⟩ := MeasurableSpace.measurableSet_comap.mp hE
  -- Step 1: rewrite `E` as the preimage of `E'` under the path map.
  have hEq' : E
      = (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) ⁻¹' E' :=
    hEq.symm
  rw [hEq']
  -- Step 2: the path map is measurable, so the preimage of the measurable
  -- set `E'` is measurable.
  exact (hπmeas u) hE'

/-!
## Facts about the escape function `tiltEscapeFun`

`tiltEscapeFun m = 1 / (1 + m.toReal)`. All five facts are proved directly
from the definition: measurability from `toReal` being measurable, the
sign facts from `1 + m.toReal` being positive, the `≤ 1` bound from
`1 ≤ 1 + m.toReal`, and antitonicity from `toReal` being monotone on the
finite part (the `z ≠ ⊤` hypothesis is exactly what makes `toReal` monotone).
-/

/-- `tiltEscapeFun` is measurable: `1 / (1 + m.toReal)` is built from
measurable pieces. -/
theorem setup_hfMeas : Measurable (fun m : Mass => tiltEscapeFun m) := by
  unfold tiltEscapeFun
  -- Step 1: `m ↦ 1 + m.toReal` is measurable (constant plus `toReal`).
  have h1 : Measurable (fun m : Mass => (1 : ℝ) + m.toReal) :=
    measurable_const.add ENNReal.measurable_toReal
  -- Step 2: `m ↦ 1` is measurable (constant).
  have h2 : Measurable (fun _ : Mass => (1 : ℝ)) := measurable_const
  -- Step 3: the ratio of two measurable functions is measurable.
  exact h2.div h1

/-- `tiltEscapeFun` is nonnegative: a ratio of nonnegatives. -/
theorem setup_hfNonneg : ∀ m : Mass, 0 ≤ tiltEscapeFun m := by
  intro m
  unfold tiltEscapeFun
  -- Step 1: the denominator `1 + m.toReal` is nonnegative.
  have hden : (0 : ℝ) ≤ 1 + m.toReal := by
    have h : (0 : ℝ) ≤ m.toReal := ENNReal.toReal_nonneg
    linarith
  -- Step 2: `1 / (nonneg)` is nonnegative.
  exact div_nonneg zero_le_one hden

/-- `tiltEscapeFun` is strictly positive: the numerator is `1` and the
denominator `1 + m.toReal` is strictly positive. -/
theorem setup_hfPos : ∀ m : Mass, 0 < tiltEscapeFun m := by
  intro m
  unfold tiltEscapeFun
  -- Step 1: the denominator `1 + m.toReal` is strictly positive.
  have hden : (0 : ℝ) < 1 + m.toReal := by
    have h : (0 : ℝ) ≤ m.toReal := ENNReal.toReal_nonneg
    linarith
  -- Step 2: `1 / (positive)` is positive.
  exact div_pos zero_lt_one hden

/-- `tiltEscapeFun` is at most `1`: the denominator `1 + m.toReal` is at
least the numerator `1`. -/
theorem setup_hfLeOne : ∀ m : Mass, tiltEscapeFun m ≤ 1 := by
  intro m
  unfold tiltEscapeFun
  -- Step 1: the denominator is positive, so `div_le_one` applies.
  have hden : (0 : ℝ) < 1 + m.toReal := by
    have h : (0 : ℝ) ≤ m.toReal := ENNReal.toReal_nonneg
    linarith
  -- Step 2: `1 / (1 + m.toReal) ≤ 1` iff `1 ≤ 1 + m.toReal`.
  rw [div_le_one hden]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- `tiltEscapeFun` is antitone away from `⊤`: larger mass means a larger
denominator `1 + m.toReal`, hence a smaller reciprocal. The `z ≠ ⊤`
hypothesis is what makes `toReal` monotone here. -/
theorem setup_hfAnti : ∀ {y z : Mass}, y ≤ z → z ≠ ⊤ → tiltEscapeFun z ≤ tiltEscapeFun y := by
  intro y z hyz hz
  unfold tiltEscapeFun
  -- Step 1: `toReal` is monotone on the finite part.
  have hle : y.toReal ≤ z.toReal := ENNReal.toReal_mono hz hyz
  -- Step 2: the denominator at `y` is positive.
  have hpos : (0 : ℝ) < 1 + y.toReal := by
    have h : (0 : ℝ) ≤ y.toReal := ENNReal.toReal_nonneg
    linarith
  -- Step 3: `1 / b ≤ 1 / a` when `0 < a ≤ b`.
  apply one_div_le_one_div_of_le hpos
  linarith

/-!
## `setup_hFIN`: tilted a.e.-finiteness

For `t > 0`, the tilted law gives mass `0` to `{Y_t = ⊤}`. The proof is
a density computation: the explosion set is measurable in the tilted
filtration (it is a coordinate set, via `hcoord`), so the conditioning
clause writes its tilted mass as an integral of the density over that set
under the original law; but the set is null under the original law by
conservativeness (`hCons`), so the integral over it is zero.
-/

/-- Tilted a.e.-finiteness: for `t > 0`, `C.tilted {Y_t = ⊤} = 0`. -/
theorem setup_hFIN :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ)
        (hB : HasBranching Y) (hM : HasPathMarkov Y) (hCad : HasCadlagPaths Y)
        (hCons : ConservativePopulation Y) (hT : HasIdentifiedMechanism Y T)
        (hSlope : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hrho : 0 ≤ rho)
        (hk : T.killing = 0)
        (hDeriv : Tendsto
          (fun θ : Time =>
            deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
          atTop atTop)
        (hTail : ∃ a : Time, 0 < a ∧
          (∫⁻ s in Set.Ici (a : ℝ),
            (if 0 < Mechanism.psi T (Real.toNNReal s) then
              ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
             else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤)
        (hρ0 : rho = 0) (x : Time) (hx : 0 < x)
        (C : Conditioning.CandidateLaw Ω)
        (hCnd : IsPopulationConditioning Y rho x C)
        (hcoord : ∀ (u : Time) (B : Set Mass), MeasurableSet B →
          MeasurableSet[naturalPast Y u] {ω | Y.process u ω ∈ B})
        (t : Time), 0 < t → C.tilted {ω | Y.process t ω = ⊤} = 0 := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hcoord t ht
  -- The original law is a probability measure (needed for `measure_univ`
  -- and for `measure_ne_top` below).
  haveI hLawProb : IsProbabilityMeasure (Y.law x) := Y.probability x
  -- Step 1: the explosion set is measurable in the tilted filtration:
  -- the filtration at `t` is the natural past, and the set is a coordinate set.
  have hmeas : MeasurableSet[C.filtration t] {ω | Y.process t ω = ⊤} := by
    rw [hCnd.2.1 t]
    exact hcoord t {⊤} (measurableSet_singleton ⊤)
  -- Step 2: the conditioning clause writes the tilted mass as a density
  -- integral over the explosion set under the original law.
  have h := hCnd.2.2 t {ω | Y.process t ω = ⊤} ht hmeas
  rw [h]
  -- Step 3: the explosion set is null under the original law, by
  -- conservativeness: the complement `{Y_t ≠ ⊤}` has full measure `1`.
  have hnull : Y.law x {ω | Y.process t ω = ⊤} = 0 := by
    -- Step 3a: the finiteness set `{Y_t ≠ ⊤}` is measurable (preimage of `{⊤}ᶜ`).
    have hmeas0 : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
      Y.measurable_coordinate t ((measurableSet_singleton (⊤ : Mass)).compl)
    -- Step 3b: conservativeness says the finiteness set has measure `1`.
    have h1 : Y.law x {ω | Y.process t ω ≠ ⊤} = 1 := hCons x t
    -- Step 3c: the explosion set is the complement of the finiteness set.
    have hcompl : {ω | Y.process t ω = ⊤} = {ω | Y.process t ω ≠ ⊤}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq]
      exact not_not.symm
    -- Step 3d: the complement has measure `1 - 1 = 0`.
    have h2 : Y.law x {ω | Y.process t ω ≠ ⊤}ᶜ
        = Y.law x Set.univ - Y.law x {ω | Y.process t ω ≠ ⊤} :=
      measure_compl hmeas0 (measure_ne_top _ _)
    rw [hcompl, h2, h1, measure_univ]
    simp
  -- Step 4: a lintegral over a null set is zero.
  exact setLIntegral_measure_zero _ _ hnull

/-! ### Worker m0 (`toolkit/m0.lean`) -/

/-- Continuity of measure from above, proved explicitly in this file.

The argument is unfolded into its two constituent steps rather than cited
as a black box:
1. the measure of a decreasing intersection is the infimum of the measures
   (`Antitone.measure_iInter`), with the antitone / null-measurable / finite
   hypotheses discharged explicitly;
2. an antitone sequence in `ℝ≥0∞` tends to its infimum (`tendsto_atTop_iInf`).
-/
theorem measure_tendsto_iInter_of_antitone_explicit
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : ℕ → Set Ω) (hSanti : Antitone S)
    (hSmeas : ∀ n, MeasurableSet (S n)) :
    Tendsto (fun n => μ (S n)) atTop (nhds (μ (⋂ n, S n))) := by
  -- Step 0: the measures themselves form an antitone sequence in `ℝ≥0∞`,
  -- by monotonicity of measure applied to the antitone family.
  have hmuAnti : Antitone (fun n => μ (S n)) := by
    intro i j hij
    exact measure_mono (hSanti hij)
  -- Step 0': every `S n` is null-measurable, and `S 0` has finite measure
  -- (the measure is finite, so `measure_ne_top` applies at every set).
  have hSnull : ∀ n, NullMeasurableSet (S n) μ :=
    fun n => (hSmeas n).nullMeasurableSet
  have hSfin : ∃ n, μ (S n) ≠ ⊤ :=
    ⟨0, measure_ne_top μ _⟩
  -- Step 1: the measure of the intersection is the infimum of the measures.
  have hInf : μ (⋂ n, S n) = ⨅ n, μ (S n) :=
    hSanti.measure_iInter hSnull hSfin
  -- Step 2: rewrite the goal with Step 1 and apply infimum convergence.
  rw [hInf]
  exact tendsto_atTop_iInf hmuAnti

/-- Marginal escape M0: the tilted mass of `{Y.process t ≤ b}` tends to `0`
as `t → ∞`, for every threshold `b`.

Context binders are the full F20 context (in order); `hcoord` and `hAmb`
are explicit hypothesis arguments (Worker E's setup lemmas); the L1 and L2
donors are cited. `hRC` is bound but not needed for this lemma.
-/
theorem m0_hmarg :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
      HasBranching Y →
      HasPathMarkov Y →
      HasCadlagPaths Y →
      ConservativePopulation Y →
      HasIdentifiedMechanism Y T →
      HasRightSlope (Mechanism.psi T) (rho : EReal) →
      0 ≤ rho →
      T.killing = 0 →
      Tendsto (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ)) atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      rho = 0 →
      ∀ (x : Time), 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω),
      Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
      (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      ∀ (hcoord : ∀ (u : Time) (B : Set Mass), MeasurableSet B →
          MeasurableSet[naturalPast Y u] {ω | Y.process u ω ∈ B})
        (hAmb : ∀ {u : Time} {E : Set Ω}, MeasurableSet[naturalPast Y u] E →
          MeasurableSet E),
      ∀ b : Time,
      Tendsto (fun t : Time => C.tilted {ω | Y.process t ω ≤ (b : Mass)})
        atTop (nhds 0) := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hcoord hAmb b
  -- hCt: the tilted law is a probability measure (density integrates to one).
  -- Proved in-file from the two density donors, so this file is standalone:
  -- the first moment gives integrability of the density's building blocks
  -- and its mean, and Round9 says the density integrates to one.
  haveI hCt : IsProbabilityMeasure C.tilted := by
    constructor
    -- Step 1: the first-moment donor at time 1, with `rho = 0` substituted.
    have hInt0 := (Kyprianou.Ch10.Grey.actual_population_first_moment
      Y T hT hk rho hSlope hrho x 1 hx).1
    have hMean := (Kyprianou.Ch10.Grey.actual_population_first_moment
      Y T hT hk rho hSlope hrho x 1 hx).2
    rw [hρ0] at hMean
    simp at hMean
    -- Step 2: scale the integrable function by `exp (rho * 1)` and divide by `x`.
    have hInt : Integrable
        (fun ω => Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ))
        (Y.law x) :=
      (hInt0.const_mul (Real.exp (rho * (1 : ℝ)))).div_const (x : ℝ)
    -- Step 3: the scaled mean equals `x`.
    have hMean2 : (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal ∂ Y.law x)
        = (x : ℝ) := by
      rw [hρ0]
      simp only [zero_mul, Real.exp_zero, one_mul]
      exact hMean
    -- Step 4: Round9 — the population density integrates to one.
    have h1 : (∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x) = 1 :=
      Kyprianou.Ch10.Round9.population_density_integrates_to_one Y rho x 1 hx hInt hMean2
    -- Step 5: the conditioning clause at time 1 on the whole space.
    have h2 := hCnd.2.2 1 Set.univ one_pos MeasurableSet.univ
    rw [setLIntegral_univ] at h2
    rw [h2, h1]
  -- Marginal escape: prove the two `tendsto_order` halves.
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- No negative threshold can be approached from below by a nonnegative
    -- quantity: `a < 0` contradicts `0 ≤ a` via `zero_le`.
    exfalso
    exact (not_lt_of_ge (show (0 : Mass) ≤ a from zero_le)) ha
  · -- The positive half: the real work. Fix `0 < a` and show the tilted
    -- mass of `{Y.process t ≤ b}` is eventually `< a`.
    -- hzero: the tilted law gives no mass to `{Y.process 1 = 0}`.
    -- The density `populationDensity Y rho x 1 ω` is
    -- `ofReal (exp (rho * 1) * (Y.process 1 ω).toReal / x)`, which is `0`
    -- when `Y.process 1 ω = 0`; the conditioning clause turns the tilted
    -- mass into the lintegral of the density over that set, and the
    -- lintegral of `0` is `0`.
    have hzero : C.tilted {ω | Y.process 1 ω = 0} = 0 := by
      -- Step 1: the zero set is measurable in the time-1 filtration.
      -- Rewrite the filtration as the natural past, then use `hcoord`.
      have hmeas : MeasurableSet[C.filtration 1] {ω | Y.process 1 ω = 0} := by
        rw [hCnd.2.1 1]
        exact hcoord 1 {0} (measurableSet_singleton 0)
      -- Step 2: the conditioning clause rewrites the tilted mass as a lintegral
      -- of the density against the original law.
      have hcond := hCnd.2.2 1 {ω | Y.process 1 ω = 0} one_pos hmeas
      rw [hcond]
      -- Step 3: on the zero set the density is identically zero.
      have hdens0 : (∫⁻ ω in {ω | Y.process 1 ω = 0},
            populationDensity Y rho x 1 ω ∂ Y.law x)
          = ∫⁻ _ω in {ω | Y.process 1 ω = 0}, (0 : Mass) ∂ Y.law x := by
        apply setLIntegral_congr_fun
          (Y.measurable_coordinate 1 (measurableSet_singleton 0))
        intro ω hω
        -- `hω` says `ω` is in the preimage of `{0}`, i.e. `Y.process 1 ω = 0`;
        -- so the density's `toReal` factor is `0`, the whole real factor is
        -- `0`, and `ofReal 0 = 0`.
        have hY : Y.process 1 ω = 0 := hω
        simp only [populationDensity, hY]
        simp
      -- Step 4: the lintegral of the zero function is zero.
      rw [hdens0, setLIntegral_const, zero_mul]
    -- hsmall: the tilted mass of `{Y.process 1 < δ}` can be made `< a / 2`
    -- for some positive `δ`. The sets `S n = {Y.process 1 < 1/(n+1)}` are
    -- antitone, measurable, and decrease to `{Y.process 1 = 0}`, which is
    -- null by `hzero`; continuity from above (proved explicitly above) then
    -- gives the claim.
    have hsmall : ∃ δ : Time, 0 < δ ∧
        C.tilted {ω | Y.process 1 ω < (δ : Mass)} < a / 2 := by
      -- The approximating antitone family.
      set S : ℕ → Set Ω :=
        fun n => {ω | Y.process 1 ω < (((n + 1 : ℝ≥0)⁻¹ : Time) : Mass)} with hS
      -- Step 1: `S` is antitone — a larger `n` means a smaller threshold
      -- `1/(n+1)`, hence a smaller set.
      have hSanti : Antitone S := by
        intro i j hij ω hω
        simp only [hS, Set.mem_ofPred_eq] at hω ⊢
        -- `hω : Y.process 1 ω < ((j+1)⁻¹ : Mass)`; the threshold only shrinks
        -- when `n` grows, so `Y.process 1 ω` is also below the `i`-threshold.
        have hle_ij : ((i : ℝ≥0) + 1) ≤ ((j : ℝ≥0) + 1) := by
          exact_mod_cast Nat.add_le_add_right hij 1
        have hle_inv : (((j + 1 : ℝ≥0)⁻¹ : Time) : Mass)
            ≤ (((i + 1 : ℝ≥0)⁻¹ : Time) : Mass) := by
          apply ENNReal.coe_le_coe.mpr
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hle_ij
        exact lt_of_lt_of_le hω hle_inv
      -- Step 2: every `S n` is measurable — a coordinate preimage of `Iio`.
      have hSmeas : ∀ n, MeasurableSet (S n) := by
        intro n
        simp only [hS]
        exact Y.measurable_coordinate 1 measurableSet_Iio
      -- Step 3: the intersection is contained in the zero set.
      -- If `Y.process 1 ω < 1/(n+1)` for every `n`, the value must be `0`:
      -- it cannot be `⊤` (already `S 0` forces it below `1`), and it cannot
      -- be a positive real (some `1/(n+1)` lies below it, by Archimedeanity).
      have hSsub : ⋂ n, S n ⊆ {ω | Y.process 1 ω = 0} := by
        intro ω hω
        by_contra hne
        -- `hne : Y.process 1 ω ≠ 0`. First, the value cannot be `⊤` either:
        -- membership in `S 0` forces `Y.process 1 ω < 1`.
        have hYT : Y.process 1 ω ≠ ⊤ := by
          intro hT
          have h0 := Set.mem_iInter.mp hω 0
          simp only [hS, Set.mem_ofPred_eq] at h0
          rw [hT] at h0
          -- `h0 : ⊤ < ((0+1)⁻¹ : Mass)`; but `⊤` is above everything.
          exact absurd (lt_of_lt_of_le h0 le_top) (lt_irrefl _)
        -- So `Y.process 1 ω` is a positive finite real.
        have hpos : 0 < (Y.process 1 ω).toReal := ENNReal.toReal_pos hne hYT
        -- Choose `n` with `1/(n+1)` strictly below that positive real.
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        -- But membership in `S n` says the real is below `1/(n+1)`.
        have hlt := Set.mem_iInter.mp hω n
        simp only [hS, Set.mem_ofPred_eq] at hlt
        have hltR : (Y.process 1 ω).toReal < 1 / (n + 1 : ℝ) := by
          have h2 := (ENNReal.toReal_lt_toReal hYT ENNReal.coe_ne_top).mpr hlt
          have h3 : ((((n + 1 : ℝ≥0)⁻¹ : Time) : Mass)).toReal = 1 / (n + 1 : ℝ) := by
            rw [ENNReal.coe_toReal, NNReal.coe_inv]
            push_cast
            rw [one_div]
          rwa [h3] at h2
        -- `1/(n+1) < real < 1/(n+1)`: contradiction.
        exact absurd (lt_trans hn hltR) (lt_irrefl _)
      -- Step 4: continuity from above (the explicit lemma) applied to `S`,
      -- with the null intersection from Step 3 and `hzero`.
      have hlim := measure_tendsto_iInter_of_antitone_explicit C.tilted S hSanti hSmeas
      have h0 : C.tilted (⋂ n, S n) = 0 := measure_mono_null hSsub hzero
      rw [h0] at hlim
      -- Step 5: read off the threshold — some `S N` already has mass `< a / 2`.
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((tendsto_order.1 hlim).2 (a / 2) (ENNReal.half_pos (ne_of_gt ha)))
      exact ⟨((N + 1 : ℝ≥0)⁻¹ : Time), by positivity, hN N le_rfl⟩
    obtain ⟨δ, hδpos, hδsmall⟩ := hsmall
    -- L2: the uniform escape bound. For every starting mass `y ≥ δ` (finite),
    -- the size-biased transition mass of `Iic b` tends to `0` uniformly in `y`.
    have hL2 := Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_uniform_escape
      Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail
      hρ0 b δ hδpos
    -- Read off the horizon: beyond `N`, the sup over `y ≥ δ` is `< a / 2`.
    have hL2ev : ∀ᶠ t in atTop,
        (⨆ (y : Mass) (_ : (δ : Mass) ≤ y) (_ : y ≠ ⊤),
          Kyprianou.Ch10.sizeBiasedTransition Y t y (Set.Iic (b : Mass))) < a / 2 :=
      (tendsto_order.1 hL2).2 (a / 2) (ENNReal.half_pos (ne_of_gt ha))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hL2ev
    -- It remains to show the bound for every `t ≥ 1 + N`.
    filter_upwards [eventually_ge_atTop (1 + N)] with t ht
    -- `t ≥ 1`, so `t = 1 + (t - 1)` splits the horizon at time 1:
    -- condition at time 1, then run the kernel for the remaining `t - 1`.
    have ht1 : (1 : Time) ≤ t := by
      have h1N : (1 : Time) ≤ 1 + N :=
        le_add_of_nonneg_right (by positivity)
      exact le_trans h1N ht
    have hsplit : t = 1 + (t - 1) := by
      rw [add_tsub_cancel_of_le ht1]
    -- The conditioning event at time 1, measurable in the natural past
    -- (via `hcoord`) and hence in the ambient σ-algebra (via `hAmb`).
    have hA : MeasurableSet[naturalPast Y 1] {ω | (δ : Mass) ≤ Y.process 1 ω} :=
      hcoord 1 (Set.Ici (δ : Mass)) measurableSet_Ici
    have hAamb : MeasurableSet {ω | (δ : Mass) ≤ Y.process 1 ω} := hAmb hA
    -- L1: the Markov step at time 1, run for the remaining `t - 1`.
    -- The conclusion is the tilted mass of the late escape on the
    -- conditioning event, as the lintegral of the tilted transition kernel.
    have hL1 := Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_markov_repaired
      Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd
      1 (t - 1) {ω | (δ : Mass) ≤ Y.process 1 ω} hA (Set.Iic (b : Mass)) measurableSet_Iic
    -- Rewrite `1 + (t - 1)` back to `t` in the late-escape set. (Note the
    -- direction: `hsplit : t = 1 + (t - 1)`, so `← hsplit` folds the sum.)
    rw [← hsplit] at hL1
    -- The remaining horizon `t - 1` is beyond the L2 horizon `N`.
    have hNle : (N : Time) ≤ t - 1 := by
      have h1N : (1 : Time) + (N : Time) ≤ t := ht
      have h2 : ((N : Time) : ℝ) ≤ ((t - 1 : Time) : ℝ) := by
        rw [NNReal.coe_sub ht1]
        have h3 : (((1 : Time) + (N : Time) : Time) : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast h1N
        push_cast at h3 ⊢
        linarith
      exact_mod_cast h2
    -- hQTle: on the conditioning event, the tilted transition mass of `Iic b`
    -- after `t - 1` is at most `a / 2`. This is the L2 bound, applied through
    -- the pointwise sup: `tiltedTransition` agrees with `sizeBiasedTransition`
    -- (the two kernels are defined by the identical formula), and the latter
    -- is below the L2 supremum at the observed starting mass.
    have hQTle : ∀ ω : Ω, (δ : Mass) ≤ Y.process 1 ω →
        Kyprianou.Ch10.tiltedTransition Y (t - 1) (Y.process 1 ω) (Set.Iic (b : Mass))
          ≤ a / 2 := by
      intro ω hω
      by_cases hT : Y.process 1 ω = ⊤
      · -- The `⊤` case: the tilted kernel is `dirac ⊤`, which gives `Iic b`
        -- mass `0` since `(b : Mass) < ⊤`.
        rw [hT]
        -- `⊤` is not in `Iic b`, so the Dirac mass there is `0`.
        have hnotmem : (⊤ : Mass) ∉ Set.Iic (b : Mass) := by
          rw [Set.mem_Iic]
          exact not_le_of_gt ENNReal.coe_lt_top
        have htop : Kyprianou.Ch10.tiltedTransition Y (t - 1) (⊤ : Mass)
            (Set.Iic (b : Mass)) = 0 := by
          -- Unfold the kernel: the `y = 0` branch is off (`⊤ ≠ 0`), the
          -- `y = ⊤` branch is on, leaving `dirac ⊤ (Iic b)`.
          unfold Kyprianou.Ch10.tiltedTransition
          rw [if_neg (by simp : (⊤ : Mass) ≠ 0), if_pos rfl,
            MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem hnotmem]
        rw [htop]
        exact zero_le
      · -- The finite case: bound the kernel by the L2 supremum, one
        -- `le_iSup` step at a time, with the sup-function given explicitly
        -- at each step (the chained `le_iSup _ _` form does not elaborate:
        -- the expected type does not propagate through `.trans`).
        -- First the sup over `y ≠ ⊤`, then over `y ≥ δ`, then over all `y`.
        have hsup : Kyprianou.Ch10.sizeBiasedTransition Y (t - 1) (Y.process 1 ω)
            (Set.Iic (b : Mass))
            ≤ ⨆ (y : Mass) (_ : (δ : Mass) ≤ y) (_ : y ≠ ⊤),
                Kyprianou.Ch10.sizeBiasedTransition Y (t - 1) y (Set.Iic (b : Mass)) := by
          refine (le_iSup (fun _ : Y.process 1 ω ≠ ⊤ =>
            Kyprianou.Ch10.sizeBiasedTransition Y (t - 1) (Y.process 1 ω)
              (Set.Iic (b : Mass))) hT).trans ?_
          refine (le_iSup (fun _ : (δ : Mass) ≤ Y.process 1 ω =>
            ⨆ (_ : Y.process 1 ω ≠ ⊤),
              Kyprianou.Ch10.sizeBiasedTransition Y (t - 1) (Y.process 1 ω)
                (Set.Iic (b : Mass))) hω).trans ?_
          exact le_iSup (fun y : Mass => ⨆ (_ : (δ : Mass) ≤ y) (_ : y ≠ ⊤),
            Kyprianou.Ch10.sizeBiasedTransition Y (t - 1) y (Set.Iic (b : Mass)))
            (Y.process 1 ω)
        -- The L2 bound at the remaining horizon `t - 1 ≥ N`.
        have hsup2 := hN (t - 1) hNle
        -- `tiltedTransition` and `sizeBiasedTransition` are the same kernel
        -- (identical defining formula), so the goal is the `sizeBiased` bound.
        show Kyprianou.Ch10.sizeBiasedTransition Y (t - 1) (Y.process 1 ω)
            (Set.Iic (b : Mass)) ≤ a / 2
        exact (lt_of_le_of_lt hsup hsup2).le
    -- hL1b: the Markov step bounds the tilted mass of the late escape on the
    -- conditioning event by `a / 2`: integrate the pointwise `hQTle` bound
    -- against the tilted law and use that the tilted law is a probability.
    have hL1b : C.tilted ({ω | (δ : Mass) ≤ Y.process 1 ω}
        ∩ {ω | Y.process t ω ∈ Set.Iic (b : Mass)}) ≤ a / 2 := by
      rw [hL1]
      -- Step 1: the pointwise kernel bound integrates to the constant lintegral.
      have hstep1 : (∫⁻ ω in {ω | (δ : Mass) ≤ Y.process 1 ω},
            Kyprianou.Ch10.tiltedTransition Y (t - 1) (Y.process 1 ω)
              (Set.Iic (b : Mass)) ∂ C.tilted)
          ≤ ∫⁻ _ω in {ω | (δ : Mass) ≤ Y.process 1 ω}, (a / 2 : Mass) ∂ C.tilted :=
        setLIntegral_mono' hAamb (fun ω hω => hQTle ω hω)
      -- Step 2: the constant lintegral is `(a/2) * μ(A)`.
      have hstep2 : (∫⁻ _ω in {ω | (δ : Mass) ≤ Y.process 1 ω}, (a / 2 : Mass) ∂ C.tilted)
          = (a / 2) * C.tilted {ω | (δ : Mass) ≤ Y.process 1 ω} :=
        setLIntegral_const _ _
      -- Step 3: `μ(A) ≤ 1` since the tilted law is a probability.
      have hstep3 : C.tilted {ω | (δ : Mass) ≤ Y.process 1 ω} ≤ 1 := by
        calc C.tilted {ω | (δ : Mass) ≤ Y.process 1 ω} ≤ C.tilted Set.univ :=
              measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      -- Assemble: `(a/2) * μ(A) ≤ (a/2) * 1 = a/2`.
      calc (∫⁻ ω in {ω | (δ : Mass) ≤ Y.process 1 ω},
              Kyprianou.Ch10.tiltedTransition Y (t - 1) (Y.process 1 ω)
                (Set.Iic (b : Mass)) ∂ C.tilted)
          ≤ ∫⁻ _ω in {ω | (δ : Mass) ≤ Y.process 1 ω}, (a / 2 : Mass) ∂ C.tilted :=
            hstep1
        _ = (a / 2) * C.tilted {ω | (δ : Mass) ≤ Y.process 1 ω} := hstep2
        _ ≤ (a / 2) * 1 :=
            mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = a / 2 := mul_one _
    -- hsplit2: split `{Y.process t ≤ b}` by whether `Y.process 1 < δ`.
    -- On the first piece the mass is `< a / 2` by `hδsmall`; on the second
    -- piece the mass is `≤ a / 2` by `hL1b` (the union bound below).
    have hsplit2 : C.tilted {ω | Y.process t ω ≤ (b : Mass)}
        ≤ C.tilted {ω | Y.process 1 ω < (δ : Mass)}
          + C.tilted ({ω | (δ : Mass) ≤ Y.process 1 ω}
            ∩ {ω | Y.process t ω ∈ Set.Iic (b : Mass)}) := by
      -- Step 1: the target set is covered by the two pieces — every `ω`
      -- either has `Y.process 1 ω < δ` or `δ ≤ Y.process 1 ω` (and then the
      -- late escape is in the intersection).
      have hsub : {ω | Y.process t ω ≤ (b : Mass)}
          ⊆ {ω | Y.process 1 ω < (δ : Mass)}
            ∪ ({ω | (δ : Mass) ≤ Y.process 1 ω}
              ∩ {ω | Y.process t ω ∈ Set.Iic (b : Mass)}) := by
        intro ω hω
        by_cases hδ : Y.process 1 ω < (δ : Mass)
        · exact Or.inl hδ
        · exact Or.inr ⟨le_of_not_gt hδ, hω⟩
      -- Step 2: monotonicity, then the union bound.
      exact le_trans (measure_mono hsub) (measure_union_le _ _)
    -- Final assembly. If `a = ⊤`, the bound is just the probability bound
    -- (`μ ≤ 1 < ⊤`); the `a/2 + a/2` split needs `a` finite, since
    -- addition on `ℝ≥0∞` is not strictly monotone at `⊤`
    -- (`AddRightStrictMono ℝ≥0∞` does not exist, so the draft's
    -- `add_lt_add_of_lt_of_le` cannot apply there).
    by_cases haT : a = ⊤
    · subst haT
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [measure_univ]; exact ENNReal.one_lt_top)
    · have ha2 : (a / 2 : Mass) ≠ ⊤ := ENNReal.div_ne_top haT (by norm_num)
      calc C.tilted {ω | Y.process t ω ≤ (b : Mass)}
          ≤ C.tilted {ω | Y.process 1 ω < (δ : Mass)} + a / 2 :=
            le_trans hsplit2 (add_le_add le_rfl hL1b)
        _ < a / 2 + a / 2 := ENNReal.add_lt_add_of_lt_of_le ha2 hδsmall le_rfl
        _ = a := ENNReal.add_halves a

/-! ### Worker ef (`toolkit/ef.lean`) -/

theorem ef_hEf (Ω : Type) (m : MeasurableSpace Ω) :
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
    HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
    ConservativePopulation Y → HasIdentifiedMechanism Y T →
    HasRightSlope (Mechanism.psi T) (rho : EReal) →
    0 ≤ rho → T.killing = 0 →
    Tendsto (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ)) atTop atTop →
    (∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    rho = 0 →
    ∀ x : Time, 0 < x →
    ∀ C : Conditioning.CandidateLaw Ω,
    Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
    (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
      Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
    ∀ (hmarg : ∀ b : Time,
        Tendsto (fun t : Time => C.tilted {ω | Y.process t ω ≤ (b : Mass)}) atTop (nhds 0))
      (hFIN : ∀ t : Time, 0 < t → C.tilted {ω | Y.process t ω = ⊤} = 0)
      (hf_le_one : ∀ m : Mass, tiltEscapeFun m ≤ 1)
      (hf_anti : ∀ {y z : Mass}, y ≤ z → z ≠ ⊤ → tiltEscapeFun z ≤ tiltEscapeFun y),
    Tendsto (fun t : Time => ∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω))
      ∂ C.tilted) atTop (nhds 0) := by
  -- NOTE: `(Ω : Type) (m : MeasurableSpace Ω)` are signature binders, already
  -- in scope — do NOT `intro Ω m` (that shifts every name by two, see
  -- LEARNINGS.md). The `letI` is auto-introduced as an inaccessible instance.
  intro Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hmarg hFIN hf_le_one hf_anti
  -- The tilted law is a probability measure (first moment + density integrates
  -- to one). Needed for `measure_univ = 1` in the `a = ⊤` case and in the
  -- complement bound below.
  haveI hCt : IsProbabilityMeasure C.tilted := by
    constructor
    -- First moment at `t = 1`: `E[Y_1] = x * exp(-rho)`.
    have hInt0 := (Kyprianou.Ch10.Grey.actual_population_first_moment
      Y T hT hk rho hSlope hrho x 1 hx).1
    have hMean := (Kyprianou.Ch10.Grey.actual_population_first_moment
      Y T hT hk rho hSlope hrho x 1 hx).2
    -- At `rho = 0` the mean is exactly `x`.
    rw [hρ0] at hMean
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hMean
    -- The density's Bochner integrand is integrable (a scaled first moment).
    have hInt : Integrable
        (fun ω => Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ))
        (Y.law x) :=
      (hInt0.const_mul (Real.exp (rho * (1 : ℝ)))).div_const (x : ℝ)
    -- Its mean is `x`.
    have hMean2 : (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal ∂ Y.law x)
        = (x : ℝ) := by
      rw [hρ0]
      simp only [zero_mul, Real.exp_zero, one_mul]
      exact hMean
    -- Hence the density integrates to one under the original law.
    have h1 : (∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x) = 1 :=
      Kyprianou.Ch10.Round9.population_density_integrates_to_one Y rho x 1 hx hInt hMean2
    -- And the tilted law of the whole space is exactly that integral.
    have h2 := hCnd.2.2 1 Set.univ one_pos MeasurableSet.univ
    rw [setLIntegral_univ] at h2
    rw [h2, h1]
  -- The goal is a limit in `ℝ≥0∞`; use the order characterisation.
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- No `ℝ≥0∞` number is below `0`.
    exfalso
    exact (not_lt_of_ge zero_le) ha
  · -- The substantive direction: for every `0 < a`, eventually `E[f(Y_t)] < a`.
    by_cases haT : a = ⊤
    · -- Case `a = ⊤`: the integral is at most `1`, hence `< ⊤`.
      subst haT
      filter_upwards with t
      calc (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
          ≤ ∫⁻ _ω, (1 : Mass) ∂ C.tilted := by
            apply lintegral_mono_ae
            filter_upwards with ω
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hf_le_one _)
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top
    · -- Case `a ≠ ⊤`: choose `n` with `ofReal (1 / (n + 1)) < a / 2`.
      -- Halving preserves positivity in `ℝ≥0∞` (used at both `a / 2` sites below).
      -- `positivity` failed at the second site, so use the Mathlib idiom directly.
      have ha2 : (0 : Mass) < a / 2 := ENNReal.div_pos (ne_of_gt ha) ENNReal.ofNat_ne_top
      have hlim0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ)))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
        -- `simpa` rewrote `1 / (↑n + 1)` to `(↑n + 1)⁻¹` on both sides but left
        -- the `Function.comp` in `h2` unfolded; unfold the comp and `ofReal 0`
        -- and nothing else.
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using h2
      obtain ⟨n, hn0⟩ := eventually_atTop.1
        ((tendsto_order.1 hlim0).2 (a / 2) ha2)
      have hn : ENNReal.ofReal (1 / (n + 1 : ℝ)) < a / 2 := hn0 n le_rfl
      -- The cutoff `B = n + 1` (as a time).
      set B : Time := (n : Time) + 1 with hBdef
      -- `((↑n + 1 : ℝ≥0) : ℝ≥0∞).toReal = ↑n + 1`: push `toReal` through the casts
      -- one layer at a time (the bare `simp` here did not close the goal).
      have hBtoReal : ((B : Mass)).toReal = (n : ℝ) + 1 := by
        rw [hBdef]
        simp only [ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]
      -- The escape function at the cutoff is already `< a / 2`.
      have hfb : ENNReal.ofReal (tiltEscapeFun (B : Mass)) < a / 2 := by
        apply lt_of_le_of_lt _ hn
        apply ENNReal.ofReal_le_ofReal
        show 1 / (1 + (B : Mass).toReal) ≤ 1 / (n + 1 : ℝ)
        rw [hBtoReal]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      -- The marginal escape gives `μ{Y_t ≤ B} < a / 2` eventually.
      have hm := (tendsto_order.1 (hmarg B)).2 (a / 2) ha2
      obtain ⟨T, hT⟩ := eventually_atTop.1 hm
      filter_upwards [eventually_ge_atTop (max T 1)] with t ht
      -- From now on `t ≥ max T 1`, so `t > 0` and `μ{Y_t ≤ B} < a / 2`.
      have htpos : (0 : Time) < t :=
        lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
      have hmu : C.tilted {ω | Y.process t ω ≤ (B : Mass)} < a / 2 :=
        hT t (le_trans (le_max_left _ _) ht)
      have hmeas : MeasurableSet {ω | Y.process t ω ≤ (B : Mass)} :=
        Y.measurable_coordinate t measurableSet_Iic
      -- A.e. finiteness at time `t`: the ⊤-atom is null.
      have hae : ∀ᵐ ω ∂ C.tilted, Y.process t ω ≠ ⊤ := by
        rw [ae_iff]
        have hset : {ω | ¬ Y.process t ω ≠ ⊤} = {ω | Y.process t ω = ⊤} := by
          ext ω
          simp
        rw [hset]
        exact hFIN t htpos
      -- The two-piece split, proved as an explicit step via `lintegral_add_compl`.
      have hsplit : (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
          ≤ C.tilted {ω | Y.process t ω ≤ (B : Mass)}
            + ENNReal.ofReal (tiltEscapeFun (B : Mass)) := by
        calc (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
            = (∫⁻ ω in {ω | Y.process t ω ≤ (B : Mass)},
                  ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
              + (∫⁻ ω in {ω | Y.process t ω ≤ (B : Mass)}ᶜ,
                  ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted) := by
              rw [lintegral_add_compl _ hmeas]
          _ ≤ C.tilted {ω | Y.process t ω ≤ (B : Mass)}
              + ENNReal.ofReal (tiltEscapeFun (B : Mass)) := by
              apply add_le_add
              · -- First piece: on `{Y_t ≤ B}` the integrand is at most `1`.
                calc (∫⁻ ω in {ω | Y.process t ω ≤ (B : Mass)},
                        ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
                    ≤ ∫⁻ _ω in {ω | Y.process t ω ≤ (B : Mass)},
                        (1 : Mass) ∂ C.tilted := by
                      apply setLIntegral_mono' hmeas
                      intro ω _
                      rw [← ENNReal.ofReal_one]
                      exact ENNReal.ofReal_le_ofReal (hf_le_one _)
                  _ = C.tilted {ω | Y.process t ω ≤ (B : Mass)} := by
                      rw [setLIntegral_const, one_mul]
              · -- Second piece: off `{Y_t ≤ B}` the process exceeds `B`
                -- (a.e., by `hFIN`), so the integrand is at most `f(B)`.
                calc (∫⁻ ω in {ω | Y.process t ω ≤ (B : Mass)}ᶜ,
                        ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
                    ≤ ∫⁻ _ω in {ω | Y.process t ω ≤ (B : Mass)}ᶜ,
                        ENNReal.ofReal (tiltEscapeFun (B : Mass)) ∂ C.tilted := by
                      apply setLIntegral_mono_ae' hmeas.compl
                      filter_upwards [hae] with ω hω hmem
                      exact ENNReal.ofReal_le_ofReal
                        (hf_anti (le_of_lt (not_le.mp hmem)) hω)
                  _ = ENNReal.ofReal (tiltEscapeFun (B : Mass))
                      * C.tilted {ω | Y.process t ω ≤ (B : Mass)}ᶜ :=
                      setLIntegral_const _ _
                  _ ≤ ENNReal.ofReal (tiltEscapeFun (B : Mass)) * 1 := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      calc C.tilted {ω | Y.process t ω ≤ (B : Mass)}ᶜ
                          ≤ C.tilted Set.univ := measure_mono (Set.subset_univ _)
                        _ = 1 := measure_univ
                  _ = ENNReal.ofReal (tiltEscapeFun (B : Mass)) := mul_one _
      -- Assemble: both pieces are `< a / 2`, so the sum is `< a`.
      calc (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
          ≤ C.tilted {ω | Y.process t ω ≤ (B : Mass)}
            + ENNReal.ofReal (tiltEscapeFun (B : Mass)) := hsplit
        _ < a / 2 + a / 2 := WithTop.add_lt_add_of_le_of_lt (measure_lt_top _ _).ne hmu.le hfb
        _ = a := ENNReal.add_halves a

/-- `E[f(Y_N)] → 0` along `ℕ` under the tilted law. Takes the `ℝ≥0∞`-limit
`hEf` and the ENNReal→Bochner conversion `hconv` as explicit hypotheses. -/
theorem ef_hE0 (Ω : Type) (m : MeasurableSpace Ω) :
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
    HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
    ConservativePopulation Y → HasIdentifiedMechanism Y T →
    HasRightSlope (Mechanism.psi T) (rho : EReal) →
    0 ≤ rho → T.killing = 0 →
    Tendsto (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ)) atTop atTop →
    (∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    rho = 0 →
    ∀ x : Time, 0 < x →
    ∀ C : Conditioning.CandidateLaw Ω,
    Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
    (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
      Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
    ∀ (hEf : Tendsto (fun t : Time =>
          ∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted)
          atTop (nhds 0))
      (hconv : ∀ (s : Time) (A : Set Ω), MeasurableSet A →
        (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted)
          = ENNReal.ofReal (∫ ω in A, 1 / (1 + (Y.process s ω).toReal) ∂ C.tilted)),
    Tendsto (fun N : ℕ => ∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
      atTop (nhds 0) := by
  intro Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hEf hconv
  -- Step 1: restrict the `ℝ≥0∞`-limit to integer times.
  have hENN : Tendsto (fun N : ℕ =>
      ∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process (N : Time) ω)) ∂ C.tilted)
      atTop (nhds 0) :=
    hEf.comp tendsto_natCast_atTop_atTop
  -- Step 2: push `ENNReal.toReal` through the limit at `0`.
  -- (`ENNReal.Tendsto.toReal` does not exist in this Mathlib version; use
  -- `ENNReal.tendsto_toReal` at `0` and simplify `(0 : ℝ≥0∞).toReal = 0`.)
  have htoReal : Tendsto (fun N : ℕ =>
      (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process (N : Time) ω)) ∂ C.tilted).toReal)
      atTop (nhds 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hENN
    -- `simpa` alone did not unfold the `Function.comp` in the composed limit.
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h
  -- Step 3: identify each `toReal`-lintegral with the Bochner integral, via `hconv`.
  have hEq : ∀ N : ℕ,
      (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process (N : Time) ω)) ∂ C.tilted).toReal
        = ∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted := by
    intro N
    -- `tiltEscapeFun` unfolded to the form `hconv` is stated in.
    have hfun : ∀ ω : Ω, tiltEscapeFun (Y.process (N : Time) ω)
        = 1 / (1 + (Y.process (N : Time) ω).toReal) := fun _ => rfl
    -- The Bochner integrand is nonnegative, so its `ofReal` inverts by `toReal`.
    have hnn : 0 ≤ ∫ ω, 1 / (1 + (Y.process (N : Time) ω).toReal) ∂ C.tilted :=
      MeasureTheory.integral_nonneg (fun ω => by positivity)
    -- The left-hand side, computed through `hconv` at `univ`.
    have hLHS : (∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process (N : Time) ω))
          ∂ C.tilted).toReal
        = ∫ ω, 1 / (1 + (Y.process (N : Time) ω).toReal) ∂ C.tilted := by
      rw [← MeasureTheory.setLIntegral_univ]
      simp only [hfun]
      rw [hconv (N : Time) Set.univ MeasurableSet.univ, MeasureTheory.setIntegral_univ,
        ENNReal.toReal_ofReal hnn]
    -- The right-hand side is the same Bochner integral, up to unfolding `f`.
    rw [hLHS]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with ω
    exact (hfun ω).symm
  -- Step 4: transport the limit along the pointwise identification.
  exact htoReal.congr hEq

/-! ### Worker conv_super (`toolkit/conv_super.lean`) -/

theorem conv_hconv :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (C : Conditioning.CandidateLaw Ω)
        (hCt : IsProbabilityMeasure C.tilted)
        (hf_meas : Measurable (fun m : Mass => tiltEscapeFun m))
        (hf_nonneg : ∀ m : Mass, 0 ≤ tiltEscapeFun m)
        (hf_le_one : ∀ m : Mass, tiltEscapeFun m ≤ 1)
        (s : Time) (A : Set Ω), MeasurableSet A →
        (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted)
          = ENNReal.ofReal (∫ ω in A, 1 / (1 + (Y.process s ω).toReal) ∂ C.tilted) := by
  intro Ω m Y C hCt hf_meas hf_nonneg hf_le_one s A hA
  -- The probability instance is needed for `integrable_const`.
  haveI := hCt
  -- Step 1: the real integrand is measurable (it is `tiltEscapeFun ∘ Y.process s`).
  have hmeas : AEMeasurable (fun ω => 1 / (1 + (Y.process s ω).toReal)) C.tilted :=
    (hf_meas.comp (Y.measurable_coordinate s)).aemeasurable
  -- Step 2a: the pointwise norm bound against the constant `1`.
  have hbound : ∀ᵐ ω ∂ C.tilted,
      ‖1 / (1 + (Y.process s ω).toReal)‖ ≤ 1 := by
    filter_upwards with ω
    -- The integrand is nonnegative, so its norm is itself.
    have hnnω : (0 : ℝ) ≤ 1 / (1 + (Y.process s ω).toReal) := hf_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnnω]
    -- And it is bounded above by `1`.
    exact hf_le_one _
  -- Step 2b: integrability, by domination by the constant `1`.
  have hint : Integrable (fun ω => 1 / (1 + (Y.process s ω).toReal)) C.tilted :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable hbound
  -- Step 3: the real integrand is a.e. nonnegative.
  have hnn : (0 : Ω → ℝ) ≤ᵐ[C.tilted] (fun ω => 1 / (1 + (Y.process s ω).toReal)) :=
    Filter.Eventually.of_forall fun ω => hf_nonneg _
  -- Step 4a: the indicator of the integrand on `A` is integrable.
  have hintInd : Integrable
      (A.indicator (fun ω => 1 / (1 + (Y.process s ω).toReal))) C.tilted :=
    hint.indicator hA
  -- Step 4b: the indicator is a.e. nonnegative (case split on `ω ∈ A`).
  have hnnInd : (0 : Ω → ℝ) ≤ᵐ[C.tilted]
      (A.indicator (fun ω => 1 / (1 + (Y.process s ω).toReal))) := by
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · -- On `A`, the indicator is the integrand itself, which is nonnegative.
      rw [Set.indicator_of_mem hω]
      exact hf_nonneg _
    · -- Off `A`, the indicator is `0`.
      rw [Set.indicator_of_notMem hω]
      exact le_refl 0
  -- Step 4c: the master identity for the indicator.
  have key := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintInd hnnInd
  -- Step 5: the Bochner integral of the indicator is the set integral over `A`.
  rw [MeasureTheory.integral_indicator hA] at key
  -- Step 6: identify the two sides via the indicator lintegral.
  calc (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted)
      = ∫⁻ ω, A.indicator
          (fun ω => ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal))) ω ∂ C.tilted :=
        (MeasureTheory.lintegral_indicator hA _).symm
    _ = ∫⁻ ω, ENNReal.ofReal
          (A.indicator (fun ω => 1 / (1 + (Y.process s ω).toReal)) ω) ∂ C.tilted := by
        -- Pointwise: the indicator commutes with `ENNReal.ofReal`.
        apply MeasureTheory.lintegral_congr
        intro ω
        by_cases hω : ω ∈ A
        · -- On `A`, both indicators evaluate to the integrand.
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        · -- Off `A`, both sides are `0` (`ENNReal.ofReal 0 = 0`).
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
          simp
    _ = ENNReal.ofReal (∫ ω in A, 1 / (1 + (Y.process s ω).toReal) ∂ C.tilted) :=
        key.symm

/-!
## `conv_hqmono`: the mesh filtration is monotone

For fixed `N k`, the map `j ↦ naturalPast Y (N + j / 2 ^ k)` is monotone:
a larger index `j` means a later mesh time, and the natural past only grows.

Proof plan, step by step:
  1. Time monotonicity: if `i ≤ j` then `(i : Time) / 2 ^ k ≤ (j : Time) / 2 ^ k`
     (division by the positive constant `2 ^ k` preserves order), hence
     `N + i / 2 ^ k ≤ N + j / 2 ^ k`.
  2. `naturalPast` monotonicity in time: if `s ≤ t` then
     `naturalPast Y s ≤ naturalPast Y t`. This is the comap comparison:
     the `s`-path map factors through the `t`-path map via the restriction
     map `p ↦ fun r : {r // r ≤ s} => p ⟨r.1, le_trans r.2 hst⟩`, which is
     measurable (`measurable_pi_lambda` + `measurable_pi_apply`), so
     `MeasurableSpace.comap_le_comap_of_eq_comp` applies. The factorisation
     is definitional (`rfl` after beta reduction).
-/

theorem conv_hqmono :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (N k : ℕ),
        Monotone (fun j : ℕ => naturalPast Y ((N : Time) + (j : Time) / 2 ^ k)) := by
  intro Ω m Y N k
  -- Step 2 first, as a standalone fact: `naturalPast` grows with time.
  have hnat : ∀ {s t : Time}, s ≤ t → naturalPast Y s ≤ naturalPast Y t := by
    intro s t hst
    -- Unfold the two comaps so the comparison lemma can see them.
    unfold naturalPast
    -- The `s`-path map is the restriction of the `t`-path map.
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun p : {r : Time // r ≤ t} → Mass =>
        fun r : {r : Time // r ≤ s} => p ⟨r.1, le_trans r.2 hst⟩)
    · -- The restriction map is measurable, coordinate by coordinate.
      apply measurable_pi_lambda
      intro r
      exact measurable_pi_apply (⟨r.1, le_trans r.2 hst⟩ : {r : Time // r ≤ t})
    · -- The factorisation holds definitionally.
      rfl
  -- Step 1: index monotonicity implies time monotonicity, then apply `hnat`.
  intro i j hij
  apply hnat
  -- `N + i / 2 ^ k ≤ N + j / 2 ^ k`: add `N` to the divided comparison.
  have hdiv : (i : Time) / 2 ^ k ≤ (j : Time) / 2 ^ k :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have h := add_le_add_left hdiv (N : Time)
  rw [add_comm ((i : Time) / 2 ^ k) (N : Time), add_comm ((j : Time) / 2 ^ k) (N : Time)] at h
  exact h

/-!
## `conv_hqle`: each mesh σ-algebra sits below the ambient one

`naturalPast Y u` is the comap of the path map `ω ↦ fun v : {v // v ≤ u} =>
Y.process v.1 ω`, and that path map is measurable (`hπmeas`) into the
ambient σ-algebra. `measurable_iff_comap_le` turns this measurability into
exactly the inequality `naturalPast Y u ≤ inferInstance`.
-/

theorem conv_hqle :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω)
        (hπmeas : ∀ u : Time,
          Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω))
        (N k : ℕ) (j : ℕ),
        naturalPast Y ((N : Time) + (j : Time) / 2 ^ k)
          ≤ (inferInstance : MeasurableSpace Ω) := by
  intro Ω m Y hπmeas N k j
  -- Unfold the comap so `measurable_iff_comap_le` applies directly.
  unfold naturalPast
  exact measurable_iff_comap_le.mp (hπmeas _)

/-!
## `conv_hintZ`: integrability on the mesh grid

`tiltEscapeFun (Y.process (N + j / 2 ^ k) ω)` is integrable against
`C.tilted`: it is measurable (composition of `hf_meas` with the coordinate
map) and bounded by the constant `1` (`hf_le_one`, after taking norms via
`hf_nonneg`), and `C.tilted` is a probability measure (`hCt`), so the
constant `1` is integrable and `Integrable.mono'` applies.
-/

theorem conv_hintZ :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (C : Conditioning.CandidateLaw Ω)
        (hCt : IsProbabilityMeasure C.tilted)
        (hf_meas : Measurable (fun m : Mass => tiltEscapeFun m))
        (hf_nonneg : ∀ m : Mass, 0 ≤ tiltEscapeFun m)
        (hf_le_one : ∀ m : Mass, tiltEscapeFun m ≤ 1)
        (N k : ℕ) (j : ℕ),
        Integrable
          (fun ω => tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω))
          C.tilted := by
  intro Ω m Y C hCt hf_meas hf_nonneg hf_le_one N k j
  -- The probability instance is needed for `integrable_const`.
  haveI := hCt
  -- Measurability of the composed function.
  have hmeas : AEMeasurable
      (fun ω => tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω))
      C.tilted :=
    (hf_meas.comp (Y.measurable_coordinate _)).aemeasurable
  -- The pointwise norm bound against the constant `1`.
  have hbound : ∀ᵐ ω ∂ C.tilted,
      ‖tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)‖ ≤ 1 := by
    filter_upwards with ω
    -- The value is nonnegative, so its norm is itself.
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
    -- And it is bounded above by `1`.
    exact hf_le_one _
  -- Domination by the constant `1` gives integrability.
  exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable hbound

/-!
## `conv_hsuper`: real-form M3 — supermartingale on the mesh grid

For fixed `N k`, the escape function along the mesh
`j ↦ tiltEscapeFun (Y.process (N + j / 2 ^ k) ω)` is a supermartingale
with respect to the mesh filtration
`⟨fun j => naturalPast Y (N + j / 2 ^ k), conv_hqmono, conv_hqle⟩`
under `C.tilted`.

Proof plan, step by step (`MeasureTheory.supermartingale_of_setIntegral_succ_le`):
  1. Strong adaptedness: at mesh time `j`, the function is
     `tiltEscapeFun ∘ Y.process (N + j / 2 ^ k)`, measurable with respect
     to `naturalPast` at that time (`hcoordMeas`) composed with `hf_meas`.
  2. Integrability at each `j`: the `hintZ` hypothesis (i.e. `conv_hintZ`).
  3. The one-step set-integral inequality: for `s` in the `j`-th mesh
     σ-algebra, apply the M3 donor at times
     `s₀ = N + j / 2 ^ k` and `t = 1 / 2 ^ k`, so `s₀ + t = N + (j+1) / 2 ^ k`
     (the `hq` time identity, proved by `push_cast` + `add_div` + `ring`).
     M3 gives the inequality in ENNReal lintegral form; `hconv` (i.e.
     `conv_hconv`, applied twice, once at each mesh time, after moving `s`
     to the ambient σ-algebra with `hAmb`) converts both sides to
     `ENNReal.ofReal` of Bochner integrals; `ENNReal.ofReal_le_ofReal_iff`
     (with nonnegativity of the right-hand integral, from `hf_nonneg`)
     strips the `ofReal` to give the real inequality.
-/

theorem conv_hsuper :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ)
        (hB : HasBranching Y)
        (hM : HasPathMarkov Y)
        (hCad : HasCadlagPaths Y)
        (hCons : ConservativePopulation Y)
        (hT : HasIdentifiedMechanism Y T)
        (hSlope : HasRightSlope (Mechanism.psi T) (rho : EReal))
        (hrho : 0 ≤ rho)
        (hk : T.killing = 0)
        (hDeriv : Tendsto (fun θ : Time =>
          deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ)) atTop atTop)
        (hTail : (∃ a : Time, 0 < a ∧
          (∫⁻ s in Set.Ici (a : ℝ),
            (if 0 < Mechanism.psi T (Real.toNNReal s) then
              ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
             else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤))
        (hρ0 : rho = 0)
        (x : Time) (hx : 0 < x)
        (C : Conditioning.CandidateLaw Ω)
        (hCnd : Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C)
        (hRC : (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
          Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))))
        (hCt : IsProbabilityMeasure C.tilted)
        (hπmeas : ∀ u : Time,
          Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω))
        (hcoordMeas : ∀ u : Time, Measurable[naturalPast Y u] (Y.process u))
        (hAmb : ∀ {u : Time} {E : Set Ω},
          MeasurableSet[naturalPast Y u] E → MeasurableSet E)
        (hf_meas : Measurable (fun m : Mass => tiltEscapeFun m))
        (hf_nonneg : ∀ m : Mass, 0 ≤ tiltEscapeFun m)
        (hintZ : ∀ (N k : ℕ) (j : ℕ),
          Integrable
            (fun ω => tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω))
            C.tilted)
        (hconv : ∀ (s : Time) (A : Set Ω), MeasurableSet A →
          (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted)
            = ENNReal.ofReal (∫ ω in A, 1 / (1 + (Y.process s ω).toReal) ∂ C.tilted))
        (N k : ℕ),
        MeasureTheory.Supermartingale
          (fun (j : ℕ) (ω : Ω) => tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω))
          ⟨fun (j : ℕ) => naturalPast Y ((N : Time) + (j : Time) / 2 ^ k),
            conv_hqmono Ω m Y N k, conv_hqle Ω m Y hπmeas N k⟩
          C.tilted := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hCt hπmeas hcoordMeas hAmb hf_meas hf_nonneg hintZ hconv N k
  -- The finite-measure instance is needed by `supermartingale_of_setIntegral_succ_le`.
  haveI := hCt
  apply MeasureTheory.supermartingale_of_setIntegral_succ_le
  · -- Step 1: strong adaptedness at each mesh time `j`.
    intro j
    exact (hf_meas.comp (hcoordMeas _)).stronglyMeasurable
  · -- Step 2: integrability at each mesh time `j` (the `hintZ` hypothesis).
    intro j
    exact hintZ N k j
  · -- Step 3: the one-step set-integral inequality.
    intro j s hs
    -- The M3 donor, at mesh time `s₀ = N + j / 2 ^ k` with step `t = 1 / 2 ^ k`.
    -- NOTE: `Ω m` are explicit arguments of the donor (the 701-line draft
    -- omits them); they must be passed first.
    have hM3 := Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_supermartingale
      Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd
      ((N : Time) + (j : Time) / 2 ^ k) ((1 : Time) / 2 ^ k) s hs
    -- The time identity: one mesh step forward is `N + (j + 1) / 2 ^ k`.
    have hq : (N : Time) + ((j + 1 : ℕ) : Time) / 2 ^ k
        = ((N : Time) + (j : Time) / 2 ^ k) + (1 : Time) / 2 ^ k := by
      -- `↑(j + 1) = ↑j + 1`, then split the sum in the numerator.
      push_cast
      rw [add_div]
      ring
    -- Rewrite the donor's `s₀ + t` time as the next mesh time.
    rw [← hq] at hM3
    -- Convert both ENNReal lintegrals to `ofReal` of Bochner integrals.
    -- (`hAmb hs` moves `s` from the mesh σ-algebra to the ambient one,
    -- which is what `hconv` requires.)
    rw [hconv _ s (hAmb hs), hconv _ s (hAmb hs)] at hM3
    -- Strip `ENNReal.ofReal` (the right-hand integral is nonnegative).
    exact (ENNReal.ofReal_le_ofReal_iff
      (MeasureTheory.integral_nonneg (fun ω => hf_nonneg _))).mp hM3

/-! ### Worker ville (`toolkit/ville.lean`) -/

theorem ville_maximal {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {𝓕 : ℕ → MeasurableSpace Ω} (hmono : Monotone 𝓕)
    (hle : ∀ j, 𝓕 j ≤ m)
    {X : ℕ → Ω → ℝ} (hsm : ∀ j, StronglyMeasurable[𝓕 j] (X j))
    (hint : ∀ j, Integrable (X j) μ) (hnn : ∀ j ω, 0 ≤ X j ω)
    (hsuper : ∀ j (s : Set Ω), MeasurableSet[𝓕 j] s →
      (∫⁻ ω in s, ENNReal.ofReal (X (j+1) ω) ∂ μ) ≤
        (∫⁻ ω in s, ENNReal.ofReal (X j ω) ∂ μ))
    (r : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (μ {ω | ∃ j ≤ r, lam ≤ X j ω}).toReal ≤ (∫ ω, X 0 ω ∂ μ) / lam := by
  classical
  -- The hitting time: first `j ≤ r` with `X j ≥ lam`, else `r + 1`.
  let τ : Ω → ℕ := fun ω =>
    if h : ∃ j ≤ r, lam ≤ X j ω then Nat.find h else r + 1
  have hτ_eq : ∀ ω, τ ω =
      if h : ∃ j ≤ r, lam ≤ X j ω then Nat.find h else r + 1 :=
    fun ω => rfl
  -- Each coordinate is `𝓕 j`-measurable.
  have hXmeas : ∀ j, Measurable[𝓕 j] (X j) := fun j => (hsm j).measurable
  have hmeas_lt : ∀ j, MeasurableSet[𝓕 j] {ω | X j ω < lam} := by
    intro j
    have h1 : {ω | X j ω < lam} = (X j) ⁻¹' Set.Iio lam := rfl
    rw [h1]
    exact (hXmeas j) measurableSet_Iio
  -- Characterisation of the hitting time.
  have hτ_gt_iff : ∀ j ω, j ≤ r → (j < τ ω ↔ ∀ i ≤ j, X i ω < lam) := by
    intro j ω hj
    rw [hτ_eq ω]
    by_cases hhit : ∃ k ≤ r, lam ≤ X k ω
    · rw [dif_pos hhit]
      constructor
      · intro hlt i hi
        by_contra hge
        push_neg at hge
        have hle : Nat.find hhit ≤ i :=
          Nat.find_min' hhit ⟨le_trans hi hj, hge⟩
        omega
      · intro hall
        by_contra hle
        push_neg at hle
        have hspec := Nat.find_spec hhit
        have hlt2 := hall (Nat.find hhit) hle
        exact absurd hspec.2 (not_le_of_gt hlt2)
    · rw [dif_neg hhit]
      constructor
      · intro _ i hi
        by_contra hge
        push_neg at hge
        exact hhit ⟨i, le_trans hi hj, hge⟩
      · intro _
        omega
  -- On `{τ ≤ r}` the stopped value is at least `lam`.
  have hXτ : ∀ ω, τ ω ≤ r → lam ≤ X (τ ω) ω := by
    intro ω hle
    by_cases hhit : ∃ k ≤ r, lam ≤ X k ω
    · rw [hτ_eq ω, dif_pos hhit]
      exact (Nat.find_spec hhit).2
    · rw [hτ_eq ω, dif_neg hhit] at hle
      omega
  -- `{τ > j}` is `𝓕 j`-measurable, by induction on `j`.
  have hmeas_gt : ∀ j, j ≤ r → MeasurableSet[𝓕 j] {ω | j < τ ω} := by
    intro j
    induction j with
    | zero =>
      intro _
      have hset : {ω | 0 < τ ω} = {ω | X 0 ω < lam} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        constructor
        · intro h0
          exact (hτ_gt_iff 0 ω (Nat.zero_le r)).mp h0 0 (Nat.le_refl 0)
        · intro h0
          apply (hτ_gt_iff 0 ω (Nat.zero_le r)).mpr
          intro i hi
          have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
          subst hi0
          exact h0
      rw [hset]
      exact hmeas_lt 0
    | succ j ih =>
      intro hj
      have hjr : j ≤ r := Nat.le_of_succ_le hj
      have hset : {ω | j + 1 < τ ω} =
          {ω | j < τ ω} ∩ {ω | X (j + 1) ω < lam} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
        constructor
        · intro h
          have hall := (hτ_gt_iff (j + 1) ω hj).mp h
          constructor
          · apply (hτ_gt_iff j ω hjr).mpr
            intro i hi
            exact hall i (le_trans hi (Nat.le_succ j))
          · exact hall (j + 1) (Nat.le_refl (j + 1))
        · rintro ⟨h1, h2⟩
          apply (hτ_gt_iff (j + 1) ω hj).mpr
          intro i hi
          rcases (by omega : i ≤ j ∨ i = j + 1) with hle | heq
          · exact (hτ_gt_iff j ω hjr).mp h1 i hle
          · subst heq
            exact h2
      rw [hset]
      exact ((hmono (Nat.le_succ j)) _ (ih hjr)).inter (hmeas_lt (j + 1))
  have hmeas_le : ∀ j, j ≤ r → MeasurableSet[𝓕 j] {ω | τ ω ≤ j} := by
    intro j hj
    have hset : {ω | τ ω ≤ j} = {ω | j < τ ω}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
    rw [hset]
    exact (hmeas_gt j hj).compl
  -- The stopped integral is nonincreasing in `j`.
  have hZ : ∀ j, j ≤ r →
      (∫⁻ ω, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ) ≤
        ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂ μ := by
    intro j
    induction j with
    | zero =>
      intro _
      have heq : (fun ω => ENNReal.ofReal (X (min 0 (τ ω)) ω)) =
          fun ω => ENNReal.ofReal (X 0 ω) := by
        funext ω
        rw [min_eq_left (Nat.zero_le (τ ω))]
      rw [heq]
    | succ j ih =>
      intro hj
      have hjr : j ≤ r := Nat.le_of_succ_le hj
      have ih' := ih hjr
      have hs_meas : MeasurableSet[𝓕 j] {ω | j < τ ω} := hmeas_gt j hjr
      have hs_amb : MeasurableSet {ω | j < τ ω} := (hle j) _ hs_meas
      have hsc_amb : MeasurableSet {ω | j < τ ω}ᶜ := hs_amb.compl
      have hsplit1 : (∫⁻ ω, ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) ∂ μ)
          = (∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) ∂ μ)
            + (∫⁻ ω in {ω | j < τ ω}ᶜ, ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) ∂ μ) :=
        (lintegral_add_compl _ hs_amb).symm
      have hsplit2 : (∫⁻ ω, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ)
          = (∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ)
            + (∫⁻ ω in {ω | j < τ ω}ᶜ, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ) :=
        (lintegral_add_compl _ hs_amb).symm
      have hcongr_c : (∫⁻ ω in {ω | j < τ ω}ᶜ,
            ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) ∂ μ)
          = ∫⁻ ω in {ω | j < τ ω}ᶜ, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ := by
        apply setLIntegral_congr_fun hsc_amb
        intro ω hω
        show ENNReal.ofReal (X (min (j + 1) (τ ω)) ω)
          = ENNReal.ofReal (X (min j (τ ω)) ω)
        have hle : τ ω ≤ j := by
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hω
          exact hω
        have e1 : min (j + 1) (τ ω) = τ ω :=
          min_eq_right (Nat.le_trans hle (Nat.le_succ j))
        have e2 : min j (τ ω) = τ ω := min_eq_right hle
        rw [e1, e2]
      have hcongr_s1 : (∫⁻ ω in {ω | j < τ ω},
            ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) ∂ μ)
          = ∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X (j + 1) ω) ∂ μ := by
        apply setLIntegral_congr_fun hs_amb
        intro ω hω
        have hgt : j < τ ω := hω
        have e1 : min (j + 1) (τ ω) = j + 1 := min_eq_left (Nat.succ_le_of_lt hgt)
        show ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) = ENNReal.ofReal (X (j + 1) ω)
        rw [e1]
      have hcongr_s2 : (∫⁻ ω in {ω | j < τ ω},
            ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ)
          = ∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X j ω) ∂ μ := by
        apply setLIntegral_congr_fun hs_amb
        intro ω hω
        have hgt : j < τ ω := hω
        have e2 : min j (τ ω) = j := min_eq_left (Nat.le_of_lt hgt)
        show ENNReal.ofReal (X (min j (τ ω)) ω) = ENNReal.ofReal (X j ω)
        rw [e2]
      have hstep : (∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X (j + 1) ω) ∂ μ)
          ≤ ∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X j ω) ∂ μ :=
        hsuper j _ hs_meas
      calc (∫⁻ ω, ENNReal.ofReal (X (min (j + 1) (τ ω)) ω) ∂ μ)
          = (∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X (j + 1) ω) ∂ μ)
              + (∫⁻ ω in {ω | j < τ ω}ᶜ, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ) := by
            rw [hsplit1, hcongr_s1, hcongr_c]
        _ ≤ (∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X j ω) ∂ μ)
              + (∫⁻ ω in {ω | j < τ ω}ᶜ, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ) :=
            add_le_add hstep le_rfl
        _ = (∫⁻ ω in {ω | j < τ ω}, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ)
              + (∫⁻ ω in {ω | j < τ ω}ᶜ, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ) := by
            rw [hcongr_s2]
        _ = ∫⁻ ω, ENNReal.ofReal (X (min j (τ ω)) ω) ∂ μ := hsplit2.symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂ μ := ih'
  -- The hit set is `{τ ≤ r}`.
  have hH_eq : {ω | ∃ j ≤ r, lam ≤ X j ω} = {ω | τ ω ≤ r} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, hjr, hlamj⟩
      by_cases hhit : ∃ k ≤ r, lam ≤ X k ω
      · rw [hτ_eq ω, dif_pos hhit]
        exact le_trans (Nat.find_min' hhit ⟨hjr, hlamj⟩) hjr
      · exact absurd ⟨j, hjr, hlamj⟩ hhit
    · intro hle
      by_cases hhit : ∃ k ≤ r, lam ≤ X k ω
      · rw [hτ_eq ω, dif_pos hhit] at hle
        exact ⟨Nat.find hhit, (Nat.find_spec hhit).1, (Nat.find_spec hhit).2⟩
      · rw [hτ_eq ω, dif_neg hhit] at hle
        omega
  have hH_meas : MeasurableSet {ω | ∃ j ≤ r, lam ≤ X j ω} := by
    rw [hH_eq]
    exact (hle r) _ (hmeas_le r (Nat.le_refl r))
  -- `lam * μ(hit) ≤ E[X 0]` in ENNReal.
  have hkey : ENNReal.ofReal lam * μ {ω | ∃ j ≤ r, lam ≤ X j ω}
      ≤ ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂ μ := by
    have h1 : (∫⁻ ω in {ω | ∃ j ≤ r, lam ≤ X j ω}, ENNReal.ofReal lam ∂ μ)
        ≤ ∫⁻ ω in {ω | ∃ j ≤ r, lam ≤ X j ω},
            ENNReal.ofReal (X (min r (τ ω)) ω) ∂ μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hH_meas] with ω hω
      apply ENNReal.ofReal_le_ofReal
      have hmem : ω ∈ {ω | ∃ j ≤ r, lam ≤ X j ω} := hω
      rw [hH_eq] at hmem
      have hmin : min r (τ ω) = τ ω := min_eq_right hmem
      rw [hmin]
      exact hXτ ω hmem
    rw [setLIntegral_const] at h1
    refine le_trans h1 ?_
    refine le_trans (setLIntegral_le_lintegral _ _) ?_
    exact hZ r (Nat.le_refl r)
  -- Convert to reals.
  have htop : (∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂ μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint 0) (Filter.Eventually.of_forall fun ω => hnn 0 ω)]
    exact ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono htop hkey
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le] at htoReal
  have hRHS : (∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂ μ).toReal = ∫ ω, X 0 ω ∂ μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint 0) (Filter.Eventually.of_forall fun ω => hnn 0 ω)]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun ω => hnn 0 ω))
  rw [hRHS] at htoReal
  rw [le_div_iff₀' hlam]
  exact htoReal

/-! ### Worker mesh_dyadic (`toolkit/mesh_dyadic.lean`) -/

theorem mesh_hmesh :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
        Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
        (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
          Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
        (∀ (b N k r : ℕ),
          (C.tilted {ω | ∃ j ≤ r, tiltEscapeFun ((b : Mass) + 1)
            ≤ tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)}).toReal
            ≤ (∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
              / tiltEscapeFun ((b : Mass) + 1)) →
        (∀ {y z : Mass}, y ≤ z → z ≠ ⊤ → tiltEscapeFun z ≤ tiltEscapeFun y) →
        ∀ (b N k : ℕ),
          C.tilted {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
              ≤ (b : Mass) + 1}
            ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
              / tiltEscapeFun ((b : Mass) + 1))) := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hville hf_anti b N k
  -- Step 0: the tilted law is a probability measure.
  -- This is the draft's `hCt` proof, kept internal so that `measure_ne_top`
  -- (used in the `ofReal_toReal` conversion below) has the finite-measure
  -- instance it needs. A candidate law is allowed to be defective, so this
  -- is not automatic from `C` alone; it comes from the density integrating
  -- to one, via the first-moment donor and the Round9 donor.
  have hCt : IsProbabilityMeasure C.tilted := by
    -- The goal after `constructor` is `C.tilted Set.univ = 1`.
    constructor
    -- First moment of the process at time 1, and its mean.
    have hInt0 := (Kyprianou.Ch10.Grey.actual_population_first_moment
      Y T hT hk rho hSlope hrho x 1 hx).1
    have hMean := (Kyprianou.Ch10.Grey.actual_population_first_moment
      Y T hT hk rho hSlope hrho x 1 hx).2
    -- At `rho = 0` the exponential factor in the mean is 1.
    rw [hρ0] at hMean
    simp at hMean
    -- The rescaled first moment is integrable against the law at `x`.
    have hInt : Integrable
        (fun ω => Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal / (x : ℝ))
        (Y.law x) :=
      (hInt0.const_mul (Real.exp (rho * (1 : ℝ)))).div_const (x : ℝ)
    -- The rescaled mean equals `x` (again the `rho = 0` simplification).
    have hMean2 : (∫ ω, Real.exp (rho * (1 : ℝ)) * (Y.process 1 ω).toReal ∂ Y.law x)
        = (x : ℝ) := by
      rw [hρ0]
      simp only [zero_mul, Real.exp_zero, one_mul]
      exact hMean
    -- Hence the population density integrates to one.
    have h1 : (∫⁻ ω, populationDensity Y rho x 1 ω ∂ Y.law x) = 1 :=
      Kyprianou.Ch10.Round9.population_density_integrates_to_one Y rho x 1 hx hInt hMean2
    -- The conditioning formula at time 1 on the whole space says the tilted
    -- mass of `univ` is exactly that lintegral.
    have h2 := hCnd.2.2 1 Set.univ one_pos MeasurableSet.univ
    rw [setLIntegral_univ] at h2
    -- Chain the two equalities: tilted mass of `univ` = lintegral = 1.
    rw [h2, h1]
  -- Register the probability instance for the finite-measure lemmas below.
  haveI := hCt
  -- Step 1: the finite-horizon mesh sets are monotone in the horizon `r`.
  -- A witness `j ≤ r` for horizon `r` is still a witness for any later
  -- horizon `s ≥ r`.
  have hmono_r : Monotone (fun r : ℕ => {ω | ∃ j ≤ r,
      Y.process ((N : Time) + (j : Time) / 2 ^ k) ω ≤ (b : Mass) + 1}) := by
    intro r s hrs ω hω
    obtain ⟨j, hj1, hj2⟩ := hω
    exact ⟨j, le_trans hj1 hrs, hj2⟩
  -- Step 2: the mesh set is the union over horizons of the finite-horizon
  -- sets. Forward: a witness `j` works at horizon `j`. Backward: a witness
  -- at some horizon `r` is a witness outright.
  have hunion : {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
        ≤ (b : Mass) + 1}
      = ⋃ r : ℕ, {ω | ∃ j ≤ r, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
        ≤ (b : Mass) + 1} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, j, le_rfl, hj⟩
    · rintro ⟨r, j, -, hj2⟩
      exact ⟨j, hj2⟩
  -- Step 3: the measure of an increasing union is the sup of the measures.
  rw [hunion, hmono_r.measure_iUnion]
  -- Step 4: it suffices to bound each finite-horizon measure.
  apply iSup_le
  intro r
  -- Step 5: the level `b + 1` is finite, so `hf_anti` applies to it.
  have hne : ((b : Mass) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top b, ENNReal.one_ne_top⟩
  -- Step 6: the finite-horizon mesh set is contained in the `f`-level set.
  -- If `Y ≤ b + 1` then, `f` being antitone away from `⊤` and `b + 1 ≠ ⊤`,
  -- `f(b+1) ≤ f(Y)`.
  have hsub2 : {ω | ∃ j ≤ r, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
        ≤ (b : Mass) + 1}
      ⊆ {ω | ∃ j ≤ r, tiltEscapeFun ((b : Mass) + 1)
        ≤ tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)} := by
    intro ω hω
    obtain ⟨j, hj1, hj2⟩ := hω
    exact ⟨j, hj1, hf_anti hj2 hne⟩
  -- Step 7: the `f`-level set has finite tilted mass (probability measure).
  have hfin : (C.tilted {ω | ∃ j ≤ r, tiltEscapeFun ((b : Mass) + 1)
      ≤ tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)}) ≠ ⊤ :=
    measure_ne_top _ _
  -- Step 8: chain the three inequalities.
  -- (a) monotonicity of measure along the subset from Step 6;
  -- (b) `ofReal_toReal`, turning the finite measure into `ofReal` of its
  --     `toReal` — this is the step that needs Step 7;
  -- (c) `ofReal` monotone applied to the Ville bound `hville`.
  calc C.tilted {ω | ∃ j ≤ r, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
          ≤ (b : Mass) + 1}
        ≤ C.tilted {ω | ∃ j ≤ r, tiltEscapeFun ((b : Mass) + 1)
            ≤ tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)} :=
          measure_mono hsub2
      _ = ENNReal.ofReal ((C.tilted {ω | ∃ j ≤ r, tiltEscapeFun ((b : Mass) + 1)
              ≤ tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)}).toReal) := by
          rw [ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
            / tiltEscapeFun ((b : Mass) + 1)) :=
          ENNReal.ofReal_le_ofReal (hville b N k r)

/-!
## The dyadic bad set (`mesh_hbad`)

The dyadic bad set is
`{ω | ∃ q dyadic, q ≥ N, Y_q ≤ b+1}`. Every dyadic rational `q = i/2^n`
with `q ≥ N` is a mesh point at its own level `n`: writing `i = N·2^n + j`
with `j = i - N·2^n` gives `q = N + j/2^n`, so the bad set is contained in
the union over levels `k` of the mesh sets. The mesh sets are monotone in
`k` (a mesh point at level `k` is a mesh point at any finer level `l ≥ k`,
with refined index `2^(l-k)·j`), so the union's measure is the sup of the
mesh measures, each bounded by `hmesh`.
-/

theorem mesh_hbad :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
        Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
        (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
          Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
        (∀ (b N k : ℕ),
          C.tilted {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
              ≤ (b : Mass) + 1}
            ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
              / tiltEscapeFun ((b : Mass) + 1))) →
        ∀ (b N : ℕ),
          C.tilted {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n)
              ∧ (N : Time) ≤ q ∧ Y.process q ω ≤ (b : Mass) + 1}
            ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
              / tiltEscapeFun ((b : Mass) + 1))) := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hmesh b N
  -- Step 1: the dyadic bad set is contained in the union of the mesh sets.
  have hsub : {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q
          ∧ Y.process q ω ≤ (b : Mass) + 1}
      ⊆ ⋃ k : ℕ, {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
          ≤ (b : Mass) + 1} := by
    intro ω hω
    obtain ⟨q, ⟨n, i, rfl⟩, hqN, hqle⟩ := hω
    -- Step 1a: the dyadic index `i` is at least `N * 2^n`.
    -- From `(N:Time) ≤ (i:Time)/2^n`, multiply both sides by `2^n` and
    -- cancel the division; then cast back down to `ℕ`.
    have hNn : (N : Time) * (2 : Time) ^ n ≤ (i : Time) := by
      calc (N : Time) * (2 : Time) ^ n
          ≤ ((i : Time) / 2 ^ n) * (2 : Time) ^ n :=
            mul_le_mul_of_nonneg_right hqN (by positivity)
        _ = (i : Time) := div_mul_cancel₀ _ (by positivity)
    have hNi : N * 2 ^ n ≤ i := by
      exact_mod_cast hNn
    -- Step 1b: re-index. The dyadic point `i/2^n` is the mesh point
    -- `N + j/2^n` with `j = i - N * 2^n`, at level `n`.
    -- The index arithmetic is done in `ℝ` (via the `ℝ≥0 → ℝ` coercion,
    -- which is injective). `push_cast` turns the `ℕ`-cast
    -- `((i - N*2^n : ℕ) : Time)` into the `Time`-subtraction
    -- `(i:Time) - (N:Time) * 2^n` (discharging the side condition from
    -- `hNi`); what remains is to push the `ℝ≥0 → ℝ` coercion through that
    -- subtraction, which is `NNReal.coe_sub` at `hNn`.
    refine Set.mem_iUnion.mpr ⟨n, i - N * 2 ^ n, ?_⟩
    have hjeq : (N : Time) + ((i - N * 2 ^ n : ℕ) : Time) / 2 ^ n
        = (i : Time) / 2 ^ n := by
      apply NNReal.coe_injective
      push_cast
      -- Goal in `ℝ`: `(N:ℝ) + ↑((i:Time) - (N:Time) * 2^n) / 2^n = (i:ℝ) / 2^n`.
      rw [NNReal.coe_sub hNn]
      push_cast
      -- Goal: `(N:ℝ) + ((i:ℝ) - (N:ℝ) * 2^n) / 2^n = (i:ℝ) / 2^n`.
      rw [sub_div, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
      -- Goal: `(N:ℝ) + ((i:ℝ) / 2^n - (N:ℝ)) = (i:ℝ) / 2^n`.
      have hqN' : (N : ℝ) ≤ (i : ℝ) / 2 ^ n := by
        exact_mod_cast hqN
      exact add_tsub_cancel_of_le hqN'
    rw [hjeq]
    exact hqle
  -- Step 2: the mesh sets are monotone in the level `k`.
  -- A mesh point at level `k` with index `j` is the same point at any finer
  -- level `l ≥ k`, with refined index `2^(l-k) * j`: indeed
  -- `(2^(l-k) * j) / 2^l = j / 2^k`, since `2^l = 2^(l-k) * 2^k` and the
  -- common factor `2^(l-k)` cancels.
  have hmono_k : Monotone (fun k : ℕ => {ω | ∃ j : ℕ,
      Y.process ((N : Time) + (j : Time) / 2 ^ k) ω ≤ (b : Mass) + 1}) := by
    intro k l hkl ω hω
    obtain ⟨j, hj⟩ := hω
    refine ⟨2 ^ (l - k) * j, ?_⟩
    -- Step 2a: the refined index lands on the same mesh point.
    -- `push_cast` normalises the `ℕ`-cast `((2^(l-k) * j : ℕ) : Time)` to
    -- the literal `(2:Time)^(l-k) * (j:Time)` (in particular the numeral `2`
    -- is a literal `OfNat`, not a `Nat.cast`, so the cancellation lemma
    -- below matches syntactically).
    have hdiv : ((2 ^ (l - k) * j : ℕ) : Time) / 2 ^ l = (j : Time) / 2 ^ k := by
      have h2l : (2 : Time) ^ l = (2 : Time) ^ (l - k) * (2 : Time) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkl]
      push_cast
      rw [h2l, mul_div_mul_left _ _ (by positivity : (2 : Time) ^ (l - k) ≠ 0)]
    -- Step 2b: the two mesh times agree, so the witness transfers.
    have hjeq : (N : Time) + ((2 ^ (l - k) * j : ℕ) : Time) / 2 ^ l
        = (N : Time) + (j : Time) / 2 ^ k := by rw [hdiv]
    rw [hjeq]
    exact hj
  -- Step 3: chain monotonicity of measure, the increasing-union formula,
  -- and the sup bound from `hmesh`.
  calc C.tilted {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q
          ∧ Y.process q ω ≤ (b : Mass) + 1}
      ≤ C.tilted (⋃ k : ℕ, {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
          ≤ (b : Mass) + 1}) := measure_mono hsub
    _ = ⨆ k : ℕ, C.tilted {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω
          ≤ (b : Mass) + 1} := hmono_k.measure_iUnion
    _ ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
          / tiltEscapeFun ((b : Mass) + 1)) :=
        iSup_le fun k => hmesh b N k

/-!
## Dyadic density (`mesh_hdyadicDense`)

Pure real analysis, no hypotheses. Given `t` and `δ > 0`, pick `n` with
`(1/2)^n < δ` (possible since `(1/2)^n → 0`), and take the dyadic rational
just above `t` at level `n`: `q = (⌊t * 2^n⌋₊ + 1) / 2^n`. The floor
bounds give `t < q` (since `t * 2^n < ⌊t * 2^n⌋₊ + 1`) and
`q < t + δ` (since `⌊t * 2^n⌋₊ ≤ t * 2^n` and `1 < δ * 2^n`).
-/

theorem mesh_hdyadicDense :
    ∀ (t : Time) {δ : Time}, 0 < δ →
      ∃ q : Time, t < q ∧ q < t + δ ∧ ∃ n i : ℕ, q = (i : Time) / 2 ^ n := by
  intro t δ hδ
  -- Step 1: choose `n` with `(1/2)^n < δ`, from `(1/2)^n → 0`.
  have hexp : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < (δ : ℝ) := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    have hδ' : (0 : ℝ) < (δ : ℝ) := by
      exact_mod_cast hδ
    exact (hlim.eventually (Iio_mem_nhds hδ')).exists
  obtain ⟨n, hn⟩ := hexp
  -- Step 2: the witness is the dyadic rational just above `t` at level `n`.
  refine ⟨((⌊(t : ℝ) * 2 ^ n⌋₊ + 1 : ℕ) : Time) / 2 ^ n, ?_, ?_,
    n, ⌊(t : ℝ) * 2 ^ n⌋₊ + 1, rfl⟩
  · -- Step 2a: `t < q`.
    -- The floor bound `t * 2^n < ⌊t * 2^n⌋₊ + 1`, divided by `2^n`.
    have h1 : (t : ℝ) * 2 ^ n < (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (t : ℝ)
        < ((((⌊(t : ℝ) * 2 ^ n⌋₊ + 1 : ℕ) : Time) / 2 ^ n : Time) : ℝ) := by
      push_cast
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      exact h1
    exact_mod_cast h2
  · -- Step 2b: `q < t + δ`.
    -- The floor bound `⌊t * 2^n⌋₊ ≤ t * 2^n`, plus `1 < δ * 2^n`
    -- (which is `(1/2)^n < δ` cleared of the denominator).
    have h1 : (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) ≤ (t : ℝ) * 2 ^ n :=
      Nat.floor_le (by positivity)
    have h5 : (1 : ℝ) < (δ : ℝ) * 2 ^ n := by
      have h3 : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by
        rw [div_pow, one_pow]
      rw [h3] at hn
      rw [← div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      exact hn
    have h2 : ((((⌊(t : ℝ) * 2 ^ n⌋₊ + 1 : ℕ) : Time) / 2 ^ n : Time) : ℝ)
        < ((t + δ : Time) : ℝ) := by
      push_cast
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      linarith [h1, h5]
    exact_mod_cast h2

/-! ### Worker assembly (`toolkit/assembly.lean`) -/

theorem measurable_superset_of_null_aux {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} (h : μ s = 0) :
    ∃ T : Set Ω, s ⊆ T ∧ MeasurableSet T ∧ μ T = 0 := by
  -- The general construction: a measurable superset `T` with `μ T = μ s`.
  obtain ⟨T, hsub, hmeas, hT⟩ := MeasureTheory.exists_measurable_superset μ s
  -- Since `μ s = 0`, the same `T` has measure `0`.
  exact ⟨T, hsub, hmeas, by rw [hT, h]⟩

/-- Passage: if `ω` is right-continuous at every time and the process
escapes above `b + 1` at every dyadic time `q ≥ N`, then it escapes above
`b` at every real time `t ≥ N`. The point is that right-continuity
propagates a strict inequality from `t` to a whole right-neighbourhood
`(t, u)`, and dyadic density puts a dyadic `q` inside that neighbourhood,
contradicting the dyadic hypothesis. Takes the dyadic-density lemma
(Worker C's `mesh_hdyadicDense`) as an explicit hypothesis argument. -/
theorem asm_hpass :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ConservativePopulation Y → HasIdentifiedMechanism Y T →
      HasRightSlope (Mechanism.psi T) (rho : EReal) →
      0 ≤ rho → T.killing = 0 →
      Tendsto (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
        atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      rho = 0 →
      ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
      Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
      (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      (∀ (t : Time) {δ : Time}, 0 < δ →
        ∃ q : Time, t < q ∧ q < t + δ ∧ ∃ n i : ℕ, q = (i : Time) / 2 ^ n) →
      ∀ ω : Ω, (∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      ∀ b : ℕ, ∀ N : ℕ,
      (∀ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
        (b : Mass) + 1 < Y.process q ω) →
      ∀ t : Time, (N : Time) ≤ t → (b : Mass) < Y.process t ω := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hdyadicDense ω hRCω b N hD t ht
  -- Step 1: assume the contrary, i.e. `Y.process t ω ≤ b`.
  by_contra hle
  push_neg at hle
  -- Step 2: `b` is a finite natural cast, so `b < b + 1`; hence the
  -- process at `t` is strictly below `b + 1`.
  have hb1 : (b : Mass) < (b : Mass) + 1 := by
    have hcast : ((b : Mass) + 1) = (((b + 1 : ℕ) : Mass)) := by simp
    rw [hcast]
    exact_mod_cast Nat.lt_succ_self b
  have hlt : Y.process t ω < (b : Mass) + 1 :=
    lt_of_le_of_lt hle hb1
  -- Step 3: right-continuity at `t` spreads the strict inequality to a
  -- right-neighbourhood of `t`. First restrict the right-continuity
  -- from `𝓝[Ici t] t` to `𝓝[>] t` (points strictly to the right).
  have hRCgt : Tendsto (Y.process · ω) (𝓝[>] t) (𝓝 (Y.process t ω)) :=
    (hRCω t).mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
  have hEv : ∀ᶠ s in 𝓝[>] t, Y.process s ω < (b : Mass) + 1 :=
    hRCgt.eventually (Iio_mem_nhds hlt)
  -- Step 4: extract a right endpoint `u > t` with `(t, u)` inside the
  -- good set.
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  -- Step 5: dyadic density puts a dyadic `q` strictly between `t` and `u`.
  obtain ⟨q, hq1, hq2, n, i, hqi⟩ :=
    hdyadicDense t (show (0 : Time) < u - t from tsub_pos_of_lt hu)
  -- Step 6: `q < u`, since `q < t + (u - t) = u`.
  have htu : t + (u - t) = u := add_tsub_cancel_of_le (le_of_lt hu)
  have hqu : q < u := by rwa [htu] at hq2
  -- Step 7: `q ∈ Ioo t u`, so the process at `q` is still below `b + 1`.
  have hP : Y.process q ω < (b : Mass) + 1 := hsub ⟨hq1, hqu⟩
  -- Step 8: but the dyadic hypothesis says it is above `b + 1` at `q`
  -- (note `N ≤ t < q`). Contradiction.
  have hDq : (b : Mass) + 1 < Y.process q ω :=
    hD q ⟨n, i, hqi⟩ (le_trans ht (le_of_lt hq1))
  exact absurd hP (not_lt_of_ge (le_of_lt hDq))

/-- Bad-limit: the tilted measure of the dyadic bad set
`{ω | ∃ dyadic q ≥ N, Y.process q ω ≤ b + 1}` tends to `0` as `N → ∞`.
Squeeze: it is trapped between `0` and the `hbad` bound
`ofReal (E[f(Y_N)] / f(b+1))`, and the bound itself tends to `0` because
`E[f(Y_N)] → 0` (Worker B's `ef_hE0`, taken as `hE0`) and `ofReal` is
continuous at `0`. Takes `hE0` and `hbad` (Worker C's `mesh_hbad`) as
explicit hypothesis arguments. -/
theorem asm_hBadlim :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ConservativePopulation Y → HasIdentifiedMechanism Y T →
      HasRightSlope (Mechanism.psi T) (rho : EReal) →
      0 ≤ rho → T.killing = 0 →
      Tendsto (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
        atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      rho = 0 →
      ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
      Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
      (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      (Tendsto (fun N : ℕ => ∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
        atTop (nhds 0)) →
      (∀ (b N : ℕ), C.tilted {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧
          (N : Time) ≤ q ∧ Y.process q ω ≤ (b : Mass) + 1}
        ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
          / tiltEscapeFun ((b : Mass) + 1))) →
      ∀ b : ℕ, Tendsto (fun N : ℕ => C.tilted {ω | ∃ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q
          ∧ Y.process q ω ≤ (b : Mass) + 1}) atTop (nhds 0) := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hE0 hbad b
  -- Step 1: the `hbad` bound itself tends to `0`.
  have hEb : Tendsto (fun N : ℕ => ENNReal.ofReal
      ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
        / tiltEscapeFun ((b : Mass) + 1))) atTop (nhds 0) := by
    -- Step 1a: divide the `hE0` limit by the constant `f(b+1)`.
    have h1 : Tendsto (fun N : ℕ =>
        (∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted)
          / tiltEscapeFun ((b : Mass) + 1)) atTop
        (nhds (0 / tiltEscapeFun ((b : Mass) + 1))) :=
      hE0.div_const _
    -- Step 1b: `0 / c = 0`.
    rw [zero_div] at h1
    -- Step 1c: `ofReal` is continuous at `0`, so the `ofReal` of the
    -- quotient tends to `ofReal 0 = 0`. The composition `ofReal ∘ f`
    -- is converted to the lambda form pointwise (`Tendsto.congr`),
    -- since `simpa` leaves the bare composition unrewritten.
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h3
    exact h3.congr (fun N => rfl)
  -- Step 2: squeeze the Bad measure between `0` and the bound.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEb
    (fun N => zero_le) (fun N => hbad b N)

/-- Measurable full-measure subset of the RC set: there is a measurable
`T` containing the complement of the RC set with `C.tilted T = 0`.
Takes `hRC` (the last context binder) as the hypothesis. The a.e.
statement `hRC` is turned into a null-set statement by `ae_iff`, and the
measurable superset is produced by the explicit standalone lemma
`measurable_superset_of_null_aux` above — the construction is proved
there from the general outer-measure lemma, not cited as a black box.
(The coordinator sets `good' := Tᶜ` from this `T`.) -/
theorem asm_hRCnull_good :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ConservativePopulation Y → HasIdentifiedMechanism Y T →
      HasRightSlope (Mechanism.psi T) (rho : EReal) →
      0 ≤ rho → T.killing = 0 →
      Tendsto (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
        atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      rho = 0 →
      ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
      Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
      (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      ∃ T : Set Ω, {ω | ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))}ᶜ ⊆ T ∧
        MeasurableSet T ∧ C.tilted T = 0 := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
  -- Step 1: the complement of the RC set is null. `ae_iff` turns the
  -- a.e. statement into a measure-zero statement about exactly the set
  -- where the property fails, i.e. the complement of the RC set.
  have hRCnull : C.tilted {ω | ∀ t : Time,
      Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))}ᶜ = 0 :=
    ae_iff.mp hRC
  -- Step 2: apply the explicit measurable-superset construction.
  exact measurable_superset_of_null_aux hRCnull

/-- D-null: for every `b`, the complement of
`D b = ⋃ N, {ω | ∀ dyadic q ≥ N, b + 1 < Y.process q ω}` is null.
Proof by contradiction: if `(D b)ᶜ` had positive measure, the Bad-set
limit (`hBadlim`, taken as an explicit hypothesis argument) would
eventually drop the Bad measure below that positive number; but
`(D b)ᶜ ⊆ Bad b N` for every `N` — if `ω` is not Bad at level `N`, then
`ω` satisfies the `D b N` condition, hence lies in `D b` — so
monotonicity forces the Bad measure to stay above the positive number.
Contradiction. -/
theorem asm_hDnull :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ConservativePopulation Y → HasIdentifiedMechanism Y T →
      HasRightSlope (Mechanism.psi T) (rho : EReal) →
      0 ≤ rho → T.killing = 0 →
      Tendsto (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
        atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      rho = 0 →
      ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
      Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
      (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      (∀ b : ℕ, Tendsto (fun N : ℕ => C.tilted {ω | ∃ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q
          ∧ Y.process q ω ≤ (b : Mass) + 1}) atTop (nhds 0)) →
      ∀ b : ℕ, C.tilted (⋃ N : ℕ, {ω | ∀ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω})ᶜ = 0 := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hBadlim b
  -- Step 1: assume `(D b)ᶜ` is not null.
  by_contra hne
  -- Step 2: then `(D b)ᶜ` has strictly positive measure.
  have hpos : 0 < C.tilted (⋃ N : ℕ, {ω | ∀ q : Time,
      (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
        (b : Mass) + 1 < Y.process q ω})ᶜ :=
    lt_of_le_of_ne zero_le (Ne.symm hne)
  -- Step 3: the Bad limit eventually drops the Bad measure strictly
  -- below that positive number. Fix such an `N`.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 (hBadlim b)).2 _ hpos)
  have hN' : C.tilted {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧
        (N : Time) ≤ q ∧ Y.process q ω ≤ (b : Mass) + 1}
      < C.tilted (⋃ N : ℕ, {ω | ∀ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω})ᶜ :=
    hN N le_rfl
  -- Step 4: `(D b)ᶜ ⊆ Bad b N`. Indeed, if `ω ∉ Bad b N`, then for every
  -- dyadic `q ≥ N` we have `b + 1 < Y.process q ω` (otherwise `q` would
  -- be a Bad witness), so `ω` satisfies the `D b N` condition and hence
  -- lies in `D b` — contradicting `ω ∈ (D b)ᶜ`.
  have hsub : (⋃ N : ℕ, {ω | ∀ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω})ᶜ
      ⊆ {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q
        ∧ Y.process q ω ≤ (b : Mass) + 1} := by
    intro ω hω
    by_contra hcon
    apply hω
    apply Set.mem_iUnion.mpr
    refine ⟨N, fun q hq hqN => ?_⟩
    -- The `D b N` condition at `q`: if `b + 1 < Y.process q ω` failed,
    -- then `q` itself would be a Bad witness, contradicting `hcon`.
    by_contra hle
    apply hcon
    exact ⟨q, hq, hqN, not_lt.mp hle⟩
  -- Step 5: monotonicity gives `μ(D b)ᶜ ≤ μ(Bad b N)`, but Step 3 says
  -- `μ(Bad b N) < μ(D b)ᶜ`. Contradiction.
  exact lt_irrefl _ (lt_of_le_of_lt (measure_mono hsub) hN')

/-- Final assembly: `C.tilted {ω | Y.process t ω → ⊤} = 1`, the conclusion
of the whole theorem modulo the intros. Takes the context plus, as
explicit hypothesis arguments, `hCt : IsProbabilityMeasure C.tilted`
(Worker E's `setup_hCt`; needed for `measure_univ`), the passage lemma
`hpass` (`asm_hpass` applied to the context), the D-null lemma `hDnull`
(`asm_hDnull` applied to the context), and the `good'` data
(`good' : Set Ω` with `hgood'sub`, `hgood'meas`, `hgood'full`; the
coordinator gets `good' := Tᶜ` from `asm_hRCnull_good`).

Argument order: context, `hCt`, `hpass`, `hDnull`, `good'`,
`hgood'sub`, `hgood'meas`, `hgood'full`.

The proof: `E := ⋂ b, (D b ∩ good')` has full measure (each
`(D b ∩ good')ᶜ = (D b)ᶜ ∪ good'ᶜ` is a union of two null sets) and
`E ⊆ S`, where `S = {ω | Y.process t ω → ⊤}`: for `ω ∈ E`, `ω` is good
(hence right-continuous) and lies in `D b` for every `b`; given `a < ⊤`,
pick a natural `b` with `a < b`, take the `N` from `D b`, and the passage
lemma gives `b < Y.process t ω` for all `t ≥ N`, hence `a < Y.process t ω`.
So `Sᶜ ⊆ Eᶜ` is null, and `1 = μ(univ) = μ(S ∪ Sᶜ) ≤ μ(S) + μ(Sᶜ) = μ(S)`
gives `1 ≤ μ(S) ≤ 1`. Note `S` never needs to be measurable. -/
theorem asm_final :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ConservativePopulation Y → HasIdentifiedMechanism Y T →
      HasRightSlope (Mechanism.psi T) (rho : EReal) →
      0 ≤ rho → T.killing = 0 →
      Tendsto (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
        atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      rho = 0 →
      ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
      Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
      (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      (IsProbabilityMeasure C.tilted) →
      (∀ ω : Ω, (∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
        ∀ b : ℕ, ∀ N : ℕ,
        (∀ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω) →
        ∀ t : Time, (N : Time) ≤ t → (b : Mass) < Y.process t ω) →
      (∀ b : ℕ, C.tilted (⋃ N : ℕ, {ω | ∀ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω})ᶜ = 0) →
      ∀ (good' : Set Ω),
      good' ⊆ {ω | ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))} →
      MeasurableSet good' →
      C.tilted good'ᶜ = 0 →
      C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} = 1 := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
    hCt hpass hDnull good' hgood'sub hgood'meas hgood'full
  haveI := hCt
  -- Step 1: `E := ⋂ b, (D b ∩ good')` is contained in `S`.
  have hEsub : (⋂ b : ℕ, (⋃ N : ℕ, {ω | ∀ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω}) ∩ good')
      ⊆ {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} := by
    intro ω hω
    -- Step 1a: `ω` is good (take `b = 0`), hence right-continuous.
    have hωgood : ω ∈ good' := (Set.mem_iInter.mp hω 0).2
    have hRCω : ∀ t : Time,
        Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω)) :=
      hgood'sub hωgood
    -- Step 1b: unfold the target `Tendsto ... (nhds ⊤)` via `tendsto_order`.
    -- (The goal is a set-membership, so first expose the `Tendsto` with
    -- `show`; `rw` cannot see through the membership.)
    show Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · -- Step 1c: `a < ⊤`, so some natural `b` exceeds `a`.
      have hex : ∃ b : ℕ, a < (b : Mass) := by
        obtain ⟨b, hb⟩ := exists_nat_gt a.toReal
        refine ⟨b, ?_⟩
        have haT : a ≠ ⊤ := ne_of_lt ha
        have hbeq : ((b : Mass)) = ENNReal.ofReal (b : ℝ) :=
          (ENNReal.ofReal_natCast b).symm
        have h0b : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hb
        have h2 : ENNReal.ofReal a.toReal < ENNReal.ofReal (b : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff h0b).mpr hb
        rw [ENNReal.ofReal_toReal haT, ← hbeq] at h2
        exact h2
      obtain ⟨b, hb⟩ := hex
      -- Step 1d: `ω ∈ D b`, so fix the `N` witnessing dyadic escape.
      have hDb := Set.mem_iInter.mp hω b
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hDb.1
      -- Step 1e: for all `t ≥ N`, passage gives `b < Y.process t ω`,
      -- hence `a < Y.process t ω`.
      filter_upwards [eventually_ge_atTop (N : Time)] with t ht
      exact lt_of_lt_of_le hb (le_of_lt (hpass ω hRCω b N hN t ht))
    · -- Step 1f: `⊤ < a` is impossible.
      exact (not_lt_of_ge le_top ha).elim
  -- Step 2: `Eᶜ` is null: `Eᶜ = ⋃ b, (D b ∩ good')ᶜ`, and each
  -- `(D b ∩ good')ᶜ = (D b)ᶜ ∪ good'ᶜ` is a union of two null sets.
  have hEc : C.tilted (⋂ b : ℕ, (⋃ N : ℕ, {ω | ∀ q : Time,
        (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
          (b : Mass) + 1 < Y.process q ω}) ∩ good')ᶜ = 0 := by
    rw [Set.compl_iInter]
    apply measure_iUnion_null_iff.mpr
    intro b
    have h1 : ((⋃ N : ℕ, {ω | ∀ q : Time,
          (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
            (b : Mass) + 1 < Y.process q ω}) ∩ good')ᶜ
        = (⋃ N : ℕ, {ω | ∀ q : Time,
          (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q →
            (b : Mass) + 1 < Y.process q ω})ᶜ ∪ good'ᶜ := by
      rw [Set.compl_inter]
    rw [h1]
    exact measure_union_null (hDnull b) hgood'full
  -- Step 3: `Sᶜ` is null, since `Sᶜ ⊆ Eᶜ` by Step 1.
  have hSc : C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)}ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hEsub) hEc
  -- Step 4: `1 ≤ μ(S)`, since `μ(univ) = μ(S ∪ Sᶜ) ≤ μ(S) + μ(Sᶜ) = μ(S)`.
  have hle : (1 : Mass) ≤
      C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} := by
    calc (1 : Mass) = C.tilted Set.univ := measure_univ.symm
      _ = C.tilted ({ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)}
            ∪ {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)}
            + C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)}ᶜ :=
          measure_union_le _ _
      _ = C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} := by
          rw [hSc, add_zero]
  -- Step 5: squeeze `μ(S) ≤ μ(univ) = 1` against Step 4.
  exact le_antisymm (by
    calc C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)}
        ≤ C.tilted Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ) hle

/-! ### Final theorem `solution`

Chaining the toolkit lemmas in dependency order. The Ville bound on the mesh
is obtained from the rebuilt `ville_maximal` (first principles); the
lintegral-form one-step inequality it needs (`hsuper_lin`) is derived
directly from the M3 donor, so the `MeasureTheory.Supermartingale`
structure (`conv_hsuper`) is not needed in this chain. `lemma_6` is NOT
imported or cited. -/

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
        Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
        (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
          Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
          C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} = 1) := by
  intro Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
  -- Setup: tilted law, measurability, escape-function facts, a.e. finiteness.
  haveI hCt : IsProbabilityMeasure C.tilted :=
    setup_hCt Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd
  have hπmeas : ∀ u : Time,
      Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) :=
    setup_hpiMeas Ω m Y
  have hcoord : ∀ (u : Time) (B : Set Mass), MeasurableSet B →
      MeasurableSet[naturalPast Y u] {ω | Y.process u ω ∈ B} :=
    setup_hcoord Ω m Y
  have hcoordMeas : ∀ u : Time, Measurable[naturalPast Y u] (Y.process u) :=
    setup_hcoordMeas Ω m Y hcoord
  have hAmb : ∀ {u : Time} {E : Set Ω}, MeasurableSet[naturalPast Y u] E → MeasurableSet E :=
    setup_hAmb Ω m Y hπmeas
  have hf_meas : Measurable (fun m : Mass => tiltEscapeFun m) := setup_hfMeas
  have hf_nonneg : ∀ m : Mass, 0 ≤ tiltEscapeFun m := setup_hfNonneg
  have hf_pos : ∀ m : Mass, 0 < tiltEscapeFun m := setup_hfPos
  have hf_le_one : ∀ m : Mass, tiltEscapeFun m ≤ 1 := setup_hfLeOne
  have hf_anti : ∀ {y z : Mass}, y ≤ z → z ≠ ⊤ → tiltEscapeFun z ≤ tiltEscapeFun y :=
    setup_hfAnti
  have hFIN : ∀ t : Time, 0 < t → C.tilted {ω | Y.process t ω = ⊤} = 0 :=
    setup_hFIN Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hcoord
  -- Marginal escape M0.
  have hmarg : ∀ b : Time,
      Tendsto (fun t : Time => C.tilted {ω | Y.process t ω ≤ (b : Mass)}) atTop (nhds 0) :=
    m0_hmarg Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hcoord hAmb
  -- Conversion (ENNReal lintegral ↔ Bochner) and mesh integrability.
  have hconv : ∀ (s : Time) (A : Set Ω), MeasurableSet A →
      (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted)
        = ENNReal.ofReal (∫ ω in A, 1 / (1 + (Y.process s ω).toReal) ∂ C.tilted) :=
    conv_hconv Ω m Y C hCt hf_meas hf_nonneg hf_le_one
  have hintZ : ∀ (N k : ℕ) (j : ℕ),
      Integrable (fun ω => tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)) C.tilted :=
    conv_hintZ Ω m Y C hCt hf_meas hf_nonneg hf_le_one
  -- E[f] → 0: continuous time, then along ℕ.
  have hEf : Tendsto (fun t : Time => ∫⁻ ω, ENNReal.ofReal (tiltEscapeFun (Y.process t ω)) ∂ C.tilted) atTop (nhds 0) :=
    ef_hEf Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hmarg hFIN hf_le_one hf_anti
  have hE0 : Tendsto (fun N : ℕ => ∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted) atTop (nhds 0) :=
    ef_hE0 Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hEf hconv
  -- Ville bound on the mesh (rebuilt ville_maximal; one-step inequality from M3).
  have hville : ∀ (b N k r : ℕ),
      (C.tilted {ω | ∃ j ≤ r, tiltEscapeFun ((b : Mass) + 1) ≤ tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)}).toReal
        ≤ (∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted) / tiltEscapeFun ((b : Mass) + 1) := by
    intro b N k r
    have hsuper_lin : ∀ (j : ℕ) (s : Set Ω), MeasurableSet[naturalPast Y ((N : Time) + (j : Time) / 2 ^ k)] s →
        (∫⁻ ω in s, ENNReal.ofReal (tiltEscapeFun (Y.process ((N : Time) + ((j + 1 : ℕ) : Time) / 2 ^ k) ω)) ∂ C.tilted) ≤
        (∫⁻ ω in s, ENNReal.ofReal (tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω)) ∂ C.tilted) := by
      intro j s hs
      have hM3 := Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_supermartingale Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd ((N : Time) + (j : Time) / 2 ^ k) ((1 : Time) / 2 ^ k) s hs
      have hmesh : (N : Time) + (j : Time) / 2 ^ k + (1 : Time) / 2 ^ k = (N : Time) + ((j + 1 : ℕ) : Time) / 2 ^ k := by
        rw [Nat.cast_add, Nat.cast_one, add_div, add_assoc]
      rw [hmesh] at hM3
      exact hM3
    have h := ville_maximal (Ω := Ω) (m := m) (μ := C.tilted)
      (𝓕 := fun j => naturalPast Y ((N : Time) + (j : Time) / 2 ^ k))
      (X := fun j ω => tiltEscapeFun (Y.process ((N : Time) + (j : Time) / 2 ^ k) ω))
      (conv_hqmono Ω m Y N k) (fun j => conv_hqle Ω m Y hπmeas N k j)
      (fun j => (hf_meas.comp (hcoordMeas ((N : Time) + (j : Time) / 2 ^ k))).stronglyMeasurable)
      (fun j => hintZ N k j) (fun j ω => hf_nonneg _)
      hsuper_lin r (lam := tiltEscapeFun ((b : Mass) + 1)) (hf_pos ((b : Mass) + 1))
    simpa only [Nat.cast_zero, zero_div, add_zero] using h
  -- Mesh + dyadic bad set.
  have hmesh : ∀ (b N k : ℕ),
      C.tilted {ω | ∃ j : ℕ, Y.process ((N : Time) + (j : Time) / 2 ^ k) ω ≤ (b : Mass) + 1}
        ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted) / tiltEscapeFun ((b : Mass) + 1)) :=
    mesh_hmesh Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hville hf_anti
  have hbad : ∀ (b N : ℕ),
      C.tilted {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q ∧ Y.process q ω ≤ (b : Mass) + 1}
        ≤ ENNReal.ofReal ((∫ ω, tiltEscapeFun (Y.process (N : Time) ω) ∂ C.tilted) / tiltEscapeFun ((b : Mass) + 1)) :=
    mesh_hbad Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hmesh
  have hdyadicDense : ∀ (t : Time) {δ : Time}, 0 < δ →
      ∃ q : Time, t < q ∧ q < t + δ ∧ ∃ n i : ℕ, q = (i : Time) / 2 ^ n :=
    mesh_hdyadicDense
  -- Passage + Bad-limit + D-null.
  have hpass : ∀ ω : Ω, (∀ t : Time, Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
      ∀ b : ℕ, ∀ N : ℕ,
      (∀ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q → (b : Mass) + 1 < Y.process q ω) →
      ∀ t : Time, (N : Time) ≤ t → (b : Mass) < Y.process t ω :=
    asm_hpass Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hdyadicDense
  have hBadlim : ∀ b : ℕ, Tendsto (fun N : ℕ => C.tilted {ω | ∃ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) ∧ (N : Time) ≤ q ∧ Y.process q ω ≤ (b : Mass) + 1}) atTop (nhds 0) :=
    asm_hBadlim Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hE0 hbad
  obtain ⟨G, hGsub, hGmeas, hGnull⟩ :=
    asm_hRCnull_good Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC
  have hgood'sub : Gᶜ ⊆ {ω | ∀ t : Time, Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))} := by
    intro ω hω
    by_contra h
    exact hω (hGsub h)
  have hgood'meas : MeasurableSet Gᶜ := hGmeas.compl
  have hgood'full : C.tilted Gᶜᶜ = 0 := by simpa using hGnull
  have hDnull : ∀ b : ℕ, C.tilted (⋃ N : ℕ, {ω | ∀ q : Time, (∃ n i : ℕ, q = (i : Time) / 2 ^ n) → (N : Time) ≤ q → (b : Mass) + 1 < Y.process q ω})ᶜ = 0 :=
    asm_hDnull Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hBadlim
  exact asm_final Ω m Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd hRC hCt hpass hDnull Gᶜ hgood'sub hgood'meas hgood'full
