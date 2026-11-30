-- Prove2me | solution 1 for MeasureTheory.Submartingale.rightCont_iSup_ofReal_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:18:42.470353+00:00
-- url     : https://prove2.me/submissions/fae32995-622c-427e-8a5a-8b71e33b11d9

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted
import Theorems.hex_7b.hex_ea.Thm_ENNReal_ofReal_smul
import Theorems.hex_46.hex_08.Thm_ProbabilityTheory_maximal_ineq_ennreal
import Theorems.hex_6c.hex_1c.Thm_ProbabilityTheory_measurable_iSup_of_rightContinuous
open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]
variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
theorem solution (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) ≠ ∞ := by
  let supY (ω : Ω) := ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  have hmY : Measurable supY := by
    have : supY = ⨆ i : Set.Iic n, (fun ω => ENNReal.ofReal (Y i ω)) := by ext; simp [supY]
    rw [this]
    refine measurable_iSup_of_rightContinuous (fun ω => ?_) fun t => ?_
    · refine fun a => ((hY_cont ω).continuous_comp ENNReal.continuous_ofReal a).comp ?_ ?_
      · exact continuous_subtype_val.continuousWithinAt
      · exact fun x => by simp
    · exact Measurable.ennreal_ofReal (hmeasY t)
  change P {ω | ¬supY ω ≠ ∞} = 0
  push Not
  convert Antitone.measure_iInter (s := fun ε : ℝ≥0 ↦ {ω | (ε : ℝ≥0∞) ≤ supY ω}) ?_ ?_ ?_
  · apply Set.ext
    intro ω
    change supY ω = ⊤ ↔ ω ∈ ⋂ ε : ℝ≥0, {ω | (ε : ℝ≥0∞) ≤ supY ω}
    rw [Set.mem_iInter]
    change supY ω = ⊤ ↔ ∀ ε : ℝ≥0, (ε : ℝ≥0∞) ≤ supY ω
    constructor
    · simp +contextual
    · apply ENNReal.eq_top_of_forall_nnreal_le
  · symm
    erw [← le_bot_iff]
    calc
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
        gcongr with ε
        refine le_iInf fun hε0 ↦ ?_
        rw [ENNReal.ofReal_smul, le_inv_smul_iff_of_pos hε0, ENNReal.le_ofReal_iff_toReal_le]
        · simp only [Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
          exact maximal_ineq_ennreal hsub hnonneg ε n hY_cont
        · finiteness
        · exact setIntegral_nonneg (measurableSet_le measurable_const hmY) fun ω _ ↦ hnonneg n ω
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω, Y n ω ∂P) := by
        gcongr with ε hε0
        · exact .of_forall (hnonneg n)
        · exact hsub.integrable n
        · exact P.restrict_le_self
      _ = 0 := by
        apply iInf_eq_of_tendsto
        · intro ε₁ ε₂ h
          refine le_iInf fun hε₁ ↦ ?_
          simp only [iInf_pos (hε₁.trans_le h)]
          gcongr
          exact integral_nonneg (hnonneg n)
        · convert (ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).smul_const
            (∫ ω, Y n ω ∂P))).congr' ?_
          · simp
          · filter_upwards [eventually_gt_atTop 0] with ε hε0
            simp [hε0]
  · exact Set.monotone_preimage.comp_antitone ENNReal.coe_mono.Ici
  · exact fun r ↦ (measurableSet_le measurable_const hmY).nullMeasurableSet
  · use 0; finiteness
