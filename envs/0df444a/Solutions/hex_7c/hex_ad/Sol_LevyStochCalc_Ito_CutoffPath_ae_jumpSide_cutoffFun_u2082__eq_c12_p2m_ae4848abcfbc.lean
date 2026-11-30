-- Prove2me | solution 1 for LevyStochCalc.Ito.CutoffPath.ae_jumpSide_cutoffFun_u2082__eq_c12_p2m_ae4848abcfbc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:48:49.144859+00:00
-- url     : https://prove2.me/submissions/4ddc484c-1391-4b2e-9d9a-5a3b8838a84f

import Definitions.hex_f7.hex_67.Def_LevyStochCalc_Ito_CutoffGlobalBounds_F000
import Definitions.hex_54.hex_54.Def_LevyStochCalc_Ito_CutoffJumpTransfer_F000
import Definitions.hex_31.hex_56.Def_LevyStochCalc_Ito_JumpFormulaContinuityC12_F000
import Theorems.hex_dc.hex_e4.Thm_LevyStochCalc_Ito_JumpFormula_measurable_zeroExtPos
import Theorems.hex_b8.hex_82.Thm_LevyStochCalc_Ito_JumpSide_stochasticIntegral_eq_neg_setIntegral_of_atoms_zero_spanning
import Theorems.hex_b9.hex_30.Thm_LevyStochCalc_Ito_JumpSplitting_markedPredictable_zeroExtPos_comp_leftLimPathAt
import Theorems.hex_14.hex_2f.Thm_LevyStochCalc_Ito_Stability_lintegral_sq_sub_marked_lt_top
import Theorems.hex_23.hex_74.Thm_LevyStochCalc_Poisson_Compensated_stochasticIntegral_sub
open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal
namespace LevyStochCalc.Ito.JumpFormulaCutoff
open LevyStochCalc.Ito.JumpFormula
variable {n : ℕ} {u : ℝ → (Fin n → ℝ) → ℝ}
end LevyStochCalc.Ito.JumpFormulaCutoff
namespace LevyStochCalc.Ito.CutoffPath
open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Ito.JumpFormula LevyStochCalc.Ito.JumpFormulaCutoff
open LevyStochCalc.Ito.JumpSplitting LevyStochCalc.Ito.JumpSide
open LevyStochCalc.Probability
universe u v
section Transfer
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
omit [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E] in
theorem _root_.solution
    (N : PoissonRandomMeasure P ν) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱN : IsPoissonFiltration N ℱ)
    {coeffs : Setting.JumpDiffusionCoeffs n d E} {Xp : ℝ → Ω → Fin n → ℝ}
    (u : ℝ → (Fin n → ℝ) → ℝ) (hu : IsC12 u)
    (hγ : Measurable fun q : ℝ × (Fin n → ℝ) × E => coeffs.γ q.1 q.2.1 q.2.2)
    {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 0 < m) (hTm : T < 3 * (m : ℝ))
    (hXadapt : ∀ t : ℝ, Measurable[ℱ t] (Xp t))
    (hXleft : ∀ (ω : Ω) (t : ℝ) (j : Fin n),
      ∃ L : ℝ, Tendsto (fun s => Xp s ω j) (𝓝[<] t) (𝓝 L))
    (hmv : Measurable fun p : Ω × ℝ × E =>
      jumpIncrLeft (cutoffFun₂ u (2 * (m : ℝ))) coeffs Xp p.1 p.2.1 p.2.2)
    (hpv : MarkedProgressivelyMeasurable ℱ
      (jumpIncrLeft (cutoffFun₂ u (2 * (m : ℝ))) coeffs Xp))
    (hqv : ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
      (‖jumpIncrLeft (cutoffFun₂ u (2 * (m : ℝ))) coeffs Xp ω s e‖₊ : ℝ≥0∞) ^ 2
        ∂ν ∂volume ∂P < ⊤)
    (hmu : Measurable fun p : Ω × ℝ × E => jumpIncrLeft u coeffs Xp p.1 p.2.1 p.2.2)
    (hpu : MarkedProgressivelyMeasurable ℱ (jumpIncrLeft u coeffs Xp))
    (hqu : ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
      (‖jumpIncrLeft u coeffs Xp ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hCdv : ∀ᵐ ω ∂P, ω ∈ Brownian.Ito.boundedPathSet Xp T m →
      IntegrableOn (fun q : ℝ × E => compensatorDriftIntegrand (cutoffFun₂ u (2 * (m : ℝ)))
          coeffs.γ q.1 (leftLimPathAt Xp q.1 ω) q.2)
        (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E)) (referenceIntensity ν))
    (hCdu : ∀ᵐ ω ∂P, ω ∈ Brownian.Ito.boundedPathSet Xp T m →
      IntegrableOn (fun q : ℝ × E => compensatorDriftIntegrand u
          coeffs.γ q.1 (leftLimPathAt Xp q.1 ω) q.2)
        (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E)) (referenceIntensity ν))
    (hjump : ∀ j : ℕ, ∀ᵐ ω ∂P, ∃ (K : ℕ) (θ : Fin K → ℝ) (ε : Fin K → E), StrictMono θ ∧
      (∀ k, θ k ∈ Set.Ioc (0 : ℝ) T ∧ ε k ∈ spanningSets ν j) ∧
      (∀ g : ℝ × E → ℝ, ∫ p in Set.Ioc (0 : ℝ) T ×ˢ spanningSets ν j, g p ∂(N.N ω)
        = ∑ k : Fin K, g (θ k, ε k)) ∧
      ∀ k : Fin K,
        Xp (θ k) ω
          = leftLimPathAt Xp (θ k) ω + coeffs.γ (θ k) (leftLimPathAt Xp (θ k) ω) (ε k)) :
    ∀ᵐ ω ∂P, ω ∈ Brownian.Ito.boundedPathSet Xp T m →
      Compensated.stochasticIntegral N ℱ hℱN
            (jumpIncrLeft (cutoffFun₂ u (2 * (m : ℝ))) coeffs Xp) hmv hpv hqv T ω
          + ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E),
              compensatorDriftIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.γ q.1
                (leftLimPathAt Xp q.1 ω) q.2 ∂(referenceIntensity ν)
        = Compensated.stochasticIntegral N ℱ hℱN (jumpIncrLeft u coeffs Xp) hmu hpu hqu T ω
          + ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E),
              compensatorDriftIntegrand u coeffs.γ q.1 (leftLimPathAt Xp q.1 ω) q.2
                ∂(referenceIntensity ν) := by
  classical
  set Ψ : Ω → ℝ → E → ℝ := fun ω s e =>
    jumpIncrLeft (cutoffFun₂ u (2 * (m : ℝ))) coeffs Xp ω s e - jumpIncrLeft u coeffs Xp ω s e
    with hΨdef
  have hvC : IsC12 (cutoffFun₂ u (2 * (m : ℝ))) := isC12_cutoffFun₂ hu _
  have hms : Measurable fun p : Ω × ℝ × E => Ψ p.1 p.2.1 p.2.2 := hmv.sub hmu
  have hps : MarkedProgressivelyMeasurable ℱ Ψ := markedProgressivelyMeasurable_sub hpv hpu
  have hqs : ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
      (‖Ψ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤ :=
    fun T' hT' => LevyStochCalc.Ito.Stability.lintegral_sq_sub_marked_lt_top hmv hmu
      (hqv T' hT') (hqu T' hT')
  have hpred : MarkedPredictable ℱ ν (zeroExtPos Ψ) :=
    markedPredictable_zeroExtPos_comp_leftLimPathAt Xp ℱ hXadapt
      (fun ω t _ j => hXleft ω t j)
      (F := fun s y e => (cutoffFun₂ u (2 * (m : ℝ)) s (y + coeffs.γ s y e)
          - cutoffFun₂ u (2 * (m : ℝ)) s y) - (u s (y + coeffs.γ s y e) - u s y))
      ((measurable_stateIncr hvC.continuous hγ).sub (measurable_stateIncr hu.continuous hγ))
  have hatoms : ∀ᵐ ω ∂P, ω ∈ Brownian.Ito.boundedPathSet Xp T m → ∀ j : ℕ,
      ∫ q in Set.Ioc (0 : ℝ) T ×ˢ spanningSets ν j, zeroExtPos Ψ ω q.1 q.2 ∂(N.N ω) = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ω ∈ Brownian.Ito.boundedPathSet Xp T m →
        ∫ q in Set.Ioc (0 : ℝ) T ×ˢ spanningSets ν j, zeroExtPos Ψ ω q.1 q.2
          ∂(N.N ω) = 0 := by
      refine MeasureTheory.ae_all_iff.mpr fun j => ?_
      filter_upwards [ae_setIntegral_jumpIncrement_sub_eq_zero coeffs N Xp (spanningSets ν j)
        u hm hTm (hjump j)
        (Filter.Eventually.of_forall fun ω t i => hXleft ω t i)]
        with ω hω hG
      refine Eq.trans ?_ (hω hG)
      refine setIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_spanningSets ν j))
        fun q hq => ?_
      exact zeroExtPos_of_pos Ψ ω hq.1.1 q.2
    filter_upwards [hall] with ω hω hG j
    exact hω j hG
  have hpt : ∀ (ω : Ω), ω ∈ Brownian.Ito.boundedPathSet Xp T m →
      ∀ q : ℝ × E, q ∈ Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E) →
        zeroExtPos Ψ ω q.1 q.2
          = compensatorDriftIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.γ q.1
              (leftLimPathAt Xp q.1 ω) q.2
            - compensatorDriftIntegrand u coeffs.γ q.1 (leftLimPathAt Xp q.1 ω) q.2 := by
    intro ω hG q hq
    rw [zeroExtPos_of_pos Ψ ω hq.1.1 q.2]
    exact jumpIncrement_sub_eq_compensatorDrift_sub_of_boundedPath u hm hTm hG hq.1
      (fun i => hXleft ω q.1 i) q.2
  have hint : ∀ᵐ ω ∂P, ω ∈ Brownian.Ito.boundedPathSet Xp T m →
      IntegrableOn (fun q : ℝ × E => zeroExtPos Ψ ω q.1 q.2)
        (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E)) (referenceIntensity ν) := by
    filter_upwards [hCdv, hCdu] with ω h1 h2 hG
    exact ((h1 hG).sub (h2 hG)).congr_fun (fun q hq => (hpt ω hG q hq).symm)
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hmainΨ := stochasticIntegral_eq_neg_setIntegral_of_atoms_zero_spanning N ℱ hℱN
    (zeroExtPos Ψ) (measurable_zeroExtPos hms) (markedProgressivelyMeasurable_zeroExtPos hps)
    (energy_zeroExtPos_lt_top hqs) hpred (fun ω s e hs => zeroExtPos_of_nonpos Ψ ω hs e) hT
    (Brownian.Ito.boundedPathSet Xp T m) hint hatoms
  have hze := compensated_zeroExtPos_congr N ℱ hℱN Ψ hms hps hqs hT
  have hsub := stochasticIntegral_sub N hℱN hmv hmu hpv hpu hqv hqu hms hps hqs hT
  filter_upwards [hmainΨ, hze, hsub, hCdv, hCdu] with ω h1 h2 h3 h4 h5 hG
  have hI : ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E), zeroExtPos Ψ ω q.1 q.2
        ∂(referenceIntensity ν)
      = (∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E),
          compensatorDriftIntegrand (cutoffFun₂ u (2 * (m : ℝ))) coeffs.γ q.1
            (leftLimPathAt Xp q.1 ω) q.2 ∂(referenceIntensity ν))
        - ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E),
            compensatorDriftIntegrand u coeffs.γ q.1 (leftLimPathAt Xp q.1 ω) q.2
              ∂(referenceIntensity ν) := by
    rw [← integral_sub (h4 hG) (h5 hG)]
    exact setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
      fun q hq => hpt ω hG q hq
  rw [h1 hG, hI] at h2
  linarith [h2, h3]
end Transfer
end LevyStochCalc.Ito.CutoffPath
