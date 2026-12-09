-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_13_v3_s3_laplace_at_x
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T06:44:23.724761+00:00
-- url     : https://prove2.me/submissions/208102e2-7156-49cd-89c5-e0b56a39b86f

-- S3 child (901660d4) via the D3-01 citation route (Paul's switch, 2026-12-09 14:09 PST).
-- The from-scratch route is abandoned; S3b+S3c arrive Proved via D3-01 (N-35).
-- Design: hI (phi = sizeBiasedImmigration) inside the child; P0 from Fam fields;
-- 0 < t via f334428b (conditionedLaplace = withDensity integral) + D3-01;
-- t = 0 via twin_s13's s13_t_zero argument inlined (twin is local, not imported).
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
import Theorems.hex_f3.hex_34.Thm_Kyprianou_Ch10_Grey_population_conditioned_laplace_on_history
import Theorems.hex_15.hex_7c.Thm_Kyprianou_Ch10_Grey_size_biased_cbi_laplace_positive_start
import Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity sizeBiasedImmigration)

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
      ∀ Fam : Kyprianou.Ch10.Round21.TiltedFamily Y ρ x,
      ∀ (I : Immigration.Parameters) (uR : ℝ → Time → ℝ),
        Mechanism.HasCumulantODE uR T →
        (∀ (x t θ : Time),
          laplace Y x t θ =
            expNegMass (Real.toNNReal (uR (t : ℝ) θ)) (x : Mass)) →
        (∀ θ : Time, 0 < θ →
          Immigration.phi I θ =
            ENNReal.ofReal
              (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                (θ : ℝ) - ρ)) →
        ∀ (t θ : Time),
          (∫⁻ ω, expNegMass θ (Y.process t ω) ∂ Fam.law.tilted) =
            expNegMass (Real.toNNReal (uR (t : ℝ) θ)) (x : Mass) *
              Immigration.expNegExtended
                (∫⁻ s in Set.Icc (0 : ℝ) (t : ℝ),
                  Immigration.phi I
                    (Real.toNNReal (uR ((t - Real.toNNReal s : Time) : ℝ) θ)) ∂
                    (volume : Measure ℝ)) := by
  intro Ω m Y T ρ hBr hPM hCad hkill hSlope hρ0 x hx Fam I uR hODE hLap hphi2 t θ
  -- hI : phi = sizeBiasedImmigration at every θ (D3-01's hypothesis).
  -- θ > 0 via hphi2 + ae806a23; θ = 0 via the kernel computation.
  have hI : ∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ := by
    intro θ
    by_cases hθ0 : θ = 0
    · subst hθ0
      have hker : ∀ z : Time, Immigration.kernel (0 : Time) z = 0 := by
        intro z
        simp [Immigration.kernel]
      have hphi0 : Immigration.phi I 0 = 0 := by
        simp [Immigration.phi, hker]
      have hsbi0 : sizeBiasedImmigration T 0 = 0 := by
        simp [sizeBiasedImmigration, hker]
      exact hphi0.trans hsbi0.symm
    · have hθ : 0 < θ := lt_of_le_of_ne (show (0 : Time) ≤ θ from zero_le) (Ne.symm hθ0)
      exact (hphi2 θ hθ).trans
        (Kyprianou.Ch10.Grey.size_biased_immigration_equals_derivative_gap
          T ρ hSlope θ hθ).symm
  -- P0 : the tilted family descends to a population conditioning (Fam fields).
  have hP0 : IsPopulationConditioning Y ρ x Fam.law := by
    refine ⟨Fam.law_original, Fam.law_filtration, ?_⟩
    intro t A ht hA
    rw [Fam.law_filtration] at hA
    rw [Fam.law_agrees t A hA, Fam.density t A hA]
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from zero_le) with ht0 | htpos
  · -- t = 0: twin_s13's s13_t_zero argument, inlined verbatim.
    subst ht0
    -- The one-time event, ambient-measurable as a coordinate preimage.
    have hA_meas : MeasurableSet {ω | Y.process (0 : Time) ω = (x : Mass)} :=
      (Y.measurable_coordinate 0) (measurableSet_singleton _)
    -- The same event in the natural past at 0: comap + evaluation at ⟨0, _⟩.
    have hA_nat : MeasurableSet[naturalPast Y 0]
        {ω | Y.process (0 : Time) ω = (x : Mass)} :=
      ⟨{f : {t : Time // t ≤ (0 : Time)} → Mass | f ⟨0, le_refl 0⟩ = (x : Mass)},
       measurable_pi_apply (⟨0, le_refl 0⟩ : {t : Time // t ≤ (0 : Time)})
         (measurableSet_singleton _), rfl⟩
    -- The density at t=0 is 1 on the event (exp 0 = 1, x/x = 1).
    have hdens : ∀ ω ∈ {ω | Y.process (0 : Time) ω = (x : Mass)},
        populationDensity Y ρ x 0 ω = 1 := by
      intro ω hω
      have hY : Y.process (0 : Time) ω = (x : Mass) := hω
      have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      have h1 : Real.exp (ρ * ((0 : Time) : ℝ)) = 1 := by simp
      have h2 : ENNReal.toReal ((x : Mass)) = (x : ℝ) := by simp
      show ENNReal.ofReal (Real.exp (ρ * ((0 : Time) : ℝ)) *
          (Y.process (0 : Time) ω).toReal / (x : ℝ)) = 1
      rw [hY, h1, h2, one_mul, div_self hx0, ENNReal.ofReal_one]
    -- Hence the tilted law gives the event mass 1 (law_agrees + density + starts_at).
    have hA_tilted : Fam.law.tilted {ω | Y.process (0 : Time) ω = (x : Mass)} = 1 := by
      rw [Fam.law_agrees 0 _ hA_nat, Fam.density 0 _ hA_nat,
        setLIntegral_congr_fun hA_meas (fun ω hω => hdens ω hω),
        setLIntegral_const, Y.starts_at x, mul_one]
    -- The tilted law is a probability measure (mass-one field of the family).
    have hprob : IsProbabilityMeasure Fam.law.tilted := ⟨Fam.law_conditioned⟩
    -- So `Y_0 = x` tilted-a.s.
    have hAE : ∀ᵐ ω ∂ Fam.law.tilted, Y.process (0 : Time) ω = (x : Mass) := by
      rw [ae_iff]
      have hcompl : {ω | ¬ Y.process (0 : Time) ω = (x : Mass)}
          = {ω | Y.process (0 : Time) ω = (x : Mass)}ᶜ := by ext ω; simp
      rw [hcompl, measure_compl hA_meas (measure_ne_top _ _),
        hA_tilted, Fam.law_tilted_univ]
      simp
    -- The LHS collapses to the constant value on the event.
    have hLHS : (∫⁻ ω, expNegMass θ (Y.process (0 : Time) ω) ∂ Fam.law.tilted)
        = expNegMass θ (x : Mass) := by
      calc (∫⁻ ω, expNegMass θ (Y.process (0 : Time) ω) ∂ Fam.law.tilted)
          = ∫⁻ _, expNegMass θ (x : Mass) ∂ Fam.law.tilted :=
            lintegral_congr_ae (hAE.mono fun ω hω => by
              show expNegMass θ (Y.process (0 : Time) ω) = expNegMass θ (x : Mass)
              rw [hω])
        _ = expNegMass θ (x : Mass) := by
            rw [lintegral_const, Fam.law_tilted_univ, mul_one]
    -- The ODE initial condition: `uR 0 θ = θ`.
    have hu0 : uR ((0 : Time) : ℝ) θ = (θ : ℝ) := by
      simpa using hODE.1 θ
    -- The immigration integral is over a single point, hence 0.
    have hInt0 : (∫⁻ s in Set.Icc (0 : ℝ) ((0 : Time) : ℝ),
          Immigration.phi I
            (Real.toNNReal (uR (((0 : Time) - Real.toNNReal s : Time) : ℝ) θ)) ∂
            (volume : Measure ℝ)) = 0 := by
      have hIcc : Set.Icc (0 : ℝ) ((0 : Time) : ℝ) = {(0 : ℝ)} := by
        simp [Set.Icc_self]
      rw [hIcc, lintegral_singleton, Real.volume_singleton, mul_zero]
    -- `expNegExtended 0 = 1`.
    have hexp : Immigration.expNegExtended 0 = 1 := by
      simp [Immigration.expNegExtended]
    rw [hLHS, hu0, Real.toNNReal_coe, hInt0, hexp, mul_one]
  · -- 0 < t: f334428b turns the tilted integral into the withDensity integral,
    -- and D3-01 discharges exactly that integral (RHS identical modulo u ↔ uR).
    have hS3a : (∫⁻ ω, expNegMass θ (Y.process t ω) ∂ Fam.law.tilted)
        = ∫⁻ w, expNegMass θ (Y.process t w) ∂
            (Y.law x).withDensity (populationDensity Y ρ x t) :=
      Kyprianou.Ch10.Grey.population_conditioned_laplace_on_history
        Y ρ x Fam.law hP0 t θ htpos
    rw [hS3a]
    exact Kyprianou.Ch10.Grey.size_biased_cbi_laplace_positive_start
      Y T uR hODE hLap hkill ρ hSlope hρ0 I hI x t θ hx
