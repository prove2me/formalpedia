-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_13_v3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T07:53:13.722102+00:00
-- url     : https://prove2.me/submissions/80dbb6c7-ff6d-433c-8c2c-5e80ba33e80e

-- SKETCH for `Kyprianou.Ch10.Draft.result_10_13_v3` (a42e5ebe).
-- P0–P4 skeleton + P5 = S3 child application (D3-01 route, child
-- `result_10_13_v3_s3_laplace_at_x`, 901660d4). Pattern: twin13
-- (`existsC/twin13/solution_10_13_pathspace.lean`, SKETCH_ACCEPTED f1318fd2).
-- I + both phi clauses come from A-10 (2878bef4, Proved; its path-space B
-- and uR are discarded); u comes from hIdent's uR (NOT A-10's uR: A-10 gives
-- HasCumulantODE but not the Omega Laplace identity). The Omega-side B is
-- assembled here; its starts_at at x adapts twin_s13's hA_tilted argument
-- inline (local twin, not a platform module).
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
import Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet
import Theorems.hex_21.hex_58.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_triplet
import Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
import Theorems.hex_f3.hex_34.Thm_Kyprianou_Ch10_Grey_population_conditioned_laplace_on_history
import Theorems.hex_90.hex_16.Thm_Kyprianou_Ch10_Draft_result_10_13_v3_s3_laplace_at_x
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
      ∀ Fam : Kyprianou.Ch10.Round21.TiltedFamily Y ρ x,
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw Ω)
          (u : Time → Time → Time),
          Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y ρ x Fam.law ∧
          Fam.law.tilted Set.univ = 1 ∧
          B.state = Y.process ∧
          B.original x = Fam.law.tilted ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          ∀ (t θ : Time),
            (∫⁻ ω, expNegMass θ (B.state t ω) ∂ B.original x) =
              expNegMass (u t θ) (x : Mass) *
                Immigration.expNegExtended
                  (∫⁻ s in Set.Icc (0 : ℝ) (t : ℝ),
                    Immigration.phi I (u (t - Real.toNNReal s) θ) ∂
                      (volume : Measure ℝ)) := by
  intro Ω m
  letI mΩ : MeasurableSpace Ω := m
  intro Y T ρ hBranch hMarkov hCadlag hIdent hkill hSlope hρ0 x hx Fam
  -- P3a: the cumulant from the identified mechanism (hIdent's uR).
  have hIdentCopy := hIdent
  obtain ⟨uR, huODE, huLap⟩ := hIdentCopy
  -- P2: immigration triplet + BOTH phi clauses from A-10; discard its
  -- path-space B and its uR (the Omega Laplace identity comes from hIdent).
  obtain ⟨I, _Bpath, _uR_A10, _huODE_A10, _hBstate, _hdrift, _hjumps, hphi1, hphi2,
    _hLapPath, _hmap⟩ :=
    Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet
      Ω m Y T ρ hBranch hMarkov hCadlag hIdent hkill hSlope hρ0
  -- P3: the Time-valued cumulant.
  let u : Time → Time → Time := fun t θ => Real.toNNReal (uR (t : ℝ) θ)
  -- P0: Fam.law satisfies IsPopulationConditioning (twin_s78 pattern).
  have hP0 : Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y ρ x Fam.law := by
    refine ⟨Fam.law_original, Fam.law_filtration, ?_⟩
    intro t A ht hA
    rw [Fam.law_filtration] at hA
    rw [Fam.law_agrees t A hA, Fam.density t A hA]
  -- P1: mass one.
  have hP1 : Fam.law.tilted Set.univ = 1 := Fam.law_conditioned
  -- P4: the Omega-side CBI candidate (tilted at x, original law elsewhere).
  let B : Immigration.CBIRaw Ω :=
    { state := Y.process
      original := fun y => if y = x then Fam.law.tilted else Y.law y
      original_probability := by
        intro y
        by_cases hy : y = x
        · subst y
          rw [if_pos rfl]
          exact ⟨Fam.law_conditioned⟩
        · rw [if_neg hy]
          exact Y.probability y
      coordinate_measurable := fun t => Y.measurable_coordinate t
      starts_at := by
        intro y
        by_cases hy : y = x
        · subst y
          rw [if_pos rfl]
          -- The tilted law gives {Y_0 = x} mass 1 (twin_s13 hA_tilted, inline).
          have hA_meas : MeasurableSet {ω | Y.process (0 : Time) ω = (x : Mass)} :=
            (Y.measurable_coordinate 0) (measurableSet_singleton _)
          have hA_nat : MeasurableSet[naturalPast Y 0]
              {ω | Y.process (0 : Time) ω = (x : Mass)} :=
            ⟨{f : {t : Time // t ≤ (0 : Time)} → Mass | f ⟨0, le_refl 0⟩ = (x : Mass)},
             measurable_pi_apply (⟨0, le_refl 0⟩ : {t : Time // t ≤ (0 : Time)})
               (measurableSet_singleton _), rfl⟩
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
          rw [Fam.law_agrees 0 _ hA_nat, Fam.density 0 _ hA_nat,
            setLIntegral_congr_fun hA_meas (fun ω hω => hdens ω hω),
            setLIntegral_const, Y.starts_at x, mul_one]
        · rw [if_neg hy]
          exact Y.starts_at y }
  have hBstate : B.state = Y.process := rfl
  have hBorig : B.original x = Fam.law.tilted := if_pos rfl
  refine ⟨I, B, u, hP0, hP1, hBstate, hBorig, hphi1, hphi2, ?_⟩
  -- P5: Laplace-at-x = the S3 child applied to (uR, huODE, huLap, hphi2).
  intro t θ
  rw [hBstate, hBorig]
  exact Kyprianou.Ch10.Draft.result_10_13_v3_s3_laplace_at_x Ω m Y T ρ
    hBranch hMarkov hCadlag hkill hSlope hρ0 x hx Fam I uR huODE huLap hphi2 t θ
