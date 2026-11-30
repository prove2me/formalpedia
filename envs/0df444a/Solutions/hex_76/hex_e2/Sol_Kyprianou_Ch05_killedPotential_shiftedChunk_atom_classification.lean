-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotential_shiftedChunk_atom_classification
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T08:30:57.076982+00:00
-- url     : https://prove2.me/submissions/04d5983c-fa8f-4bc7-9007-4d08d4a09e68

import Mathlib
import Theorems.hex_7f.hex_d4.Thm_Kyprianou_Ch05_finitePositiveLevyMeasureNormalizeV1
import Theorems.hex_34.hex_92.Thm_Kyprianou_Ch05_killedSubordinatorFiniteActivityCharV1
import Theorems.hex_a2.hex_6c.Thm_Kyprianou_Ch05_killedSubordinator_charFun_eq_exp_mul
import Theorems.hex_f9.hex_e2.Thm_levy_foundations_compoundPoissonDriverExists
import Theorems.hex_9a.hex_e0.Thm_levy_foundations_compoundPoissonCharFun
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_e9.hex_49.Thm_Kyprianou_Ch05_killedPotential_shiftedChunk_compoundPoisson_atom_classification
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
import Mathlib.MeasureTheory.Group.Convolution
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
  (Pi (Set.Ioi (0 : Real)) < ⊤ →
    ∀ t : NNReal, ∀ x : Real,
      P {omega : Omega | Y t omega = x} ≠ 0 →
        ∃ l : List Real, (∀ y ∈ l, Pi {y} ≠ 0) ∧
          x = d * (t : Real) + l.sum)
 := by
  intro hfin t x hx
  have hm : ∀ t : NNReal, AEMeasurable (Y t) P :=
    Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1
  by_cases hp : Pi (Set.Ioi (0 : Real)) = 0
  · -- Degenerate case `Pi = 0`: the marginal law is the Dirac mass at `d * t`
    -- (characteristic function from the proved complex Lévy–Khintchine form).
    have hPi0 : Pi = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hunion : (Set.univ : Set Real) = Set.Iic (0 : Real) ∪ Set.Ioi (0 : Real) :=
        Set.Iic_union_Ioi.symm
      refine le_antisymm ?_ zero_le
      rw [hunion]
      refine (measure_union_le _ _).trans ?_
      have h1 : Pi (Set.Iic (0 : Real)) = 0 := hTriplet.2.2.1
      rw [h1, hp, add_zero]
    have hchar : ∀ u : Real, MeasureTheory.charFun (P.map (Y t)) u
        = MeasureTheory.charFun (Measure.dirac (d * (t : Real))) u := by
      intro u
      rw [Kyprianou.Ch05.killedSubordinator_charFun_eq_exp_mul
        P Y death eta d Pi Phi hKilled hTriplet hLaplaceLaw U hPotential t u,
        hPi0, MeasureTheory.charFun_dirac]
      simp only [Measure.restrict_zero, MeasureTheory.lintegral_zero_measure,
        MeasureTheory.integral_zero_measure,
        ENNReal.toReal_zero, mul_zero, neg_zero, zero_add]
      congr 1
      rw [Real.inner_apply]
      push_cast
      ring
    have hLaw0 : P.map (Y t) = Measure.dirac (d * (t : Real)) := by
      haveI : IsProbabilityMeasure (P.map (Y t)) :=
        Measure.isProbabilityMeasure_map (hm t)
      apply Measure.ext_of_charFun
      funext u
      exact hchar u
    have hx2 : (Measure.dirac (d * (t : Real))) {x} ≠ 0 := by
      have hpre : (Y t) ⁻¹' {x} = {omega : Omega | Y t omega = x} := by
        ext ω
        simp
      rw [← hLaw0, Measure.map_apply_of_aemeasurable (hm t) (measurableSet_singleton _), hpre]
      exact hx
    have hdx : d * (t : Real) = x := by
      by_contra hne
      apply hx2
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hne)]
    exact ⟨[], by simp, by simp [hdx]⟩
  · -- Finite activity with at least one jump size: normalize `Pi = r • F`,
    -- transfer the marginal law to a compound-Poisson driver (WillR's route),
    -- and apply the compound-Poisson atom classification.
    obtain ⟨r, F, hr, hF, hScale⟩ := Kyprianou.Ch05.finitePositiveLevyMeasureNormalizeV1 Pi
      hTriplet.2.2.1 hfin (pos_iff_ne_zero.mpr hp)
    letI : IsProbabilityMeasure F := hF
    obtain ⟨O, m, Q, tau, M, hQ, hDriver⟩ :=
      levy_foundations_compoundPoissonDriverExists r hr F
    letI : MeasurableSpace O := m
    letI : IsProbabilityMeasure Q := hQ
    have hCP (t : NNReal) : AEMeasurable (LevyFoundations.compoundPoisson d tau M (t : ℝ)) Q := by
      apply AEMeasurable.of_map_ne_zero
      intro hz
      have hc := levy_foundations_compoundPoissonCharFun hDriver hr d t 0
      rw [hz, MeasureTheory.charFun_zero_measure] at hc
      simp at hc
    have hLaw (t : NNReal) :
        P.map (Y t) = Q.map (LevyFoundations.compoundPoisson d tau M (t : ℝ)) := by
      letI : IsProbabilityMeasure (P.map (Y t)) := Measure.isProbabilityMeasure_map (hm t)
      letI : IsProbabilityMeasure (Q.map (LevyFoundations.compoundPoisson d tau M (t : ℝ))) :=
        Measure.isProbabilityMeasure_map (hCP t)
      apply Measure.ext_of_charFun
      funext u
      rw [Kyprianou.Ch05.killedSubordinatorFiniteActivityCharV1 P Y death eta d Pi Phi
        hKilled hTriplet hLaplaceLaw r F hScale t u,
        levy_foundations_compoundPoissonCharFun hDriver hr d t u]
    have hxQ : Q {omega : O | LevyFoundations.compoundPoisson d tau M (t : ℝ) omega = x} ≠ 0 := by
      have hpre1 : (Y t) ⁻¹' {x} = {omega : Omega | Y t omega = x} := by
        ext ω
        simp
      have hpre2 : (LevyFoundations.compoundPoisson d tau M (t : ℝ)) ⁻¹' {x}
          = {omega : O | LevyFoundations.compoundPoisson d tau M (t : ℝ) omega = x} := by
        ext ω
        simp
      have e3 : Q {omega : O | LevyFoundations.compoundPoisson d tau M (t : ℝ) omega = x}
          = P {omega : Omega | Y t omega = x} := by
        rw [← hpre2, ← Measure.map_apply_of_aemeasurable (hCP t) (measurableSet_singleton _),
          ← hLaw t, Measure.map_apply_of_aemeasurable (hm t) (measurableSet_singleton _), hpre1]
      rw [e3]
      exact hx
    obtain ⟨l, hl, hxl⟩ :=
      Kyprianou.Ch05.killedPotential_shiftedChunk_compoundPoisson_atom_classification
        Q tau M r F hDriver d t x hxQ
    refine ⟨l, fun y hy => ?_, hxl⟩
    have hyF : F {y} ≠ 0 := hl y hy
    have hPi_y : Pi {y} = (r : ENNReal) * F {y} := by
      rw [hScale, Measure.smul_apply, smul_eq_mul]
    rw [hPi_y]
    exact fun h0 => (mul_eq_zero.mp h0).elim
      (fun hr0 => (pos_iff_ne_zero.mp hr) (ENNReal.coe_eq_zero.mp hr0)) (fun hF0 => hyF hF0)
