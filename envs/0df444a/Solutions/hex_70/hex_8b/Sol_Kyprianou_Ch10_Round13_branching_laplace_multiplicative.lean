-- Prove2me | solution 1 for Kyprianou.Ch10.Round13.branching_laplace_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:30:08.807599+00:00
-- url     : https://prove2.me/submissions/b3e6814c-484c-4af3-bbfb-f9a177a020cf

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

namespace Kyprianou.Ch10.Round13

/-- A finite measure is sigma-finite: the constant family of the whole space
spans the space and every member has finite measure.  This is the finiteness
fact that Tonelli's theorem needs for the product of the two original laws. -/
theorem sigmaFinite_of_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : IsFiniteMeasure μ) : SigmaFinite μ := by
  refine ⟨⟨fun _ => Set.univ, fun _ => Set.mem_univ _, fun _ => h.measure_univ_lt_top, ?_⟩⟩
  exact Set.ext (fun x => by simp)

/-- The extended exponential kernel factors over a sum of masses: it is the
Laplace kernel of an independent sum, including at infinite mass. -/
theorem expNegMass_add_mul (theta : Time) (m1 m2 : Mass) :
    expNegMass theta (m1 + m2) = expNegMass theta m1 * expNegMass theta m2 := by
  by_cases h1 : m1 = (⊤ : Mass)
  · subst h1
    simp [expNegMass]
  by_cases h2 : m2 = (⊤ : Mass)
  · subst h2
    simp [expNegMass]
  have hne : m1 + m2 ≠ (⊤ : Mass) := ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  have hsplit : -((theta : ℝ) * (m1 + m2).toReal) =
      -((theta : ℝ) * m1.toReal) + -((theta : ℝ) * m2.toReal) := by
    rw [ENNReal.toReal_add h1 h2]
    ring
  have hL : expNegMass theta (m1 + m2) =
      ENNReal.ofReal (Real.exp (-((theta : ℝ) * (m1 + m2).toReal))) := by
    unfold expNegMass
    rw [if_neg hne]
  have hR : expNegMass theta m1 * expNegMass theta m2 =
      ENNReal.ofReal (Real.exp (-((theta : ℝ) * m1.toReal))) *
        ENNReal.ofReal (Real.exp (-((theta : ℝ) * m2.toReal))) := by
    unfold expNegMass
    rw [if_neg h1, if_neg h2]
  rw [hL, hR, hsplit, Real.exp_add, ENNReal.ofReal_mul] <;> positivity

/-- The extended exponential kernel is a measurable function of the mass. -/
theorem measurable_expNegMass (theta : Time) : Measurable (expNegMass theta) := by
  have hmul : Measurable (fun m : Mass => (-(theta : ℝ)) * m.toReal) :=
    measurable_const.mul ENNReal.measurable_toReal
  have hneg : Measurable (fun m : Mass => -((theta : ℝ) * m.toReal)) := by
    simpa [neg_mul] using hmul
  have hfin : Measurable (fun m : Mass => ENNReal.ofReal (Real.exp (-((theta : ℝ) * m.toReal)))) := by
    exact ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hneg)
  have htop : MeasurableSet {m : Mass | m = (⊤ : Mass)} := by
    simpa using MeasurableSet.singleton (⊤ : Mass)
  exact Measurable.ite htop measurable_const hfin

/-- Addition of extended masses is measurable. -/
theorem measurable_ennreal_add : Measurable (fun p : Mass × Mass => p.1 + p.2) := by
  have hnn : Measurable (fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2) := by
    rw [← measurable_coe_nnreal_real_iff]
    exact Measurable.add (Measurable.coe_nnreal_real measurable_fst)
      (Measurable.coe_nnreal_real measurable_snd)
  refine ENNReal.measurable_of_measurable_nnreal_nnreal (f := fun p : Mass × Mass => p.1 + p.2) ?_ ?_ ?_
  · simp only [← ENNReal.coe_add]
    exact measurable_coe_nnreal_ennreal_iff.mpr hnn
  · have h2 : ∀ r : ℝ≥0, (⊤ : Mass) + (r : Mass) = (⊤ : Mass) := by
      intro r
      simp
    simp only [h2]
    exact measurable_const
  · have h3 : ∀ r : ℝ≥0, (r : Mass) + (⊤ : Mass) = (⊤ : Mass) := by
      intro r
      simp
    simp only [h3]
    exact measurable_const

end Kyprianou.Ch10.Round13

/-- The Laplace transform of a branching population factors in the initial
mass: the branching law is an independent sum, its extended exponential
kernel factors, and Tonelli turns the double integral into a product. -/
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Kyprianou.Ch10.HasBranching Y →
      ∀ (t θ x y : Kyprianou.Ch10.Time),
        Kyprianou.Ch10.laplace Y (x + y) t θ =
          Kyprianou.Ch10.laplace Y x t θ * Kyprianou.Ch10.laplace Y y t θ := by
  intro Ω _ Y hB t θ x y
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsProbabilityMeasure (Y.law y) := Y.probability y
  haveI : SigmaFinite (Y.law x) :=
    Kyprianou.Ch10.Round13.sigmaFinite_of_finite (Y.law x) (by infer_instance)
  haveI : SigmaFinite (Y.law y) :=
    Kyprianou.Ch10.Round13.sigmaFinite_of_finite (Y.law y) (by infer_instance)
  have hmeas : Measurable (fun ω : Ω => Kyprianou.Ch10.expNegMass θ (Y.process t ω)) :=
    (Kyprianou.Ch10.Round13.measurable_expNegMass θ).comp (Y.measurable_coordinate t)
  have hsum : Measurable (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2) :=
    Kyprianou.Ch10.Round13.measurable_ennreal_add.comp
      ((Y.measurable_coordinate t).prodMap (Y.measurable_coordinate t))
  have hprod :
      Measurable (fun z : Ω × Ω => Kyprianou.Ch10.expNegMass θ (Y.process t z.1 + Y.process t z.2)) :=
    (Kyprianou.Ch10.Round13.measurable_expNegMass θ).comp hsum
  calc
    Kyprianou.Ch10.laplace Y (x + y) t θ
        = MeasureTheory.lintegral (Y.law (x + y))
            (fun a => Kyprianou.Ch10.expNegMass θ (Y.process t a)) := rfl
    _ = MeasureTheory.lintegral (Kyprianou.Ch10.transition Y t (x + y))
            (fun a => Kyprianou.Ch10.expNegMass θ a) := by
        symm
        exact MeasureTheory.lintegral_map (Kyprianou.Ch10.Round13.measurable_expNegMass θ)
          (Y.measurable_coordinate t)
    _ = MeasureTheory.lintegral ((Y.law x).prod (Y.law y))
            (fun z => Kyprianou.Ch10.expNegMass θ (Y.process t z.1 + Y.process t z.2)) := by
        rw [hB t x y]
        exact MeasureTheory.lintegral_map (Kyprianou.Ch10.Round13.measurable_expNegMass θ) hsum
    _ = MeasureTheory.lintegral (Y.law x)
            (fun z1 => MeasureTheory.lintegral (Y.law y)
              (fun z2 => Kyprianou.Ch10.expNegMass θ (Y.process t z1 + Y.process t z2))) := by
        have hp : AEMeasurable
            (fun z : Ω × Ω => Kyprianou.Ch10.expNegMass θ (Y.process t z.1 + Y.process t z.2))
            ((Y.law x).prod (Y.law y)) := hprod.aemeasurable
        exact MeasureTheory.lintegral_prod _ hp
    _ = MeasureTheory.lintegral (Y.law x)
            (fun z1 => MeasureTheory.lintegral (Y.law y)
              (fun z2 => Kyprianou.Ch10.expNegMass θ (Y.process t z1)
                * Kyprianou.Ch10.expNegMass θ (Y.process t z2))) := by
        congr 1
        funext z1
        congr 1
        funext z2
        exact Kyprianou.Ch10.Round13.expNegMass_add_mul θ (Y.process t z1) (Y.process t z2)
    _ = MeasureTheory.lintegral (Y.law x)
            (fun z1 => Kyprianou.Ch10.expNegMass θ (Y.process t z1))
        * MeasureTheory.lintegral (Y.law y)
            (fun z2 => Kyprianou.Ch10.expNegMass θ (Y.process t z2)) := by
        exact MeasureTheory.lintegral_lintegral_mul hmeas.aemeasurable hmeas.aemeasurable
    _ = Kyprianou.Ch10.laplace Y x t θ * Kyprianou.Ch10.laplace Y y t θ := rfl
