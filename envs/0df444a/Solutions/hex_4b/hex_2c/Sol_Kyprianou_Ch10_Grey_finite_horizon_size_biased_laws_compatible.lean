-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.finite_horizon_size_biased_laws_compatible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:52:08.956404+00:00
-- url     : https://prove2.me/submissions/e8dbc3e1-d650-4b06-97d1-768908359554

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (ρ : ℝ) (x : Time) (hx : 0 < x) (F : Filtration Time m)
    (h : OriginalLawMartingaleClause Y F ρ x) :
    let Q := fun t => (Y.law x).withDensity (populationDensity Y ρ x t)
    (∀ t : Time, IsProbabilityMeasure (Q t)) ∧
      ∀ (s t : Time), s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A → Q t A = Q s A := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let M := fun (t : Time) (w : Ω) => Real.exp (ρ * (t : ℝ)) * (Y.process t w).toReal
  let Q := fun t => P.withDensity (populationDensity Y ρ x t)
  have hM : Martingale M F P := h
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hNonneg (t : Time) (w : Ω) : 0 ≤ M t w / (x : ℝ) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) hxR.le
  have hEval (t : Time) (A : Set Ω) (hA : MeasurableSet A) :
      Q t A = ENNReal.ofReal ((∫ w in A, M t w ∂P) / (x : ℝ)) := by
    rw [show Q t = P.withDensity (populationDensity Y ρ x t) from rfl,withDensity_apply _ hA]
    change (∫⁻ w in A, ENNReal.ofReal (M t w / (x : ℝ)) ∂P) = _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((hM.integrable t).div_const (x : ℝ)).restrict)
      (Eventually.of_forall (hNonneg t)),integral_div]
  have hInit : Y.process 0 =ᵐ[P] (fun _ => (x : Mass)) := by
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (Y.measurable_coordinate 0) measurable_const)).mpr
    exact Y.starts_at x
  have hI0 : (∫ w, M 0 w ∂P) = (x : ℝ) := by
    rw [show (∫ w, M 0 w ∂P) = ∫ _ : Ω, (x : ℝ) ∂P from integral_congr_ae (by
      filter_upwards [hInit] with w hw
      simp [M,hw])]
    simp
  have hCons (s t : Time) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[F s] A) : Q t A = Q s A := by
    rw [hEval t A (F.le s A hA),hEval s A (F.le s A hA),hM.setIntegral_eq hst hA]
  refine ⟨?_,hCons⟩
  intro t
  refine ⟨?_⟩
  change Q t Set.univ = 1
  rw [hCons 0 t zero_le Set.univ MeasurableSet.univ,hEval 0 Set.univ MeasurableSet.univ,
    Measure.restrict_univ,hI0,div_self hxR.ne',ENNReal.ofReal_one]
