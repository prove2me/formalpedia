-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_conditional_mgf_factor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:00.303717+00:00
-- url     : https://prove2.me/submissions/a23be6a5-65c9-48ff-a38f-f298bf647eff

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_df.hex_ec.Thm_Kyprianou_Ch08_StageB_sourceRestrictedFutureProductV1
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GOUInput Ω P) (y : ℝ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[M.filtration s] A)
    (c v : ℝ) (K : (ℝ≥0 → ℝ) → ℝ) (hK : Measurable K)
    (haff : ∀ᵐ w ∂P, GOUPath M y t w =
      c*GOUPath M y s w + K (fun u => M.driver.X (s+u) w - M.driver.X s w)) :
    (∫ w in A, Real.exp (v*GOUPath M y t w) ∂P) =
      (∫ w in A, Real.exp ((c*v)*GOUPath M y s w) ∂P) *
        (∫ w, Real.exp (v*K (fun u => M.driver.X u w)) ∂P) := by
  let F := M.filtration
  let X := M.driver.X
  let U := GOUPath M y s
  let Y := fun w u => X (s+u) w - X s w
  let Z := fun w u => X u w
  have hU : Measurable[F s] U :=
    measurable_const.mul (measurable_const.add (M.integralAdapted s))
  have hmU : Measurable U := hU.mono (F.le s) le_rfl
  have hLaw := Kyprianou.Ch08.StageB.sourceRestrictedFutureProductV1
    (I := ℝ≥0) (E := ℝ) P M.driver F M.filtrationIsCompletedNatural
  have hX (u : ℝ≥0) : Measurable (X u) := (hLaw.1 u u le_rfl).mono (F.le u) le_rfl
  have hmY : Measurable Y := measurable_pi_lambda _ (fun u => (hX _).sub (hX _))
  have hmZ : Measurable Z := measurable_pi_lambda _ hX
  have hMap : Measure.map (fun w => (U w,Y w)) (P.restrict A) =
      (Measure.map U (P.restrict A)).prod (Measure.map Z P) :=
    hLaw.2 s A hA U hU id
  let p := fun x : ℝ => Real.exp ((c*v)*x)
  let q := fun x : ℝ≥0 → ℝ => Real.exp (v*K x)
  have hp : Measurable p := (measurable_const.mul measurable_id).exp
  have hq : Measurable q := (measurable_const.mul hK).exp
  have hpq : Measurable (fun z : ℝ × (ℝ≥0 → ℝ) => p z.1 * q z.2) :=
    (hp.comp measurable_fst).mul (hq.comp measurable_snd)
  calc
    _ = ∫ w in A, p (U w) * q (Y w) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae haff] with w hw
      rw [hw]
      dsimp only [p,q,U,Y,X]
      rw [← Real.exp_add]
      congr 1
      ring
    _ = ∫ z, p z.1 * q z.2 ∂Measure.map (fun w => (U w,Y w)) (P.restrict A) :=
      (integral_map (hmU.prodMk hmY).aemeasurable hpq.aestronglyMeasurable).symm
    _ = (∫ u, p u ∂Measure.map U (P.restrict A)) *
        (∫ z, q z ∂Measure.map Z P) := by
      rw [hMap]
      exact integral_prod_mul p q
    _ = _ := by
      rw [integral_map hmU.aemeasurable hp.aestronglyMeasurable,
        integral_map hmZ.aemeasurable hq.aestronglyMeasurable]
