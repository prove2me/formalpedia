-- Prove2me | solution 1 for Noba2021.Bridges.upperReflectedDiscountIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:01:38.324351+00:00
-- url     : https://prove2.me/submissions/d8f8feca-684a-4c89-b1ac-71680a026f7e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a l x : ℝ) (hq : 0 < q) :
    Integrable (fun ω => disc q (firstBelow (upper M a x) l ω)) P := by
  let G (ω : Ω) := disc q (firstBelow (upper M a x) l ω)
  have hb := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  let p (ω : Ω) (t : ℝ≥0) := M.X t ω
  have hp : Measurable p := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  obtain ⟨K,hKm,hK⟩ := Noba2021.Bridges.measurableReflectedExitFunctional (max 0 (a-x)) (a-l)
    (le_max_left _ _)
  let W (ω : Ω) := disc q (K (p ω))
  have hW : Measurable W :=
    ((Noba2021.Bridges.discountContinuous q hq).measurable.comp hKm).comp hp
  have hEq : W =ᵐ[P] G := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have h0 := congrFun M.levy.start_zero ω
    have ht (t : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup (p ω) t :=
      ((Noba2021.Bridges.runningSupForCadlag (p ω) ho h0).2.1 t).2
    have hmax (t : ℝ≥0) : max (max 0 (a-x)) (LevyExtrema.SBA.runSup (p ω) t) =
        max (a-x) (LevyExtrema.SBA.runSup (p ω) t) :=
      le_antisymm (max_le (max_le ((ht t).trans (le_max_right _ _)) (le_max_left _ _))
        (le_max_right _ _)) (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))
    unfold W G
    rw [hK _ ho h0]
    congr 1
    unfold firstAbove firstBelow
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,h,rfl⟩
      refine ⟨s,hs,?_ ,rfl⟩
      change a-l < max (max 0 (a-x)) (LevyExtrema.SBA.runSup (p ω) s)-p ω s at h
      rw [hmax s] at h
      unfold upper Kyprianou.Ch03.reflectedSup
      change a-(max (a-x) (LevyExtrema.SBA.runSup (p ω) s)-p ω s) < l
      linarith
    · rintro ⟨s,hs,h,rfl⟩
      refine ⟨s,hs,?_ ,rfl⟩
      change a-l < max (max 0 (a-x)) (LevyExtrema.SBA.runSup (p ω) s)-p ω s
      rw [hmax s]
      unfold upper Kyprianou.Ch03.reflectedSup at h
      change a-(max (a-x) (LevyExtrema.SBA.runSup (p ω) s)-p ω s) < l at h
      linarith
  refine (Integrable.of_bound hW.aestronglyMeasurable 1 ?_).congr hEq
  exact Eventually.of_forall (fun ω => by
    let u : WithTop ℝ≥0 := K (p ω)
    change |disc q u| ≤ 1
    rw [abs_of_nonneg (hb u).1]
    exact (hb u).2)
