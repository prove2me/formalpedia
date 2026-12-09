-- Prove2me | solution 1 for Noba2021.Bridges.exitRegularFromC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:54:04.220791+00:00
-- url     : https://prove2.me/submissions/89543ebe-891d-4443-9362-ee5bf629f36e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_76.Thm_Noba2021_Bridges_continuousDerivativeDensity
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q : ℝ)
    (hC : ∀ a > 0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
                    ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a)) : ExitRegular M q := by
  intro _ a ha
  obtain ⟨hu,hd⟩ := hC a ha
  obtain ⟨du,hdu,hcu⟩ := Noba2021.Bridges.continuousDerivativeDensity (phiUp M q a) a hu
  obtain ⟨dd,hdd,hcd⟩ := Noba2021.Bridges.continuousDerivativeDensity (phiDown M q a) a hd
  refine ⟨du,dd,hdu,hdd,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact ⟨hcu x hx,hcd x hx⟩
