-- Prove2me | solution 2 for ActuarialValuation.guaranteedDue_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:09.038355+00:00
-- url     : https://prove2.me/submissions/da9baf7e-e0c2-45af-a93b-e24977bd3921

import Mathlib
import Definitions.hex_54.hex_83.Def_actuarial_wholeLifeAnnuityDuePV
import Definitions.hex_f6.hex_c0.Def_actuarial_wholeLifeAnnuityImmediatePV
import Definitions.hex_5e.hex_53.Def_actuarial_deferredAnnuityDuePV
import Definitions.hex_43.hex_0e.Def_actuarial_deferredAnnuityImmediatePV
import Definitions.hex_47.hex_ab.Def_actuarial_curtateSurvivalEvent
import Definitions.hex_fa.hex_ae.Def_actuarial_annuityCertainDuePV
import Definitions.hex_f5.hex_6d.Def_actuarial_annuityCertainImmediatePV
import Definitions.hex_d9.hex_0d.Def_actuarial_guaranteedAnnuityDuePV
import Definitions.hex_b3.hex_b4.Def_actuarial_guaranteedAnnuityImmediatePV
open MeasureTheory
open ActuarialValuation
theorem solution {Ω : Type*} (K : Ω → ℕ) (v : ℝ) (n : ℕ) (ω : Ω)
    :
    guaranteedAnnuityDuePV K v 0 ω = wholeLifeAnnuityDuePV K v ω := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold guaranteedAnnuityDuePV; try unfold wholeLifeAnnuityDuePV; first | rfl | simp_all | ring | omega | grind | aesop)
