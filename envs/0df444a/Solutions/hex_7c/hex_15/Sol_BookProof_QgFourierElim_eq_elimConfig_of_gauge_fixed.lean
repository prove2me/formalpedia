-- Prove2me | solution 1 for BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-01T18:43:32.424196+00:00
-- url     : https://prove2.me/submissions/19c14f6d-2394-47b7-970d-96e297ad09fa

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Definitions.hex_34.hex_a8.Def_ChapterQgFourierElimForms
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (k : Mom) (w : Comp → ℂ)
    (h : ∀ mu nu i, formValue k (dGaugeF mu nu i) w = 0) :
    w = elimConfig k (fun p => w (eIdx p.1 p.2)) := by

  funext c
  match c with
  | Sum.inl (nu, i) => rfl
  | Sum.inr (mu, nu, i) =>
      have h1 := h mu nu i
      rw [formValue_dGauge] at h1
      change w (dIdx mu nu i) = Complex.I * ((k mu : ℤ) : ℂ) * w (eIdx nu i)
      linear_combination h1
