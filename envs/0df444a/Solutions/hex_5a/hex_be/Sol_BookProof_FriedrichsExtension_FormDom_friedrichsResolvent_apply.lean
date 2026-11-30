-- Prove2me | solution 1 for BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_apply
-- status  : ACCEPTED   (prove)
-- author  : @os0xcom
-- created : 2026-10-03T15:49:30.010277+00:00
-- url     : https://prove2.me/submissions/a624f582-089c-4645-acb9-8f0bc73a16f0

-- Generated from ChapterFriedrichsExtension.lean — theorem BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_apply
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable [CompleteSpace F]



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin
open scoped InnerProductSpace ENNReal lp


set_option linter.unusedSectionVars false

theorem solution (P : PosSymOp F) (u v : F) :
    (inner ℂ u (friedrichsResolvent P v) : ℂ) =
      inner ℂ (formRiesz P u) (formRiesz P v) := by
  have hR : (friedrichsResolvent P v : F) = formExt P (formRiesz P v) := by
    simp [friedrichsResolvent, LinearMap.mkContinuous_apply]
  rw [hR]
  exact (formRiesz_spec P u (formRiesz P v)).symm
