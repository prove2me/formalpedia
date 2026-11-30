-- Prove2me | solution 1 for BookProof.FriedrichsCanonical.dom_le_formDomain
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T17:38:21.766038+00:00
-- url     : https://prove2.me/submissions/2c4fc5cc-a629-47be-9398-4700bc38ef2f

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.dom_le_formDomain
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.QgOuterFockFL
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
open BookProof.FriedrichsCanonical in
theorem solution (P : PosSymOp F) : P.dom ≤ formDomain P := by
  intro x hx
  exact ⟨((show FormDom P from ⟨x, hx⟩ : FormDom P) : FormSpace P), by
    rw [ContinuousLinearMap.coe_coe, formExt_coe]; rfl⟩
