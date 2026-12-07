-- Prove2me | solution 2 for GlobalTheory.Amp.StabHaar.strIn_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:22.549491+00:00
-- url     : https://prove2.me/submissions/31dfedf4-51a1-4514-a702-1df1a47cdae6

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
theorem solution (β : Fin r → ℕ) (x : UTin β → ℂ) (a b : Fin r) :
    strIn β x a b = if h : a < b ∧ β a = β b then x ⟨⟨(a, b), h.1⟩, h.2⟩ else 0 := by 
  rfl
