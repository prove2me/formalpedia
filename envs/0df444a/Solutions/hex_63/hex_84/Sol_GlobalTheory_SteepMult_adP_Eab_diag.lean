-- Prove2me | solution 1 for GlobalTheory.SteepMult.adP_Eab_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:55:31.142995+00:00
-- url     : https://prove2.me/submissions/9094ef90-f61f-4d23-b3cb-ba030f805765

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_55.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightTensorRootShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult
theorem solution {R S : ℕ} (c : Ix R S) (y x : NC R S) :
    adP (Eab c c) y x =
      if y = x then ((if c = y.1.1 then 1 else 0) - (if c = y.1.2 then 1 else 0)) else 0 := by
  obtain ⟨⟨y1, y2⟩, hy⟩ := y
  obtain ⟨⟨x1, x2⟩, hx⟩ := x
  simp only [adP, Eab, Matrix.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> aesop
