-- Prove2me | solution 2 for GlobalTheory.Shin.ConjDesc.coordE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:43:06.719364+00:00
-- url     : https://prove2.me/submissions/7e600795-5ea4-4a35-b476-fb62b8837acd

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjOfIsConjGlFieldExtensionInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.ConjDesc
noncomputable section
theorem solution {F F' : Type} [Field F] [Field F'] [Algebra F F'] {l : ℕ} (b : Module.Basis (Fin l) F F') (n : ℕ)
    (v : Fin n → F') (k : Fin l) (i : Fin n) : coordE b n v k i = b.equivFun (v i) k := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
