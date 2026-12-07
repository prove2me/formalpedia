-- Prove2me | solution 2 for GlobalTheory.TwLat.Unimod.mem_Ov_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:33.685427+00:00
-- url     : https://prove2.me/submissions/c83501d9-2825-4c9f-b489-e527f2930cff

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
theorem solution {E : Type} [Field E] [NumberField E] (w : Pl E) (x : w.adicCompletion E) :
    x ∈ Ov E w ↔ Valued.v x ≤ 1 := by 
  exact Iff.rfl
