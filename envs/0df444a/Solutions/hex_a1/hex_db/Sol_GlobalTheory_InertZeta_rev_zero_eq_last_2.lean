-- Prove2me | solution 2 for GlobalTheory.InertZeta.rev_zero_eq_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:49.649693+00:00
-- url     : https://prove2.me/submissions/eb135e59-2343-4152-a302-acf2919bf749

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_80.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBlockTriangularLeviPartUnitary
import Definitions.hex_01.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLeviNormalizesUnipotentRadical
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIwasawaCosetSurjOfLeviElementExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG Matrix GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta
theorem solution {N : ℕ} : (0 : Fin (N + 2)).rev = Fin.last (N + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
