-- Prove2me | solution 1 for HlawkaCodex84SOSCache.gram_rows2
-- status  : ACCEPTED   (prove)
-- author  : @moona3k
-- created : 2026-10-06T06:28:47.400407+00:00
-- url     : https://prove2.me/submissions/ee1afb12-0ce1-4fe2-b74a-610601d71801

import Definitions.hex_26.hex_f7.Def_HlawkaCodex84_SOSCertificateData
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open HlawkaCodex84SOSCache
theorem solution : ∀ (i : Fin 10) (j : Fin 30), gram ⟨i.val + 20, by omega⟩ j = (gramLower * Matrix.diagonal gramPivots * gramLower.transpose) ⟨i.val + 20, by omega⟩ j := by decide +kernel
#print axioms solution
