-- Prove2me | solution 1 for GlobalTheory.AdjDescent.re_mem_upq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:48:13.447466+00:00
-- url     : https://prove2.me/submissions/70556fb2-583f-407a-82eb-686c02c1df0d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescends
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_AdjDescent_conjR_conjTranspose_mul
import Theorems.hex_aa.hex_ef.Thm_GlobalTheory_AdjDescent_mul_conjR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open Matrix
open GlobalTheory GlobalTheory.AdjDescent
namespace GlobalTheory.AdjDescent
theorem _root_.solution {p q : ℕ} (Z : Mat p q) : Z + conjR Z ∈ upq p q := by
  show (Z + conjR Z)ᴴ * Jm p q + Jm p q * (Z + conjR Z) = 0
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, conjR_conjTranspose_mul, mul_conjR]
  abel
end GlobalTheory.AdjDescent
