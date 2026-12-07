-- Prove2me | solution 2 for GlobalTheory.DenClear.intSmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:39.609225+00:00
-- url     : https://prove2.me/submissions/7f9b3a25-dcb8-4365-b3c2-b4c9dab09794

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.DenClear
variable {E : Type} [Field E] [NumberField E]
theorem solution {r : ℕ} (a : 𝓞 E) (w : Fin r → E) : a • w = (a : E) • w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
