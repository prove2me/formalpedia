-- Prove2me | solution 1 for GlobalTheory.PolGen.trace_coe_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:04.79113+00:00
-- url     : https://prove2.me/submissions/84bf6428-a725-4e01-954c-17c41eaf3de6

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_21.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHermitianTraceFormIntegral
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.RealMult
open GlobalTheory GlobalTheory.PolGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]
namespace GlobalTheory.PolGen
theorem _root_.solution (k : maximalRealSubfield E) (w : E) :
    Algebra.trace ℚ E ((k : E) * w) =
      Algebra.trace ℚ (maximalRealSubfield E) (k * Algebra.trace (maximalRealSubfield E) E w) := by
  rw [← Algebra.trace_trace (S := maximalRealSubfield E)]
  congr 1
  rw [← smul_eq_mul k, ← map_smul]
  rfl
end GlobalTheory.PolGen
