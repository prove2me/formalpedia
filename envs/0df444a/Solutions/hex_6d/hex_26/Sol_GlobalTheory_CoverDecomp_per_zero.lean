-- Prove2me | solution 1 for GlobalTheory.CoverDecomp.per_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:41.476679+00:00
-- url     : https://prove2.me/submissions/76ba365a-7108-414b-b436-eeebf11be494

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecomposition
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.CoverDecomp
namespace GlobalTheory.CoverDecomp
theorem _root_.solution {g : ℕ} (t : Matrix (Fin g) (Fin g) ℂ) : per t 0 = 0 := by
  funext i
  simp [per, Matrix.vecMul, dotProduct]
end GlobalTheory.CoverDecomp
