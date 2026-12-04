-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.sig_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:13:32.519486+00:00
-- url     : https://prove2.me/submissions/a517ec34-1796-4d49-8a67-8476561c9b69

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_82.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConjImaginaryPartFixed
import Theorems.hex_92.hex_44.Thm_PositivityTheory_Rg_Sw_HSt_JJ_mul_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
theorem solution (X : M2 n) : sig X = JJ n * Xᴴ * JJ n := by
  have hJ : JJ n * JJ n = -1 := JJ_mul_self
  have hJinv : (JJ n)⁻¹ = -JJ n := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.neg_mul, hJ, neg_neg]
  unfold sig
  rw [hJinv]
  simp [Matrix.neg_mul]

