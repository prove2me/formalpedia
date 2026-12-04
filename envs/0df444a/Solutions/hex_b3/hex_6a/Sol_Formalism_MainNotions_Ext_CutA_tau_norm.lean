-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.tau_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:28.601363+00:00
-- url     : https://prove2.me/submissions/79e05b8c-8f30-476d-a36a-aee48d910ef4

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_6d.hex_e9.Thm_Formalism_MainNotions_Ext_CutA_lamPhi_int
import Theorems.hex_8b.hex_84.Thm_Formalism_MainNotions_Ext_lamPhi_mul
import Theorems.hex_86.hex_e8.Thm_Formalism_MainNotions_UnusedSlot33_HK_norm_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (a : 𝓞 D.host.K) :
    tauK D lam (a : D.host.K) * tauKc D lam (a : D.host.K) = ((Algebra.norm ℤ a : ℤ) : ℂ_[p]) := by
  have h := Formalism.MainNotions.UnusedSlot33.HK.norm_int D.host a
  rw [Algebra.intNorm_eq_norm] at h
  unfold tauK tauKc
  rw [← lamPhi_mul, ← h, lamPhi_int]
end Formalism.MainNotions.Ext.CutA
