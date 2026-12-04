-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.okpTrace_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:45.729156+00:00
-- url     : https://prove2.me/submissions/1a59ed81-2432-42e2-a6c7-64a00b97cdb7

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_e6.hex_a4.Thm_Formalism_MainNotions_Ext_CutA_tau_trace
import Theorems.hex_41.hex_14.Thm_Formalism_MainNotions_Ext_CutA_zc_int
import Theorems.hex_d6.hex_61.Thm_Formalism_MainNotions_Ext_CutA_isClosed_range_zc
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add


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
theorem _root_.solution : OkpTrace D := by
  intro q _ l α hα
  unfold OKp at hα
  have hs : Set.range (fun a : 𝓞 D.host.K => (tauK D l (a : D.host.K), tauKc D l (a : D.host.K))) ⊆
      (fun β : ℂ_[q] × ℂ_[q] => β.1 + β.2) ⁻¹' Set.range (zc : ℤ_[q] → ℂ_[q]) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (zc_int _).trans (tau_trace D l a).symm⟩
  obtain ⟨n, hn⟩ := closure_minimal hs (isClosed_range_zc.preimage (continuous_fst.add continuous_snd)) hα
  exact ⟨n, hn.symm⟩
end Formalism.MainNotions.Ext.CutA
