-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.okp_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:11:17.735617+00:00
-- url     : https://prove2.me/submissions/fb3b1606-46dc-4b6b-aebb-9a28f18a8623

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_b3.hex_6a.Thm_Formalism_MainNotions_Ext_CutA_tau_norm
import Theorems.hex_e6.hex_a4.Thm_Formalism_MainNotions_Ext_CutA_tau_trace
import Theorems.hex_e0.hex_d2.Thm_Formalism_MainNotions_Ext_CutA_norm_le_one_of_quad
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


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
theorem _root_.solution (α : ℂ_[p] × ℂ_[p]) (hα : α ∈ OKp D lam) : ‖α.1‖ ≤ 1 ∧ ‖α.2‖ ≤ 1 := by
  unfold OKp at hα
  have hs : Set.range (fun a : 𝓞 D.host.K => (tauK D lam (a : D.host.K), tauKc D lam (a : D.host.K))) ⊆
      {β : ℂ_[p] × ℂ_[p] | ‖β.1‖ ≤ 1 ∧ ‖β.2‖ ≤ 1} := by
    rintro _ ⟨a, rfl⟩
    have hT := tau_trace D lam a
    have hN := tau_norm D lam a
    constructor
    · exact norm_le_one_of_quad _ (Algebra.norm ℤ (1 + a) - Algebra.norm ℤ a - 1) (Algebra.norm ℤ a)
        (by rw [← hT, ← hN]; ring)
    · exact norm_le_one_of_quad _ (Algebra.norm ℤ (1 + a) - Algebra.norm ℤ a - 1) (Algebra.norm ℤ a)
        (by rw [← hT, ← hN]; ring)
  have hc : IsClosed {β : ℂ_[p] × ℂ_[p] | ‖β.1‖ ≤ 1 ∧ ‖β.2‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  exact closure_minimal hs hc hα
end Formalism.MainNotions.Ext.CutA
