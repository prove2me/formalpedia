-- Prove2me | solution 1 for GlobalTheory.IwConst.isCompact_maxK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:56:09.677144+00:00
-- url     : https://prove2.me/submissions/a68ed477-9585-4705-ba55-7697fa9415c0

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IwConst_nrm_sub_le
import Theorems.hex_25.hex_c0.Thm_GlobalTheory_IwConst_isCompact_hsBall
import Theorems.hex_3b.hex_5b.Thm_GlobalTheory_FlagLeviGroup_isClosed_maxK
import Theorems.hex_fc.hex_b7.Thm_GlobalTheory_GaugeRightInv_hs_eq_re_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
namespace GlobalTheory.IwConst
theorem _root_.solution (ε : Fin n → Bool) : IsCompact (maxK ε) := by
  have hsub : maxK ε ⊆ hsBall ε (2 * nrm (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    intro g hg
    have hg' : (uMat g)ᴴ * uMat g = 1 := hg
    have hg'' : uMat g * (uMat g)ᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hg'
    have hn : nrm (uMat g) = nrm (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [nrm, nrm, GlobalTheory.GaugeRightInv.hs_eq_re_trace,
        GlobalTheory.GaugeRightInv.hs_eq_re_trace (1 : Matrix (Fin n) (Fin n) ℂ), hg'',
        Matrix.conjTranspose_one, Matrix.mul_one]
    show nrm (uMat g - 1) ≤ 2 * nrm 1
    have h3 := nrm_sub_le (uMat g) 1
    linarith
  exact (isCompact_hsBall ε _).of_isClosed_subset GlobalTheory.FlagLeviGroup.isClosed_maxK hsub
end GlobalTheory.IwConst
