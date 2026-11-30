-- Prove2me | solution 1 for GlobalTheory.IwConst.nrm_sub_proj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:46:53.074918+00:00
-- url     : https://prove2.me/submissions/1c2c5f5f-bfb4-425c-aa6c-19d245e15c07

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_51.hex_a2.Thm_GlobalTheory_IwConst_cmb_crd
import Theorems.hex_6a.hex_3f.Thm_GlobalTheory_IwConst_hs_sub_cmb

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
theorem _root_.solution {E : Fin d → Matrix (Fin n) (Fin n) ℂ} (h : IsON E) (X : Matrix (Fin n) (Fin n) ℂ)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ Submodule.span ℝ (Set.range E)) :
    nrm (X - cmb E (crd E X)) ≤ nrm (X - Y) := by
  have hY' := cmb_crd h hY
  rw [← hY', nrm, nrm]
  apply Real.sqrt_le_sqrt
  rw [hs_sub_cmb h X (crd E Y)]
  have hnn : 0 ≤ ∑ i, (crd E X i - crd E Y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith
end GlobalTheory.IwConst
