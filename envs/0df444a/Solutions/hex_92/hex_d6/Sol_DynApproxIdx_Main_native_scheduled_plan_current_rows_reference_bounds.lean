-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_plan_current_rows_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:13:12.44394+00:00
-- url     : https://prove2.me/submissions/954134ae-c123-42b6-b692-9d6e08279f1c

import Definitions.hex_28.hex_94.Def_DynApproxIdx_Main_NativeScheduledPlanCurrentRowsReferenceBounds
import Theorems.hex_dd.hex_fc.Thm_DynApproxIdx_Main_native_emitted_replacement_row_reference_bounds

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeScheduledPlanCurrentRowsReferenceBounds
open DynApproxIdx.Main.NativeConcretePlanPatchRows
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NumericParsePass

theorem solution : NativeScheduledPlanCurrentRowsReferenceBounds.Spec := by
  intro bits H p Lnew so sn wo wn root s d base Lbase hbase hsteps hrows hbaseBound j hj
  rw [hrows j hj]
  by_cases hj0 : j = 0
  · subst j
    simpa [hbase] using hbaseBound
  · let k := j - 1
    have hkj : k + 1 = j := by dsimp [k]; omega
    have hk : k + 1 < H := by omega
    rcases hsteps k hk with ⟨hvocab, hem⟩
    have hb := DynApproxIdx.Main.native_emitted_replacement_row_reference_bounds
      (p k) ((p k).relay (so k) (sn k) Lbase (Lnew k))
      (wo k) (wn k) (root k) (s k) (d k) hem
    have hsame :
        NativeConcretePlanPatchRows.newRows (p k) =
          NativeReplacementTree.namedRows
            ((p k).relay (so k) (sn k) Lbase (Lnew k)).newTable
            ((p k).relay (so k) (sn k) Lbase (Lnew k)).newRows := by
      simp [NativeConcretePlanPatchRows.newRows, NativeExecuteEditLayer.Plan.middleTable,
        NativeExecuteEditLayer.Plan.relay, NativeFinishEditPatch.RelayData.newTable]
    have hbound : ∀ r ∈ NativeConcretePlanPatchRows.newRows (p k),
        r.2 < (Lnew k).length := by
      intro r hr
      rw [hsame] at hr
      simpa [NativeExecuteEditLayer.Plan.relay] using hb r hr
    rw [← hkj, hvocab]
    simpa [hj0, k, hkj] using hbound
