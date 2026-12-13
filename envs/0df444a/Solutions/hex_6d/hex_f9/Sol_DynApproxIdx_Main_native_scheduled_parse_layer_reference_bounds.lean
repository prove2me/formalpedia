-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_parse_layer_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:17:47.818723+00:00
-- url     : https://prove2.me/submissions/11f0a02e-db29-473c-966e-1c9a35de1a15

import Definitions.hex_45.hex_3b.Def_DynApproxIdx_Main_NativeScheduledParseLayerReferenceBounds
import Theorems.hex_92.hex_d6.Thm_DynApproxIdx_Main_native_scheduled_plan_current_rows_reference_bounds
import Theorems.hex_e9.hex_d5.Thm_DynApproxIdx_Main_native_good_parse_layer_reference_bounds_from_rows

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeScheduledParseLayerReferenceBounds
open DynApproxIdx.Main.NativeScheduledPlanCurrentRowsReferenceBounds
open DynApproxIdx.Main.NativeGoodParseLayerReferenceBoundsFromRows
open DynApproxIdx.Main.NativeConcretePlanPatchRows
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.OrderedNameTable

theorem solution : NativeScheduledParseLayerReferenceBounds.Spec := by
  intro bits H xs p Lnew so sn wo wn root s d base Lbase hbase hsteps hrows hbaseBound j hj
    hholds hpass horiginal hsnd hresult
  have hrowBound := native_scheduled_plan_current_rows_reference_bounds H p Lnew so sn wo wn root
    s d base Lbase hbase hsteps hrows hbaseBound j (by omega)
  rcases hsteps j hj with ⟨_, hem⟩
  change Emitted (p j) ((p j).relay (so j) (sn j) Lbase (Lnew j))
    (wo j) (wn j) (root j) (s j) (d j) at hem
  rcases hem with ⟨_, _, hpre, hpre', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hprefix : (p j).vocabulary <+: Lnew j := by
    simpa [NativeExecuteEditLayer.Plan.relay, NativeFinishEditPatch.RelayData.L''] using
      List.IsPrefix.trans hpre hpre'
  have hrowBound' : ∀ r ∈ (p j).current.rows, r.2 < (Lnew j).length := by
    intro r hr
    exact Nat.lt_of_lt_of_le (hrowBound r hr) hprefix.length_le
  have h := native_good_parse_layer_reference_bounds_from_rows H xs
    (p j).vocabulary (Lnew j) (p j) hholds (by rw [hpass]; omega)
    (by simpa [hpass] using horiginal) hsnd hprefix
    (by simpa [hresult] using hrowBound')
  simpa [hpass] using h
