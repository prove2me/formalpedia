-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_layer_output_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:01:30.380017+00:00
-- url     : https://prove2.me/submissions/2c28ce13-d6f3-414d-bad4-2cf759cc020b

import Definitions.hex_e6.hex_f9.Def_DynApproxIdx_Main_NativeFaithfulLayerOutputRows
import Theorems.hex_88.hex_d3.Thm_DynApproxIdx_Main_native_faithful_patch_emission_rows

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulLayerOutputRows
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeExecutePatchPair
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativePatchEmission
open DynApproxIdx.Main.NativeNumericFormation (Pass items)
open DynApproxIdx.Main.NativePatchEmission (logical)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeReplacementTree (namedRows entry)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NumericParsePass (models spells pack)

theorem solution : DynApproxIdx.Main.NativeFaithfulLayerOutputRows.Spec := by
  intro bits p b wo wn root so sn L0 L1 s d hb hEmitted hspell hleft hright hside htarget hwidth hflag r hr
  subst b
  have hrows : (p.relay so sn L0 L1).newRows =
      items p.edges.mode p.current.sides (logical p.edges.mode p.edges.lower p.edges.upper p.right.ids) := by
    rfl
  change Emitted p (p.relay so sn L0 L1) wo wn root s d at hEmitted
  rcases hEmitted with ⟨_,_,_,hpre,hmodel,hmodelOut,_,_,_,_,_,_,_,_,_,_,hspellOut,_,_,_,_⟩
  have hnodup : (p.relay so sn L0 L1).L'.Nodup := hmodel.2.1
  have hnodup' : (p.relay so sn L0 L1).L''.Nodup := hmodelOut.2.1
  have hspellOut' : spells (p.relay so sn L0 L1).L''
      (pack (p.relay so sn L0 L1).newTable
        (items p.edges.mode p.current.sides (logical p.edges.mode p.edges.lower p.edges.upper p.right.ids))).1
      (LocalParseSplice.emit (op p.edges.mode p.edges.side) p.edges.left p.edges.right p.right.text) := by
    rw [← hrows]
    have hsp := hspellOut
    rw [htarget] at hsp
    simpa [RelayData.newIDs, WindowData.target] using hsp
  have hmodelOut' : models
      (pack (p.relay so sn L0 L1).newTable
        (items p.edges.mode p.current.sides (logical p.edges.mode p.edges.lower p.edges.upper p.right.ids))).2
      (p.relay so sn L0 L1).L'' := by
    rw [← hrows]
    exact hmodelOut
  have hr' : r ∈ namedRows (p.relay so sn L0 L1).newTable
      (items p.edges.mode p.current.sides (logical p.edges.mode p.edges.lower p.edges.upper p.right.ids)) := by
    rw [← hrows]
    exact hr
  exact native_faithful_patch_emission_rows p.edges.mode p.edges.side p.edges.lower p.edges.upper
    p.right.ids (p.relay so sn L0 L1).newTable (p.relay so sn L0 L1).L' p.right.text
    p.edges.left p.edges.right (p.relay so sn L0 L1).L'' p.current.sides p.current.widths
    hmodel hnodup hnodup' hpre hspell hleft hright hside hmodelOut' hspellOut' hwidth hflag
    r hr'
