-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_layer_update_contexts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:06:45.109778+00:00
-- url     : https://prove2.me/submissions/67ca8021-8510-4f16-8e33-fc3a86495bde

import Definitions.hex_59.hex_e8.Def_DynApproxIdx_Main_NativeFaithfulLayerUpdateContexts
import Theorems.hex_a1.hex_4f.Thm_DynApproxIdx_Main_native_faithful_layer_output_rows
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_31.hex_de.Thm_DynApproxIdx_Main_native_faithful_splice

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulLayerUpdateContexts
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeExecutePatchPair
open DynApproxIdx.Main.NativePatchEmission (op)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeReplacementTree (build entry namedRows)
open DynApproxIdx.Main.NativeFaithfulRows (Spec)
open DynApproxIdx.Main.NativeFaithfulSplice (Spec)
open DynApproxIdx.Main.MeasuredSequence (Sound flatten splice)
open DynApproxIdx.Main.OrderedNameTable (orderOps)

theorem solution : DynApproxIdx.Main.NativeFaithfulLayerUpdateContexts.Spec := by
  intro bits p b wo wn root so sn L0 L1 s d hb hem hspell hleft hright hside htarget hwidth hflag hrows hmode hSound hOldFaith t ht
  subst b
  have outputRows := native_faithful_layer_output_rows p (p.relay so sn L0 L1) wo wn root so sn L0 L1 s d
    rfl hem hspell hleft hright hside htarget hwidth hflag
  have hnewRows : ∀ r ∈ p.current.rows,
      leafOK (op p.edges.mode p.edges.side) (vocDec (p.relay so sn L0 L1).L'')
        (vocName (p.relay so sn L0 L1).L'') (entry p.current.widths p.current.sides r) := by
    intro r hr
    have hr' : r ∈ namedRows (p.relay so sn L0 L1).newTable (p.relay so sn L0 L1).newRows := by
      rw [hrows] at hr
      exact hr
    exact outputRows r hr'
  have built := native_faithful_built_rows (op p.edges.mode p.edges.side)
    (vocDec (p.relay so sn L0 L1).L'') (vocName (p.relay so sn L0 L1).L'')
    p.current.widths p.current.sides p.current.rows
  obtain ⟨hBuiltSound, hFlat, hBuiltFaith⟩ := built
  have hnewFaith : ∀ e ∈ flatten (build p.current.widths p.current.sides p.current.rows),
      leafOK (op p.edges.mode p.edges.side) (vocDec (p.relay so sn L0 L1).L'')
        (vocName (p.relay so sn L0 L1).L'') e := hBuiltFaith hnewRows
  exact native_faithful_splice (op p.edges.mode p.edges.side)
    (vocDec (p.relay so sn L0 L1).L'') (vocName (p.relay so sn L0 L1).L'')
    p.current.original (build p.current.widths p.current.sides p.current.rows)
    p.current.cut p.current.remove hSound hBuiltSound hOldFaith hnewFaith t ht
