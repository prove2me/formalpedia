-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_concrete_rows_common_vocabulary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:02:32.881301+00:00
-- url     : https://prove2.me/submissions/09ad843d-e3c7-499e-b18c-39ab75991cc9

import Definitions.hex_ba.hex_52.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsCommonVocabulary
import Theorems.hex_f2.hex_cc.Thm_DynApproxIdx_Main_native_concrete_published_common_vocabulary
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

open DynApproxIdx.Main
open NativeScheduledConcreteRowsCommonVocabulary NativeConcretePublishedCommonVocabulary
open NativeConcretePlanPatchRows NativeExecuteEditLayer NativeParsePatchSchedule
open NativeEditLayerMeaning NativeReplacementTree NativeFaithfulExtend LocalParseSplice

theorem solution : NativeScheduledConcreteRowsCommonVocabulary.Spec := by
  intro bits ops trees initial j p so sn wo wn root Lmid Lnew s d hop htree haligned hemitted
  have hmeaning := native_identify_measured_edit_layer p
    (NativeParsePatchSchedule.patchAt ops trees initial j) haligned
  have hrows := native_concrete_published_common_vocabulary p so sn wo wn root Lmid Lnew s d hemitted
  have hpatch : p.patch = (LocalParseSplice.levelStep p.op (asMeasured p p.current.original)
      (NativeParsePatchSchedule.patchAt ops trees initial j)).2 := by
    simpa [NativeEditLayerMeaning.asMeasured] using hmeaning.1
  have hold := hrows.1
  have hnew := hrows.2
  rw [hpatch] at hold hnew
  constructor
  · simpa [NativeParsePatchSchedule.patchAt, hop, htree, LocalParseSplice.levelStep] using hold
  · simpa [NativeParsePatchSchedule.patchAt, hop, htree, LocalParseSplice.levelStep] using hnew
