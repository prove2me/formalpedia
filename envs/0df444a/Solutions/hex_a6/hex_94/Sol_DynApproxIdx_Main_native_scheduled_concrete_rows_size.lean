-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_concrete_rows_size
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:06:39.314736+00:00
-- url     : https://prove2.me/submissions/85406efe-631d-46dd-a689-a00607419893

import Definitions.hex_0c.hex_e4.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsSize
import Theorems.hex_9c.hex_ad.Thm_DynApproxIdx_Main_native_scheduled_concrete_rows_common_vocabulary

open DynApproxIdx.Main
open NativeScheduledConcreteRowsSize NativeConcretePlanPatchRows NativeReplacementTree
open NativeParsePatchSchedule NativeExecuteEditLayer NativeFaithfulExtend
open NativeScheduledConcreteRowsCommonVocabulary

theorem solution : NativeScheduledConcreteRowsSize.Spec := by
  intro bits ops trees initial j H rawOld rawNew p so sn wo wn root Lmid Lnew s d hj hop htree haligned hemitted holdBound hnewBound
  have hrows := native_scheduled_concrete_rows_common_vocabulary ops trees initial j p
    so sn wo wn root Lmid Lnew s d hop htree haligned hemitted
  constructor
  · have hlen := congrArg List.length hrows.1
    simpa using hlen.trans_le holdBound
  · have hlen := congrArg List.length hrows.2
    simpa using hlen.trans_le hnewBound
