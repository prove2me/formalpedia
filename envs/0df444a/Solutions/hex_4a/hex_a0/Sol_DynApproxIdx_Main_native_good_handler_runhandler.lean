-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_handler_runhandler
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T22:30:34.348599+00:00
-- url     : https://prove2.me/submissions/223ed8ad-87ea-4151-8062-46ed9bd4f190

import Definitions.hex_a2.hex_b5.Def_DynApproxIdx_Main_NativeGoodHandlerRunHandler

open DynApproxIdx.Main DynApproxIdx.Main.NativeGoodHandlerRunHandler
open DynBrooks NativeAssembleFixedScale NativeGoodHandlerCore

theorem solution : NativeGoodHandlerRunHandler.Spec := by
  intro w R η I bad good reentry i k T o space budget c hrun
  rcases hrun with ⟨cost, out, hdone, hearly, hspace, hnext, houtput, hresult, hbudget⟩
  refine ⟨cost, hearly, hspace, Or.inl ?_⟩
  exact ⟨out, hdone, hnext, houtput, hresult, hbudget⟩
