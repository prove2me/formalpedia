-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_schedule_of_plans
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:34:40.751038+00:00
-- url     : https://prove2.me/submissions/6f408d82-4039-4f79-920e-debb3d17a1e0

import Definitions.hex_9a.hex_b8.Def_DynApproxIdx_Main_NativeEditScheduleOfPlans

open DynApproxIdx.Main DynApproxIdx.Main.NativeEditScheduleOfPlans
open DynApproxIdx.Main.NativeRunEditDirectory

theorem solution : NativeEditScheduleOfPlans.Spec := by
  intro w K finish Pending st ps
  induction ps with
  | nil =>
    intro edit j x y s h
    obtain ⟨hj,r,g,fin⟩:=st.1 edit j x y s h
    subst hj
    exact Schedule.done g fin
  | cons p ps ih =>
    intro edit j x y s h
    obtain ⟨hp,hl,ht,al,hx,N,base,W,cache,rd,eff⟩:=st.2 p ps edit j x y s h
    have := Schedule.more (K:=K) (finish:=finish) (layers:=layersOf ps) (time:=timeOf ps) (slack:=slackOf ps)
      (t:=NativeEditLayerMeaning.asMeasured p p.current.original) hp hl ht al hx rfl rd
      (fun d e=>ih _ _ _ _ _ (eff d e))
    simpa [layersOf,timeOf,slackOf] using this
