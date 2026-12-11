-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_path_support
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T09:35:01.413058+00:00
-- url     : https://prove2.me/submissions/afe8c563-86a8-4fff-9b3b-6b924628c14f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c5.hex_64.Def_DynApproxIdx_Main_NativeGoodPathSupport
import Theorems.hex_d5.hex_0f.Thm_DynApproxIdx_Main_native_good_path_core
import Theorems.hex_dc.hex_17.Thm_DynApproxIdx_Main_native_fallback_fits

open DynBrooks DynApproxIdx.Main

theorem solution : NativeGoodPathSupport.Spec := by
  obtain ⟨c,c1,e,hB⟩:=native_good_path_core
  refine ⟨c,c1,e,fun b hb=>?_⟩
  obtain ⟨levels,power,hB2⟩:=hB b hb
  refine ⟨levels,power,fun d₀ C₀ hC=>?_⟩
  obtain ⟨goodEdit,goodQuery,K,d,real⟩:=hB2 d₀ C₀ hC
  refine ⟨goodEdit,goodQuery,K,d,?_⟩
  obtain ⟨K0,dd,dw,fw,CK,rest⟩:=real
  refine ⟨K0,dd,dw,CK,fun k hk s σ hσ w hw=>?_⟩
  obtain ⟨h1,h2,h3,X,E,C,good,goodImage,room,ovh,meas,stab,init,ops⟩:=rest k hk s σ hσ w hw
  exact ⟨h1,h2,h3,_,_,X,E,_,C,good,goodImage,native_fallback_fits k s σ w d hk hσ fw hw,room,ovh,meas,stab,init,ops⟩
