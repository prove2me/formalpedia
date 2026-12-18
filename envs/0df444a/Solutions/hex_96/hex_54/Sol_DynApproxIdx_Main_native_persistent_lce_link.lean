-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_lce_link
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:47:18.132469+00:00
-- url     : https://prove2.me/submissions/b43f6602-1de2-4fbb-b413-112dda6391f3

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_c5.hex_eb.Thm_DynApproxIdx_Main_native_literal_loop
import Theorems.hex_d0.hex_eb.Thm_DynApproxIdx_Main_native_persistent_search

open DynApproxIdx.Main DynApproxIdx.Main.NativePersistentLCE
open DynApproxIdx.Main.RangeTree.RAM DynBrooks
theorem solution : NativeFragmentSplit.Specification → Physical := by
  intro split
  have nat := native_persistent_search (native_literal_loop split)
  intro σ w q da db ta tb l r N name inv a b rs s low high fitA fitB fitR fitN endA endB dir inputs wide P η pc c entry code start
  obtain ⟨n,z,cost,eval,value,input,output,frame⟩ := nat.1 (cap σ) q da db ta tb l r N name inv a b rs s
    low high fitA fitB fitR fitN endA endB dir inputs
  obtain ⟨k, time, done', final, earlier, space⟩ :=
    native_command_link program nat.2 σ w wide s z n eval P η pc c entry code start
  refine ⟨k,time.trans (Nat.mul_le_mul_left _ cost),done',?_,?_,?_,?_,fun j hj => (earlier j hj).2.2,space⟩
  · exact (final.mem 22 (.inl (by decide))).trans value
  · exact final.input.trans (input.trans start.input.symm)
  · exact final.output.trans (output.trans start.output.symm)
  · intro j hj js jq
    apply BitVec.eq_of_toNat_eq
    exact (final.mem j hj).trans ((frame j js jq).trans (start.mem j hj).symm)
