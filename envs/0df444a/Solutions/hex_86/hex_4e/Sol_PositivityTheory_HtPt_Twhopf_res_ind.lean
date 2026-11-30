-- Prove2me | solution 1 for PositivityTheory.HtPt.Twhopf.res_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:16.208071+00:00
-- url     : https://prove2.me/submissions/f575bd6b-8911-44e7-a080-9e14d7bc4c39

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Theorems.hex_6d.hex_e4.Thm_PositivityTheory_HtPt_Twhopf_translate_mem
import Theorems.hex_11.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mem_indOrder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Twhopf
theorem _root_.solution {R T : Type} [CommRing R] [CommGroup T] (H : Subgroup T) (A : Subalgebra R (H → R))
    (hA : IsHopfOrder A) : resOrder H.subtype (indOrder H.subtype A) = A := by
  classical
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.mp hx
    have h1 := (OrderApi.mem_indOrder _ A f).mp hf 1
    convert h1 using 1
    funext h
    simp [GlobalTheory.CompanionTheory.Ar.BT.pullFun]
  · intro a ha
    let f : T → R := fun x => if hx : x ∈ H then a ⟨x, hx⟩ else 0
    have hf : f ∈ indOrder H.subtype A := by
      rw [OrderApi.mem_indOrder]
      intro t
      by_cases ht : t ∈ H
      · have e : (fun h : H => f (t * H.subtype h)) = fun h => a (⟨t, ht⟩ * h) := by
          funext h
          simp only [f, Subgroup.coe_subtype]
          rw [dif_pos (H.mul_mem ht h.2)]
          rfl
        rw [e]
        exact translate_mem R H A hA a ha ⟨t, ht⟩
      · have e : (fun h : H => f (t * H.subtype h)) = 0 := by
          funext h
          simp only [f, Subgroup.coe_subtype, Pi.zero_apply]
          rw [dif_neg]
          intro hm
          exact ht (by simpa using H.mul_mem hm (H.inv_mem h.2))
        rw [e]
        exact A.zero_mem
    exact Subalgebra.mem_map.mpr ⟨f, hf, by
      funext h
      simp [GlobalTheory.CompanionTheory.Ar.BT.pullFun, f]⟩
end PositivityTheory.HtPt.Twhopf
