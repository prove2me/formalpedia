-- Prove2me | solution 1 for ThreeFlow.bd_modify
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:04:12.151498+00:00
-- url     : https://prove2.me/submissions/441e6246-5acc-46b3-91c6-292e546f7484

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_15.hex_ed.Thm_ThreeFlow_bd_eq_sum_kappa

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F) (g : E → ZMod 3) (v : V) :
    M'.bd g v + ∑ e ∈ F, kappa M g v e = M.bd g v + ∑ e ∈ F, kappa M' g v e := by
  set T := M.act ∪ M'.act ∪ F
  rw [bd_eq_sum_kappa M g v T (subset_union_left.trans subset_union_left),
    bd_eq_sum_kappa M' g v T (subset_union_right.trans subset_union_left)]
  have hF : F ⊆ T := subset_union_right
  rw [← sum_sdiff hF, ← sum_sdiff hF]
  have : ∑ e ∈ T \ F, kappa M' g v e = ∑ e ∈ T \ F, kappa M g v e := by
    refine sum_congr rfl fun e he => ?_
    have heF := (mem_sdiff.mp he).2
    obtain ⟨h1, h2⟩ := h e heF
    by_cases ha : e ∈ M.act
    · obtain ⟨hs, ht⟩ := h2 ha
      simp [kappa, ha, h1.mp ha, hs, ht]
    · have ha' : e ∉ M'.act := fun h' => ha (h1.mpr h')
      simp [kappa, ha, ha']
  rw [this]
  ring
end ThreeFlow
