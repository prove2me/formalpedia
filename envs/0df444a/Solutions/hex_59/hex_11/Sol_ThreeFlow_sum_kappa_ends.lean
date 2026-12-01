-- Prove2me | solution 1 for ThreeFlow.sum_kappa_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:54.400359+00:00
-- url     : https://prove2.me/submissions/27b16a59-a9e4-4236-9e8c-592c82075c10

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_a0.hex_11.Thm_ThreeFlow_Ends_kappa_other
public import Theorems.hex_26.hex_28.Thm_ThreeFlow_Inst_EdgeUV_kappa_other
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {e : E} {a b : V} (h : Ends M e a b) (hab : a ≠ b)
    (g : E → ZMod 3) (A : Finset V) :
    ∑ v ∈ A, kappa M g v e = (if a ∈ A then kappa M g a e else 0) +
      (if b ∈ A then kappa M g b e else 0) := by
  have : ∀ v ∈ A, kappa M g v e = (if v = a then kappa M g a e else 0) +
      (if v = b then kappa M g b e else 0) := by
    intro v _
    by_cases hva : v = a
    · subst hva
      simp [hab]
    · by_cases hvb : v = b
      · subst hvb
        simp [hva]
      · simp [hva, hvb, h.kappa_other g hva hvb]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', sum_ite_eq']
end ThreeFlow
