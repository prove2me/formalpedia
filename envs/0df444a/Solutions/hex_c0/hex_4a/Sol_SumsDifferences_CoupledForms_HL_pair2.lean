-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_pair2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:35:56.393709+00:00
-- url     : https://prove2.me/submissions/4bbbddb4-b80e-49eb-917c-5dfc806bc8c6

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_ac.hex_49.Thm_SumsDifferences_CoupledForms_HL_swap
public import Theorems.hex_a8.hex_ff.Thm_SumsDifferences_CoupledForms_HL_pair1

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) :
    HL Γ [(0, 0, 1, 0), (0, 0, 0, 1)] = Real.log #Γ := by
  have := HL_swap Γ [(1, 0, 0, 0), (0, 1, 0, 0)]
  simp only [List.map_cons, List.map_nil, sw4] at this
  rw [this, HL_pair1 hΓ]
end SumsDifferences.CoupledForms
