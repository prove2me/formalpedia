-- Prove2me | solution 1 for SixFlow.MG.shadow_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:58.511359+00:00
-- url     : https://prove2.me/submissions/904f210b-36e3-4775-8c36-7317bf6d3beb

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_5e.hex_f4.Thm_SixFlow_MG_shadow_adj

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {Q Q' : Finset E} (h : Q ⊆ Q') : M.shadow Q ≤ M.shadow Q' := by
  intro a b hab
  rw [shadow_adj] at hab ⊢
  obtain ⟨⟨e, he, he'⟩, hne⟩ := hab
  exact ⟨⟨e, h he, he'⟩, hne⟩
end SixFlow.MG
