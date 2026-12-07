-- Prove2me | solution 2 for ReaderSel.left_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:46:23.075692+00:00
-- url     : https://prove2.me/submissions/b161e1b0-b0aa-43dd-9255-7885e4d7e181

module
public import Definitions.hex_62.hex_c0.Def_LeanPool_FormalLearningTheory_PureMath_ReaderMonad
set_option autoImplicit true
@[expose] public section
public section
universe u v w
theorem solution {ι : Type u} {α : Type v} {γ : Type w}
    (i₀ : ι) (f : α → γ)
    (g : γ → ReaderSel ι α γ) (a : α) :
    (ReaderSel.pure i₀ f |>.bind g).eval a = (g (f a)).eval a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
