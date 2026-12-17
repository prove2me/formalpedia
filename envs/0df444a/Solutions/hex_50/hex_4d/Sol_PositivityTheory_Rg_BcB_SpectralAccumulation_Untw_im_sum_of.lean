-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Untw.im_sum_of
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:41.605184+00:00
-- url     : https://prove2.me/submissions/31f10f51-0f62-42f9-8180-17cf6ed487d2

import Mathlib

noncomputable section
open scoped Classical
open NumberField IsDedekindDomain MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem solution {s : Multiset ℂ} {c : ℝ} (h : ∀ x ∈ s, x.im = c) :
    s.sum.im = (Multiset.card s : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_im, ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)),
      h a (Multiset.mem_cons_self a s), Multiset.card_cons]
    push_cast; ring

