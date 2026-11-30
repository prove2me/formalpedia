-- Prove2me | solution 1 for monotoneOn_of_rderiv_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:35.721449+00:00
-- url     : https://prove2.me/submissions/ad62189c-7f36-453e-8d40-9f6bda7efee6

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d6.hex_ef.Thm_sub_le_integral_of_rderiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
theorem _root_.solution {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hpos : ∀ x ∈ Ico a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have := sub_le_integral_of_rderiv (f := fun t => -f t) (f' := fun t => -f' t) (g := fun _ => 0)
    hxy (hf.mono hsub).neg
    (fun t ht => (hf' t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩).neg) continuousOn_const
    (fun t ht => by simpa using hpos t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩)
  simp at this
  linarith
