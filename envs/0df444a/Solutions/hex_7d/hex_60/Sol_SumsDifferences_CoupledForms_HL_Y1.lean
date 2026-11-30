-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_Y1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:06.788571+00:00
-- url     : https://prove2.me/submissions/1f48ff78-a4e5-415d-a43d-617513786575

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_1a.hex_a9.Thm_SumsDifferences_CoupledForms_HL_single
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_6e.hex_ad.Thm_SumsDifferences_CoupledEntropy_pushWeight_snd_eq_margSnd
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum
public import Theorems.hex_80.hex_86.Thm_SumsDifferences_pushEntropy_productLaw_fst


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : HL Γ [(0, 1, 0, 0)] = ent (margSnd Γ) := by
  rw [HL_single]
  have e : (form ((0, 1, 0, 0) : V4) : (G × G) × (G × G) → G) = fun q => Prod.snd q.1 := by
    funext q; simp [form]
  rw [e, pw, pushEntropy_productLaw_fst (fun _ _ => by positivity) (fun _ _ => by positivity)
    (uniform_sum hΓ) (uniform_sum hΓ), pushEntropy_eq_ent (pushWeight_snd_eq_margSnd Γ)]
end SumsDifferences.CoupledForms
