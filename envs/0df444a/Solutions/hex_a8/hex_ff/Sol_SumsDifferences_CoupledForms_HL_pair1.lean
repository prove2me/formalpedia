-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_pair1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:02.85721+00:00
-- url     : https://prove2.me/submissions/6676e1b0-5c59-456e-90f7-a1b35074d9ed

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
public import Theorems.hex_80.hex_86.Thm_SumsDifferences_pushEntropy_productLaw_fst
public import Theorems.hex_2f.hex_81.Thm_SumsDifferences_pushEntropy_unif_of_injOn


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
    HL Γ [(1, 0, 0, 0), (0, 1, 0, 0)] = Real.log #Γ := by
  have hu : ∀ q ∈ Γ, 0 ≤ (fun _ => (#Γ : ℝ)⁻¹) q := fun _ _ => by positivity
  have e : HL Γ [(1, 0, 0, 0), (0, 1, 0, 0)]
      = pushEntropy (Γ ×ˢ Γ) (pw Γ) (fun q => (id q.1 : G × G)) :=
    pushEntropy_eq_of_comp (pw_nonneg Γ) (fun y => (y.headD 0, y.getD 1 0)) (fun p => [p.1, p.2])
      (fun q _ => by simp [form]) (fun q _ => by simp [form])
  rw [e, pw, pushEntropy_productLaw_fst hu hu (uniform_sum hΓ) (uniform_sum hΓ)]
  exact pushEntropy_unif_of_injOn (f := id) (fun a _ b _ h => h)
end SumsDifferences.CoupledForms
