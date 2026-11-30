-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HL_indep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:50.578109+00:00
-- url     : https://prove2.me/submissions/58c447ff-e3f5-46c7-acfd-a45281a19fb2

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_bc.hex_ce.Thm_SumsDifferences_CoupledForms_HL_pair
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum
public import Theorems.hex_80.hex_86.Thm_SumsDifferences_pushEntropy_productLaw_fst
public import Theorems.hex_3f.hex_2f.Thm_SumsDifferences_pushEntropy_productLaw_pair
public import Theorems.hex_d5.hex_a7.Thm_SumsDifferences_pushEntropy_productLaw_snd


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) (l₁ l₂ : List V4)
    (h₁ : ∀ c ∈ l₁, c.2.2 = (0, 0)) (h₂ : ∀ c ∈ l₂, c.1 = 0 ∧ c.2.1 = 0) :
    HL Γ (l₁ ++ l₂) = HL Γ l₁ + HL Γ l₂ := by
  have hu : ∀ q ∈ Γ, 0 ≤ (fun _ => (#Γ : ℝ)⁻¹) q := fun _ _ => by positivity
  have key := pushEntropy_productLaw_pair hu hu (uniform_sum hΓ) (uniform_sum hΓ)
    (fun p : G × G => l₁.map fun c => form c (p, (0 : G × G)))
    (fun p : G × G => l₂.map fun c => form c ((0 : G × G), p))
  have f1 : ∀ q : (G × G) × (G × G), ∀ c ∈ l₁, form c q = form c (q.1, (0 : G × G)) := by
    intro q c hc; have := h₁ c hc; simp only [form, Prod.fst_zero, Prod.snd_zero, smul_zero,
      add_zero]; rw [show c.2.2 = (0, 0) from this]; simp
  have f2 : ∀ q : (G × G) × (G × G), ∀ c ∈ l₂, form c q = form c ((0 : G × G), q.2) := by
    intro q c hc; have := h₂ c hc; simp only [form, Prod.fst_zero, Prod.snd_zero, smul_zero,
      zero_add]; rw [this.1, this.2]; simp
  have e1 : HL Γ l₁ = pushEntropy (Γ ×ˢ Γ) (pw Γ)
      (fun q => l₁.map fun c => form c (q.1, (0 : G × G))) := by
    unfold HL; congr 1; funext q; exact List.map_congr_left (f1 q)
  have e2 : HL Γ l₂ = pushEntropy (Γ ×ˢ Γ) (pw Γ)
      (fun q => l₂.map fun c => form c ((0 : G × G), q.2)) := by
    unfold HL; congr 1; funext q; exact List.map_congr_left (f2 q)
  rw [e1, e2, pw, pushEntropy_productLaw_fst hu hu (uniform_sum hΓ) (uniform_sum hΓ)
    (fun p : G × G => l₁.map fun c => form c (p, (0 : G × G))),
    pushEntropy_productLaw_snd hu hu (uniform_sum hΓ) (uniform_sum hΓ)
    (fun p : G × G => l₂.map fun c => form c ((0 : G × G), p)), ← key, ← HL_pair]
  unfold pw
  congr 1
  funext q
  exact Prod.ext (List.map_congr_left (f1 q)) (List.map_congr_left (f2 q))
end SumsDifferences.CoupledForms
