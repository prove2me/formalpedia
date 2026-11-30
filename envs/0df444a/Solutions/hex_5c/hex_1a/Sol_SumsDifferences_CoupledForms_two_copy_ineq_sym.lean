-- Prove2me | solution 1 for SumsDifferences.CoupledForms.two_copy_ineq_sym
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:05.988002+00:00
-- url     : https://prove2.me/submissions/07a9b154-d49e-450c-ba38-b1dbb12e60f2

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_82.hex_84.Thm_SumsDifferences_CoupledForms_card_mirror
public import Theorems.hex_e3.hex_69.Thm_SumsDifferences_CoupledForms_ent_P_mirror
public import Theorems.hex_55.hex_e1.Thm_SumsDifferences_CoupledForms_two_copy_ineq


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q') {X Y : Finset G}
    (hXY : Γ ⊆ X ×ˢ Y) :
    22882 * Real.log #Γ ≤ 5820 * Real.log #(X + Y)
      + 8694 * ent (P (margFst Γ) (margSnd Γ) 1 1)
      + 11645 * (ent (P (margFst Γ) (margSnd Γ) 1 0) + ent (P (margFst Γ) (margSnd Γ) 0 1))
      + 685 * (ent (P (margFst Γ) (margSnd Γ) 2 0) + ent (P (margFst Γ) (margSnd Γ) 0 2)) := by
  have h1 := two_copy_ineq hΓ hinj hXY
  have hΓ' : (mirror Γ).Nonempty := hΓ.image _
  have hinj' : ∀ q ∈ mirror Γ, ∀ q' ∈ mirror Γ, q.1 - q.2 = q'.1 - q'.2 → q = q' := by
    intro q hq q' hq' hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq'
    have : a = b := hinj a ha b hb (by simp only [neg_sub_neg] at hd; exact hd)
    rw [this]
  have hXY' : mirror Γ ⊆ (-Y) ×ˢ (-X) := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    have := hXY ha
    rw [Finset.mem_product] at this ⊢
    exact ⟨Finset.neg_mem_neg this.2, Finset.neg_mem_neg this.1⟩
  have h2 := two_copy_ineq hΓ' hinj' hXY'
  have hc : #((-Y) + (-X)) = #(X + Y) := by
    rw [← neg_add, Finset.card_neg, add_comm]
  rw [hc, card_mirror, ent_P_mirror, ent_P_mirror, ent_P_mirror, ent_P_mirror, ent_P_mirror] at h2
  linarith
end SumsDifferences.CoupledForms
