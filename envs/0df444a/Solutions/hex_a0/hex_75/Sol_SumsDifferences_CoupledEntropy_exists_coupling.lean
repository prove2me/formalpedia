-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.exists_coupling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:23.735325+00:00
-- url     : https://prove2.me/submissions/27b2acda-5e8d-4ba7-83c0-f7c85841c10e

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (X Y : Finset G) :
    ∃ Γ : Finset (G × G), Γ ⊆ X ×ˢ Y ∧ #Γ = #(X - Y) ∧
      ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q' := by
  classical
  have hrep : ∀ z ∈ X - Y, ∃ q ∈ X ×ˢ Y, q.1 - q.2 = z := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  let r : G → G × G := fun z => if h : ∃ q ∈ X ×ˢ Y, q.1 - q.2 = z then h.choose else 0
  have hr : ∀ z ∈ X - Y, r z ∈ X ×ˢ Y ∧ (r z).1 - (r z).2 = z := by
    intro z hz
    have h := hrep z hz
    simp only [r, dif_pos h]
    exact h.choose_spec
  have hinj : Set.InjOn r ((X - Y : Finset G) : Set G) := by
    intro z hz z' hz' e
    rw [Finset.mem_coe] at hz hz'
    rw [← (hr z hz).2, ← (hr z' hz').2, e]
  refine ⟨(X - Y).image r, ?_, Finset.card_image_of_injOn hinj, ?_⟩
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    exact (hr z hz).1
  · intro q hq q' hq' e
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hq'
    rw [(hr z hz).2, (hr z' hz').2] at e
    rw [e]
end SumsDifferences.CoupledEntropy
