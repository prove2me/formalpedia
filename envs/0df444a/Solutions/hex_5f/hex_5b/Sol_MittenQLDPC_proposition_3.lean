-- Prove2me | solution 1 for MittenQLDPC.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:02:21.337791+00:00
-- url     : https://prove2.me/submissions/200e81d8-645c-44f5-a9e7-893d4216dfc7

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_5f5ba948

open scoped commutatorElement

/-- In `F₂[G]`, every element is its own additive inverse. -/
lemma add_self {G : Type*} [Group G] (x : GA G) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

variable {G : Type*} [Group G] [Fintype G]

/-- `c σ = σ` for `c ∈ [G, G]`. -/
lemma gOf_mul_commSum {c : G} (hc : c ∈ commutator G) : gOf c * commSum G = commSum G := by
  unfold commSum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => c * k) (fun k => c⁻¹ * k) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ hc ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) ha
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    exact (map_mul (MonoidAlgebra.of (ZMod 2) G) c a).symm

/-- `g σ = σ g` for `g ∈ G`. -/
lemma gOf_mul_commSum_comm (g : G) : gOf g * commSum G = commSum G * gOf g := by
  unfold commSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun k => g * k * g⁻¹) (fun k => g⁻¹ * k * g) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (inferInstance : (commutator G).Normal).conj_mem a ha g
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := (inferInstance : (commutator G).Normal).conj_mem a ha g⁻¹
    simpa using this
  · intro a _
    group
  · intro a _
    group
  · intro a _
    rw [← map_mul, ← map_mul]
    congr 1
    group

/-- `g h σ = h g σ` for `g, h ∈ G`. -/
lemma mul_comm_commSum_of (g h : G) :
    gOf g * gOf h * commSum G = gOf h * gOf g * commSum G := by
  have hc : (g * h)⁻¹ * (h * g) ∈ commutator G := by
    have : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [this, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have key : gOf h * gOf g = gOf g * gOf h * gOf ((g * h)⁻¹ * (h * g)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    group
  rw [key, mul_assoc (gOf g * gOf h), gOf_mul_commSum hc]

/-- `a b σ = b a σ` for all `a, b ∈ F₂[G]`. -/
lemma mul_comm_commSum (a b : GA G) : a * b * commSum G = b * a * commSum G := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => exact mul_comm_commSum_of g h
    | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
    | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, hx]
  | add x y hx hy => simp only [add_mul, mul_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, mul_smul_comm, hx]

end P2M_5f5ba948

theorem solution (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (∀ g : G, gOf g * commSum G = commSum G * gOf g) ∧
    (∀ c ∈ commutator G, (1 + gOf c) * commSum G = 0) ∧
    ∀ a b : GA G, (a * b + b * a) * commSum G = 0 := by
  refine ⟨fun g => P2M_5f5ba948.gOf_mul_commSum_comm g, fun c hc => ?_, fun a b => ?_⟩
  · rw [add_mul, one_mul, P2M_5f5ba948.gOf_mul_commSum hc, P2M_5f5ba948.add_self]
  · rw [add_mul, P2M_5f5ba948.mul_comm_commSum a b, P2M_5f5ba948.add_self]

