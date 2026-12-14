-- Prove2me | solution 1 for HardyCausaloid.eq22_product_expansion
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:51:16.496935+00:00
-- url     : https://prove2.me/submissions/ccd96cfd-6a8d-4941-bb4e-bd3b8988aee5

import Mathlib
import Definitions.hex_bc.hex_dd.Def_HardyCausaloid_Model
import Definitions.hex_f2.hex_3f.Def_HardyCausaloid_Region
import Definitions.hex_41.hex_f8.Def_HardyCausaloid_Fiducial

set_option autoImplicit false

open HardyCausaloid

namespace P2M_6cf8e55d

lemma glue_union_joinLab {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X]
    {O₁ O₂ : Finset X} (α₁ : Lab Setting Outcome O₁) (α₂ : Lab Setting Outcome O₂)
    (s : ∀ x, Label Setting Outcome x) :
    glue (O₁ ∪ O₂) (joinLab α₁ α₂) s = glue O₁ α₁ (glue O₂ α₂ s) := by
  funext x
  simp only [glue, joinLab]
  by_cases h1 : x ∈ O₁
  · simp [h1]
  · by_cases h2 : x ∈ O₂
    · simp [h1, h2]
    · simp [h1, h2]

lemma glue_comm {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X]
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂) (α₁ : Lab Setting Outcome O₁)
    (α₂ : Lab Setting Outcome O₂) (s : ∀ x, Label Setting Outcome x) :
    glue O₁ α₁ (glue O₂ α₂ s) = glue O₂ α₂ (glue O₁ α₁ s) := by
  funext x
  simp only [glue]
  by_cases h1 : x ∈ O₁
  · have h2 : x ∉ O₂ := Finset.disjoint_left.mp hO h1
    simp [h1, h2]
  · simp [h1]

end P2M_6cf8e55d

open P2M_6cf8e55d

theorem solution {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X] (M : Model Setting Outcome)
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂)
    (Ω₁ : Finset (Lab Setting Outcome O₁)) (Ω₂ : Finset (Lab Setting Outcome O₂))
    (r₁ : Lab Setting Outcome O₁ → Ω₁ → ℝ) (r₂ : Lab Setting Outcome O₂ → Ω₂ → ℝ)
    (h₁ : ∀ α₁ s, regionTable M O₁ α₁ s = r₁ α₁ ⬝ᵥ stateVec (regionTable M O₁) Ω₁ s)
    (h₂ : ∀ α₂ s, regionTable M O₂ α₂ s = r₂ α₂ ⬝ᵥ stateVec (regionTable M O₂) Ω₂ s)
    (α₁ : Lab Setting Outcome O₁) (α₂ : Lab Setting Outcome O₂)
    (s : ∀ x, Label Setting Outcome x) :
    regionTable M (O₁ ∪ O₂) (joinLab α₁ α₂) s =
      ∑ l₁ : Ω₁, ∑ l₂ : Ω₂,
        r₁ α₁ l₁ * r₂ α₂ l₂ * regionTable M (O₁ ∪ O₂) (joinLab l₁.1 l₂.1) s := by
  have key : ∀ (β₁ : Lab Setting Outcome O₁) (β₂ : Lab Setting Outcome O₂),
      regionTable M (O₁ ∪ O₂) (joinLab β₁ β₂) s = regionTable M O₁ β₁ (glue O₂ β₂ s) := by
    intro β₁ β₂
    simp only [regionTable, glue_union_joinLab]
  have key2 : ∀ (β₁ : Lab Setting Outcome O₁) (β₂ : Lab Setting Outcome O₂),
      regionTable M O₁ β₁ (glue O₂ β₂ s) = regionTable M O₂ β₂ (glue O₁ β₁ s) := by
    intro β₁ β₂
    simp only [regionTable, glue_comm hO]
  rw [key, h₁]
  simp only [dotProduct, stateVec]
  refine Finset.sum_congr rfl (fun l₁ _ => ?_)
  rw [key2, h₂]
  simp only [dotProduct, stateVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l₂ _ => ?_)
  rw [key, key2]
  ring

