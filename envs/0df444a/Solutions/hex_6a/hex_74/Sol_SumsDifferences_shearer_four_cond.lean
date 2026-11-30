-- Prove2me | solution 1 for SumsDifferences.shearer_four_cond
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:03.284299+00:00
-- url     : https://prove2.me/submissions/5055261c-582f-43c3-97ec-1b643128771f

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
public import Theorems.hex_1d.hex_a3.Thm_SumsDifferences_shearer_four_joint

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable {ζ κ : Type*} [DecidableEq ζ] [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (Y₁ Y₂ Y₃ Y₄ : ι → ζ) (V : ι → κ) :
    3 * condEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i)) V
      ≤ condEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i)) V
        + condEntropy s p (fun i => (Y₁ i, Y₂ i, Y₄ i)) V
        + condEntropy s p (fun i => (Y₁ i, Y₃ i, Y₄ i)) V
        + condEntropy s p (fun i => (Y₂ i, Y₃ i, Y₄ i)) V := by
  classical
  have key := shearer_four_joint hp hsum Y₁ Y₂ Y₃ Y₄ V
  have e4 : pushEntropy s p (fun i => ((Y₁ i, Y₂ i, Y₃ i, Y₄ i), V i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × ζ × ζ) × κ => (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2))
      (fun z : ζ × ζ × ζ × ζ × κ => ((z.1, z.2.1, z.2.2.1, z.2.2.2.1), z.2.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e123 : pushEntropy s p (fun i => ((Y₁ i, Y₂ i, Y₃ i), V i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × ζ) × κ => (z.1.1, z.1.2.1, z.1.2.2, z.2))
      (fun z : ζ × ζ × ζ × κ => ((z.1, z.2.1, z.2.2.1), z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e124 : pushEntropy s p (fun i => ((Y₁ i, Y₂ i, Y₄ i), V i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × ζ) × κ => (z.1.1, z.1.2.1, z.1.2.2, z.2))
      (fun z : ζ × ζ × ζ × κ => ((z.1, z.2.1, z.2.2.1), z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e134 : pushEntropy s p (fun i => ((Y₁ i, Y₃ i, Y₄ i), V i))
      = pushEntropy s p (fun i => (Y₁ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × ζ) × κ => (z.1.1, z.1.2.1, z.1.2.2, z.2))
      (fun z : ζ × ζ × ζ × κ => ((z.1, z.2.1, z.2.2.1), z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e234 : pushEntropy s p (fun i => ((Y₂ i, Y₃ i, Y₄ i), V i))
      = pushEntropy s p (fun i => (Y₂ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × ζ) × κ => (z.1.1, z.1.2.1, z.1.2.2, z.2))
      (fun z : ζ × ζ × ζ × κ => ((z.1, z.2.1, z.2.2.1), z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [condEntropy, e4, e123, e124, e134, e234]
  linarith
end SumsDifferences
