-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_le_mul_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:35:20.306145+00:00
-- url     : https://prove2.me/submissions/0bffa008-0fdc-48dc-8f4c-c4f8c2a98b12

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [Finite B] [Finite C] (f : A →+ B)
    (g : C → A) (hg : ∀ a, f a = 0 → ∃ c, g c = a) : Finite A ∧ Nat.card A ≤ Nat.card C * Nat.card B := by
  classical
  have hsec : ∀ x : A, ∃ c : C, g c = x - Function.invFun f (f x) := fun x => by
    apply hg
    rw [map_sub, sub_eq_zero]
    exact (Function.invFun_eq (f := f) ⟨x, rfl⟩).symm
  choose σ hσ using hsec
  have hinj : Injective fun x : A => (σ x, f x) := fun x y hxy => by
    have h1 : σ x = σ y := congrArg Prod.fst hxy
    have h2 : f x = f y := congrArg Prod.snd hxy
    have e1 := hσ x
    have e2 := hσ y
    rw [h1, h2] at e1
    exact sub_left_injective (e1.symm.trans e2)
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ hinj
end ReciprocityTheory.DiscreteGroups.LocalClassField
