-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.card_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:20.528412+00:00
-- url     : https://prove2.me/submissions/78a57a9f-2962-4115-a3df-d33a0ec3f84d

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution (d q : ℕ) (σ : Equiv.Perm (Fin q)) :
    Fintype.card {β : Fin q → Fin d // ∀ i, β i = β (σ i)} = d ^ ncyc σ := by
  classical
  have key : ∀ β : Fin q → Fin d, (∀ i, β i = β (σ i)) → ∀ x y, σ.SameCycle x y → β x = β y := by
    intro β hβ x y hxy
    obtain ⟨k, -, rfl⟩ := hxy.exists_pow_eq'
    clear hxy
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hβ]; exact ih
  let s := Equiv.Perm.SameCycle.setoid σ
  let e : {β : Fin q → Fin d // ∀ i, β i = β (σ i)} ≃ (Quotient s → Fin d) :=
    { toFun := fun β => Quotient.lift β.1 (fun x y hxy => key β.1 β.2 x y hxy)
      invFun := fun f => ⟨fun i => f (Quotient.mk s i), fun i => congrArg f (Quotient.sound
        (show σ.SameCycle i (σ i) from Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl σ i)))⟩
      left_inv := fun β => rfl
      right_inv := fun f => funext fun x => Quotient.inductionOn x fun i => rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d),
    Fintype.card_fin]
  rfl
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
