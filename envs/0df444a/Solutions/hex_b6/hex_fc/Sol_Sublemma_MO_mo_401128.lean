-- Prove2me | solution 1 for Sublemma.MO.mo_401128
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:53.345511+00:00
-- url     : https://prove2.me/submissions/034b48bc-2c5c-4a5d-97cd-d469b61b8bf9

import Mathlib
import Definitions.hex_14.hex_51.Def_Sublemma_Rem_mo_401128

set_option autoImplicit false

open Problem
universe u v

/-!
Both Bol identities are isotopy-invariant.

Let `(α, β, γ)` be an isotopy from the loop `(L, ·, e)` to the loop `(M, ∘, e')`, and put
`f = α⁻¹ e'`, `g = β⁻¹ e'`. Then `β b = γ (f b)` and `α a = γ (a g)`.

Left Bol: with `h f = e`, the left Bol identity at `(f, h, z)` gives `h (f z) = z`, so
`γ⁻¹ (m ∘ n) = α⁻¹ m · (h · γ⁻¹ n)`. Two applications of the left Bol identity in `L`
(at `(h, α⁻¹ v, ·)` and then at `(α⁻¹ u, h (α⁻¹ v · h), ·)`) give the left Bol identity in `M`.
Right Bol: a right Bol loop is a left Bol loop for the opposite operation `flip mul`, and
`(β, α, γ)` is an isotopy between the opposite loops, so the left case applies.
-/

open Problem

-- Left Bol argument as in the merged proof by @ivillar.
namespace OMA.MO401128

theorem left_part {L : Type u} {M : Type v} {mul : L → L → L} {e : L} {mul' : M → M → M}
    {e' : M} {α β γ : L ≃ M} (hL : IsLoop mul e) (hM : IsLoop mul' e')
    (hI : IsIsotopy mul mul' α β γ) (hB : LeftBol mul) : LeftBol mul' := by
  have hI' : ∀ x y, γ (mul x y) = mul' (α x) (β y) := hI
  have hB' : ∀ x y z, mul (mul x (mul y x)) z = mul x (mul y (mul x z)) := hB
  obtain ⟨f, hαf⟩ : ∃ f, α f = e' := ⟨_, α.apply_symm_apply e'⟩
  obtain ⟨g, hβg⟩ : ∃ g, β g = e' := ⟨_, β.apply_symm_apply e'⟩
  obtain ⟨h, hh, -⟩ := hL.right_div f e
  have lip (z) : mul h (mul f z) = z := by
    have := hB' f h z
    rw [hh, hL.mul_one] at this
    exact (hL.left_div f _).unique this.symm rfl
  have hαs (m) : γ.symm m = mul (α.symm m) g := by
    rw [Equiv.symm_apply_eq, hI', hβg, hM.mul_one, Equiv.apply_symm_apply]
  have hβs (m) : γ.symm m = mul f (β.symm m) := by
    rw [Equiv.symm_apply_eq, hI', hαf, hM.one_mul, Equiv.apply_symm_apply]
  have key (m n : M) : γ.symm (mul' m n) = mul (α.symm m) (mul h (γ.symm n)) := by
    rw [hβs n, lip, Equiv.symm_apply_eq, hI', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  intro u v w
  apply γ.symm.injective
  have hX : α.symm (mul' u (mul' v u)) =
      mul (α.symm u) (mul (mul h (mul (α.symm v) h)) (α.symm u)) := by
    refine (hL.right_div g _).unique rfl ?_
    rw [← hαs, key, key, hαs u, ← hB' h (α.symm v) (mul (α.symm u) g),
      ← hB' (α.symm u) (mul h (mul (α.symm v) h)) g]
  simp only [key]
  rw [hX, ← hB' h (α.symm v) (mul (α.symm u) (mul h (γ.symm w))),
    ← hB' (α.symm u) (mul h (mul (α.symm v) h)) (mul h (γ.symm w))]

end OMA.MO401128

open OMA.MO401128 in
theorem solution :
    (∀ (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M) (e' : M)
      (α β γ : L ≃ M), IsLoop mul e → IsLoop mul' e' → IsIsotopy mul mul' α β γ →
      LeftBol mul → LeftBol mul') ∧
    (∀ (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M) (e' : M)
      (α β γ : L ≃ M), IsLoop mul e → IsLoop mul' e' → IsIsotopy mul mul' α β γ →
      RightBol mul → RightBol mul') :=
  ⟨fun _ _ _ _ _ _ _ _ _ => left_part, fun _ _ _ _ _ _ _ _ _ hL hM hI hR x y z =>
    (left_part (mul := flip _) (mul' := flip _) ⟨hL.2, hL.1, hL.4, hL.3⟩ ⟨hM.2, hM.1, hM.4, hM.3⟩
      (fun x y => hI y x) (fun x y z => (hR x y z).symm) x y z).symm⟩
