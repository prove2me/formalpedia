-- Prove2me | solution 1 for UnitaryProducts.Paper.unitary_product_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:18.167241+00:00
-- url     : https://prove2.me/submissions/09d68fd6-acb7-4047-9c24-9bd217999bbd

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_3c.hex_fe.Thm_UnitaryProducts_Paper_exists_isHermitian_evol_eq_of_unitary

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution :
    ∀ (n : ℕ) (U : ℕ → 𝕄), (∀ j < n, star (U j) * U j = 1) →
      ∃ A : ℕ → 𝕄, (∀ j, (A j).IsHermitian) ∧ (∀ j < n, UnitaryProducts.evol (A j) 1 = U j) ∧
        UnitaryProducts.pieceProduct (fun _ ↦ 1) A n = ((List.range n).map U).reverse.prod := by
  intro n U hU
  -- Step 1: a Hermitian logarithm of each factor; `A j = 0` for `j ≥ n`. Every choice works.
  have hex : ∀ j, ∃ B : 𝕄, B.IsHermitian ∧ (j < n → UnitaryProducts.evol B 1 = U j) := fun j ↦
    if hj : j < n then
      (exists_isHermitian_evol_eq_of_unitary (hU j hj)).imp fun B h ↦ ⟨h.1, fun _ ↦ h.2⟩
    else ⟨0, Matrix.isHermitian_zero, fun h ↦ absurd h hj⟩
  choose A hA hAU using hex
  refine ⟨A, hA, hAU, ?_⟩
  -- Step 2: by induction, the first m unit pieces give U_{m-1} ⋯ U_0.
  have hprod : ∀ m ≤ n,
      UnitaryProducts.pieceProduct (fun _ ↦ 1) A m = ((List.range m).map U).reverse.prod := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      change UnitaryProducts.evol (A m) 1 * UnitaryProducts.pieceProduct (fun _ ↦ 1) A m = _
      rw [ih (Nat.le_of_succ_le hm), hAU m hm, List.range_succ, List.map_append,
        List.map_singleton, List.reverse_append, List.reverse_singleton, List.prod_append,
        List.prod_singleton]
  exact hprod n le_rfl
end UnitaryProducts.Paper
