-- Prove2me | solution 1 for UnitaryProducts.norm_entry_le_maxEntryNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:52.351395+00:00
-- url     : https://prove2.me/submissions/78daff29-24fc-4219-80ae-58612f233522

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (A : 𝕄) (i j : Fin d) :
    ‖A i j‖ ≤ (maxEntryNorm A : ℝ) := by
  exact_mod_cast (le_sup (f := fun j ↦ ‖A i j‖₊) (mem_univ j)).trans
    (le_sup (f := fun i ↦ univ.sup fun j ↦ ‖A i j‖₊) (mem_univ i))
end UnitaryProducts
