-- Prove2me | solution 1 for UnitaryProducts.maxEntryNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:18.181523+00:00
-- url     : https://prove2.me/submissions/150f36d1-5e87-472f-82b4-d471f71542b7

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
theorem _root_.solution {A : 𝕄} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i j, ‖A i j‖ ≤ c) :
    (maxEntryNorm A : ℝ) ≤ c :=
  NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦
    (by exact_mod_cast hc i j : ‖A i j‖₊ ≤ ⟨c, hc0⟩))
end UnitaryProducts
