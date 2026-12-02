-- Prove2me | solution 1 for UnitaryProducts.maxRowSum_le_sparsity_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:36.917747+00:00
-- url     : https://prove2.me/submissions/8be1a34b-b516-402d-b91b-311169db9cae

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Theorems.hex_0f.hex_6e.Thm_UnitaryProducts_sum_norm_row_le

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} {s : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hs : RowSparse s A) (hc : ∀ i j, ‖A i j‖ ≤ c) : (maxRowSum A : ℝ) ≤ s * c := by
  change (maxRowSum A : ℝ) ≤ (⟨s * c, mul_nonneg (Nat.cast_nonneg s) hc0⟩ : ℝ≥0)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_sum]
    simp only [coe_nnnorm]
    exact sum_norm_row_le hs hc i))
end UnitaryProducts
