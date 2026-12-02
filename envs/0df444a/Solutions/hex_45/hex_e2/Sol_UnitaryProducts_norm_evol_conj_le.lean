-- Prove2me | solution 1 for UnitaryProducts.norm_evol_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:31.960166+00:00
-- url     : https://prove2.me/submissions/da0358d9-05d1-4b89-beb6-20eeebb6b1e9

module
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set UnitaryProducts.Corrector MeasureTheory Real
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (X : 𝕄) (t : ℝ) :
    ‖evol A (-t) * X * evol A t‖ ≤ ‖X‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (evol_mem_unitary hA t),
    CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary hA (-t))]
end UnitaryProducts
