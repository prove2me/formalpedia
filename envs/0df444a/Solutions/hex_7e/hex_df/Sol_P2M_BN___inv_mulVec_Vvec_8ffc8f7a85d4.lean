-- Prove2me | solution 1 for P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:13:20.74384+00:00
-- url     : https://prove2.me/submissions/40d10008-aec2-4ce1-8cba-fd895bd0ead2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_26.Thm_P2M_BN___isUnit_a95a6e36eb65

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) :
    (𝒜 t q)⁻¹ *ᵥ Vvec t q = Pi.single 0 1 := by
  haveI := (𝒜_isUnit t q hq).invertible
  exact inv_mulVec_eq_vec rfl
end BN
