-- Prove2me | solution 1 for P2M_BN__Mat_isUnit_dd71d659b929
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:14:43.488875+00:00
-- url     : https://prove2.me/submissions/83926b76-f9d6-4326-8a44-226142209ebf

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_38.hex_63.Thm_P2M_BN__Mat_posDef_8c5a60f9cd35

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    IsUnit (𝒦Mat t q γ) :=
  (𝒦Mat_posDef t q γ hq hγ).isUnit
end BN
