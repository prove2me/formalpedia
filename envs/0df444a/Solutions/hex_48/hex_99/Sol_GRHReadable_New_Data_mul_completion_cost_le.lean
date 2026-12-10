-- Prove2me | solution 1 for GRHReadable.New.Data.mul_completion_cost_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:42.267285+00:00
-- url     : https://prove2.me/submissions/7ed7168d-40dc-491c-be39-ab20b4240764

import Mathlib
import Definitions.hex_ca.hex_57.Def_GRHReadableT177
import Definitions.hex_a3.hex_96.Def_GRHReadableT182

section
-- module Solutions.GRHReadable.New.Determinant.Twist.LongForms
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theorem C: integral forms are long

The main result `New.Data.integral_forms_long` bounds from below the covolume plus twice the index
of a family of target forms that spans almost all of the target. The target forms are a twisted
lattice, and the bound follows from `New.TwistedLattice.covolume_add_index_nonneg` with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`.

In comments, `d` is the dimension `D.targetDim` of the target `D.targetForms`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe c y`: the family `y` of complex numbers, one for each pair `ι` of a prime `l` and an
  isomorphism `ℂ ≃ ℚ̄_l` (`PrimePadicIso`), has height at most `c`.
* `D.HasSmallRatios θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
-/

namespace New.Data

open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap

variable {P : Parameters} {D : Data P}

/-! ### Auxiliary forms -/

/-- The cost of completing a family to a basis: if `n ≥ (1 - 4 / b²) d` and `d = n + n'`, where
`d = D.targetDim`, then `n' (2 x₁² b² + b) ≤ d b`. That is, `n'` forms, each costing `2 x₁² b² + b`,
cost at most `d b` in total. -/
lemma mul_completion_cost_le_oai {n n' : ℕ} (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (h_card : D.targetDim = n + n') :
    n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.targetDim * D.b := by
  -- There are at most `4 d / b²` forms, and the factor `b⁻²` cancels the `b²` in their cost.
  have hb : 0 < D.b := HasLogBound.pos D
  have h_dim : (D.targetDim : ℝ) = n + n' := mod_cast h_card
  have h_few : (n' : ℝ) ≤ 4 / D.b ^ 2 * D.targetDim := by linarith
  have h_cost : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := D.le_of_hasLogBound
  calc n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b)
      ≤ 4 / D.b ^ 2 * D.targetDim * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by gcongr
    _ = D.targetDim * (4 * (2 * D.x₁ ^ 2 + D.b⁻¹)) := by field
    _ ≤ D.targetDim * D.b := by gcongr

/-! ### The inverse ratio -/

/-! ### The lower bound -/

end New.Data
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.mul_completion_cost_le_oai := @GRHReadable.New.Data.mul_completion_cost_le_oai
