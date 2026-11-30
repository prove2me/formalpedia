-- Prove2me | solution 1 for Cosmology.FLRW.einsteinTensor_ofCosmology_iff_friedmann
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:37:31.725407+00:00
-- url     : https://prove2.me/submissions/5d8b8889-3e58-4b84-8dfb-554489931e2f

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_73.hex_99.Def_PhyslibFLRWCoordinates
import Definitions.hex_da.hex_83.Def_PhyslibPhysicalCosmology
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

section

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!
# Time as an inner product space

## i. Overview

In this module we equip the affine type `Time` with a real inner product space structure,
choosing the implicit origin represented by `Time.mk 0`. The units and orientation agree with the
real-valued displacements defined in `Physlib.SpaceAndTime.Time.Basic`.

We note that this is the version of time most often used in undergraduate and
non-mathematical physics.

The choice of units or origin can be made on a case-by-case basis, as
long as they are done consistently. However, since the choice of units and origin is
left implicit, Lean will not catch inconsistencies in the choice of units or origin when
working with `Time`.

For example, for the classical mechanics system corresponding to the harmonic oscillator,
one can take the origin of time to be the time at which the initial conditions are specified,
and the units can be taken as anything as long as the units chosen for time `t` and
the angular frequency `ω` are consistent.

With this choice, `Time` becomes a 1d vector space over `ℝ` with an inner product.

## ii. Key results

- `toRealCLE` : The continuous linear equivalence from `Time` to `ℝ`.

## iii. Table of contents

- A. Instances on Time
  - A.1. Natural numbers as elements of `Time`
  - A.2. Real numbers as elements of `Time`
  - A.3. Time is inhabited
  - A.4. The order on `Time`
  - A.5. Addition of times
  - A.6. Negation of times
  - A.7. Subtraction of times
  - A.8. Scalar multiplication of time
  - A.9. Module on `Time`
  - A.10. Norm of time
  - A.11. Inner product on `Time`
  - A.12. Decidability of `Time`
  - A.13. Measurability of `Time`
- B. Basis of `Time`
- C. Maps from `Time` to `ℝ`

## iv. References

* None.
-/


namespace Time

/-!

## A. Instances on Time

-/

/-!

### A.1. Natural numbers as elements of `Time`

-/





















@[simp]
private lemma eq_one_iff (t : Time) : t = 1 ↔ t.val = 1 := by simp [Time.ext_iff]

/-!

### A.2. Real numbers as elements of `Time`

-/









/-!

### A.3. Time is inhabited

-/





/-!

### A.4. The order on `Time`

-/









/-!

### A.5. Addition of times

-/





/-!

### A.6. Negation of times

-/





/-!

### A.7. Subtraction of times

-/





/-!

### A.8. Scalar multiplication of time

-/





/-!

### A.9. Module on `Time`

-/







/-!

### A.10. Norm of time

-/















/-!

### A.11. Inner product on `Time`

-/

open InnerProductSpace







/-!

### A.12. Decidability of `Time`

-/



/-!

### A.13. Measurability of `Time`

-/




/-!

## B. Basis of `Time`

-/
open MeasureTheory













/-!

## C. Maps from `Time` to `ℝ`

-/



















end Time

end

section

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev, Zhi Kai Pong, Joseph Tooby-Smith
-/

/-!

# Time Derivatives

## i. Overview

In this module we define and prove basic lemmas about derivatives of functions on `Time`.

## ii. Key results

- `deriv` : The derivative of a function `Time → M` at a given time.
- `manifoldDeriv` : The derivative of a function from `Time` to a manifold.
- `derivVec` : The derivative of a function from `Time` into a torsor, such as `Space d`,
  valued in the vector space of displacements of that torsor.
- `hasDerivAt_comp_toRealCLE_symm` : The time derivative as a `HasDerivAt` on `ℝ`, for a curve
  reparametrised through the canonical equivalence `toRealCLE.symm : ℝ ≃L[ℝ] Time`.
- `deriv_comp_toRealCLE_of_hasDerivAt` : Its converse, a `HasDerivAt` on `ℝ` read as the time
  derivative of the curve pulled back to `Time` through `toRealCLE`.
- `hasDerivAt_mk_of_differentiableAt` and `deriv_eq_of_hasDerivAt` : The same two bridges for a
  real-valued curve `f : Time → ℝ`, stated at `t : Time` through the curve `τ ↦ f ⟨τ⟩` on `ℝ`.
- `deriv_comp_neg` and `deriv_deriv_comp_neg` : The first and second time derivatives under the
  reversal of time `t ↦ -t`.

## iii. Table of contents

- A. The definition of the derivative
  - A.1. Derivatives of functions into vector spaces
  - A.2. The derivative through the canonical equivalence with `ℝ`
  - A.3. Derivatives of functions into manifolds
  - A.4. Derivatives of functions into torsors
- B. Linearlity properties of the derivative
- C. Derivative of constant functions
- D. Smoothness properties and the reversal of time
- E. Derivatives of components
- F. Derivatives of trajectories into `Space`

## iv. References

* None.
-/


namespace Time

variable {M : Type} {d : ℕ} {t : Time}

/-!

## A. The definition of the derivative

-/

/-!

### A.1. Derivatives of functions into vector spaces

-/






/-!

### A.2. The derivative through the canonical equivalence with `ℝ`

`Time` is identified with `ℝ` by the continuous linear equivalence `toRealCLE`. Precomposing a
curve `w : Time → M` with `toRealCLE.symm : ℝ ≃L[ℝ] Time` gives a curve on `ℝ`, whose Mathlib
derivative (`HasDerivAt`) at `τ` is the time derivative `∂ₜ w` evaluated at `toRealCLE.symm τ`.
This is the bridge through which Mathlib's calculus and ODE theory on `ℝ` applies to curves on
`Time`. Conversely, a `HasDerivAt` on `ℝ` at `toRealCLE t` is the time derivative at `t` of the
curve pulled back to `Time` through `toRealCLE`.

-/

/-- The canonical equivalence `toRealCLE.symm : ℝ ≃L[ℝ] Time` sends `1 : ℝ` to `1 : Time`. -/
private lemma toRealCLE_symm_one : toRealCLE.symm (1 : ℝ) = (1 : Time) := by
  simp [toRealCLE]

/-- Bridge from the time derivative to `HasDerivAt`: if `w : Time → M` is differentiable at
`toRealCLE.symm τ`, then the curve `τ ↦ w (toRealCLE.symm τ)` on `ℝ` has derivative
`∂ₜ w (toRealCLE.symm τ)` at `τ`. -/
private lemma hasDerivAt_comp_toRealCLE_symm [NormedAddCommGroup M] [NormedSpace ℝ M]
    (w : Time → M) (τ : ℝ) (hw : DifferentiableAt ℝ w (toRealCLE.symm τ)) :
    HasDerivAt (fun τ : ℝ => w (toRealCLE.symm τ)) (∂ₜ w (toRealCLE.symm τ)) τ := by
  apply hw.hasFDerivAt.comp_hasDerivAt_of_eq τ _ rfl
  exact Time.toRealCLE_symm_one ▸ toRealCLE.symm.hasFDerivAt.hasDerivAt





/-- A curve `f : Time → ℝ` differentiable at `t` gives the curve `σ ↦ f ⟨σ⟩` on `ℝ`,
  whose Mathlib derivative at `t.val` is the time derivative `∂ₜ f t`. -/
private lemma hasDerivAt_mk_of_differentiableAt {f : Time → ℝ} {t : Time}
    (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun σ : ℝ => f ⟨σ⟩) (∂ₜ f t) t.val :=
  hasDerivAt_comp_toRealCLE_symm f t.val hf

/-!

### A.3. Derivatives of functions into manifolds

-/











/-!

### A.4. Derivatives of functions into torsors

A trajectory in physical space is a curve of points, and its velocity is a displacement per
unit time, that is a vector. For a torsor `P` over a vector space `V`, for example
`Space d` over `EuclideanSpace ℝ (Fin d)`, the derivative of a curve `f : Time → P` is
therefore valued in `V` rather than in `P`. It is defined by differentiating the displacement
curve `s ↦ f s -ᵥ f t`, which is `V`-valued, so that no origin of `P` is ever chosen. The
reference point used to form the displacement is irrelevant, see `derivVec_eq_fderiv_vsub`.

-/








/-!

## B. Linearlity properties of the derivative

-/













/-!

## C. Derivative of constant functions

-/





/-!

## D. Smoothness properties and the reversal of time

-/

open MeasureTheory ContDiff InnerProductSpace Time

















/-!

## E. Derivatives of components

-/













/-!

## F. Derivatives of trajectories into `Space`

For a trajectory `f : Time → Space d` of points in space, the torsor derivative `∂ₜᵥ f` is
valued in the displacement space `EuclideanSpace ℝ (Fin d)`. Componentwise it agrees with the
time derivatives of the coordinates, and under the identification of `Space d` with its
displacement space given by the (arbitrary) zero point it recovers the vector space derivative
`∂ₜ f`. The latter bridges `∂ₜᵥ` to the existing `∂ₜ` API.

Note that `Space d` carries two `AddTorsor` instances: the intended one over
`EuclideanSpace ℝ (Fin d)`, and one over itself coming from the module structure on `Space d`.
Instance resolution selects the former, so `∂ₜᵥ` of a trajectory in `Space d` is valued in
`EuclideanSpace ℝ (Fin d)` as intended.

-/





end Time

end

section

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luis Gabriel C. Bariuan, Joseph Tooby-Smith
-/

/-!

# The Friedmann-Lemaître-Robertson-Walker metric

The spatial geometry of an FLRW model and its curvature parameter, the structures `FLRW` and
`CosmicFluid`, the density and pressure of the cosmological constant as a fluid and the cosmic
fluid with the cosmological constant folded in, the tangent-line bound for an FLRW model whose
scale factor decelerates and the resulting lower bound on its interval of time, the first- and
second-order Friedmann equations, the proposition `FLRW.FriedmannSolution` that a model and a
fluid solve them, and the Hubble and deceleration parameters.

-/


open Filter
open scoped Topology

namespace Cosmology



namespace SpatialGeometry























end SpatialGeometry













namespace FLRW

section

open Time

variable (U : FLRW)

private lemma a_ne_zero {t : Time} (ht : t ∈ U.I) : U.a t ≠ 0 := (U.a_pos t ht).ne'

private lemma differentiableAt_a {t : Time} (ht : t ∈ U.I) : DifferentiableAt ℝ U.a t :=
  U.differentiableOn_a.differentiableAt (U.isOpen_I.mem_nhds ht)

private lemma differentiableAt_deriv_a {t : Time} (ht : t ∈ U.I) : DifferentiableAt ℝ (∂ₜ U.a) t :=
  U.differentiableOn_deriv_a.differentiableAt (U.isOpen_I.mem_nhds ht)

end

/-!

## The interval and the tangent-line bound for a decelerating model

These statements hold for any FLRW model; they do not use the Friedmann equations.

-/

section

open Time











end

namespace FriedmannEquation

open Time






















end FriedmannEquation
end FLRW

namespace FLRW

open FriedmannEquation



end FLRW


end Cosmology

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate partial derivatives

Coordinate-axis partial derivatives `coordDeriv μ f x` on `Fin n → ℝ`, with algebraic and
regularity API and Schwarz mixed-derivative symmetry.

## i. Overview

On a coordinate chart `Fin n → ℝ`, `CoordinateCurvature.coordDeriv μ f x` differentiates the
single-variable slice `s ↦ f (Function.update x μ s)` at `x μ`. This module supplies linearity,
quotient rule, neighborhood congruence, `C²` differentiability, and Schwarz symmetry.

## ii. Key results

- `CoordinateCurvature.coordDeriv` : coordinate partial derivative `∂_μ f(x)`.
- `CoordinateCurvature.coordDeriv_eq_fderiv` : directional Fréchet-derivative form.
- `CoordinateCurvature.coordDeriv_comm` : Schwarz mixed-derivative symmetry.
- `CoordinateCurvature.contDiffAt_coordDeriv`, `CoordinateCurvature.coordDeriv_differentiableAt` :
  regularity of coordinate derivatives.

## iii. Table of contents

- A. Coordinate partial derivatives and derivative API

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=57). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Coordinate partial derivatives and derivative API

Coordinate partial derivatives along basis axes `μ : Fin n` evaluate directional derivatives
`∂_μ f(x)` and preserve `C²` regularity and mixed-derivative symmetry.

-/



/-- If the coordinate slice `s ↦ f (Function.update x μ s)` has derivative `d` at `x μ`, then
`coordDeriv μ f x = d`. -/
private lemma coordDeriv_of_hasDerivAt {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d :=
  h.deriv

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` is constant, then `coordDeriv μ f x`
vanishes. -/
private lemma coordDeriv_const_slice {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) :
    coordDeriv μ f x = 0 := by
  simp [coordDeriv, funext h]





/-- Agreement of partial derivatives for locally equal functions on a neighborhood of `x`. -/
private lemma coordDeriv_congr_nhds {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x := by
  have hcont : Continuous (fun s : ℝ => Function.update x μ s) := by
    rw [continuous_pi_iff]
    intro k
    by_cases hk : k = μ
    · subst hk; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update, hk, ↓reduceDIte]; exact continuous_const
  have htend : Filter.Tendsto (fun s : ℝ => Function.update x μ s) (nhds (x μ)) (nhds x) := by
    convert hcont.continuousAt.tendsto using 1
    simp [Function.update_eq_self]
  exact (hfg.comp_tendsto htend).deriv_eq























end CoordinateCurvature

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate Christoffel symbols

Levi-Civita Christoffel symbols computed from a coordinate metric and its inverse.

## i. Overview

For a coordinate metric field `C : CoordinateMetric n`, the Levi-Civita connection
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})` is evaluated from the metric
components and their coordinate partial derivatives. The component-level function
`CoordinateCurvature.christoffel` takes the metric and inverse as bare functions and is used by
coordinate-chart proofs; the chart-level wrapper `CoordinateMetric.christoffel` lives in
`Metrics/CoordinateMetric.lean`.

## ii. Key results

- `CoordinateCurvature.christoffel` : component-level Christoffel symbols.
- `CoordinateCurvature.christoffel_diag` : diagonal-inverse collapse of the contraction.
- `CoordinateCurvature.christoffel_const` : vanishing symbols for a constant metric.

## iii. Table of contents

- A. Christoffel symbols from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.3)
  (https://arxiv.org/pdf/gr-qc/9712019#page=63). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Christoffel symbols from a coordinate metric

The coordinate partial derivatives `coordDeriv` and the inverse metric components contract to the
Levi-Civita connection of any nondegenerate coordinate metric field.

-/



/-- For a metric whose inverse is diagonal at a point, the Christoffel contraction collapses to
the single index `l = k`. -/
private lemma christoffel_diag {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (x : Fin n → ℝ)
    (k i j : Fin n) (hdiag : ∀ l : Fin n, l ≠ k → ginv x k l = 0) :
    christoffel g ginv x k i j =
      (1 / 2) * (ginv x k k *
        (coordDeriv i (fun y => g y j k) x + coordDeriv j (fun y => g y i k) x
          - coordDeriv k (fun y => g y i j) x)) := by
  simp only [christoffel]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]



end CoordinateCurvature


end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate Riemann curvature

Riemann curvature computed from a coordinate metric, its Christoffel symbols, and their
derivatives.

## i. Overview

The coordinate Riemann tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`
is assembled from `christoffel` and `coordDeriv`. It agrees with `riemannFromData` when the
latter is fed the metric's actual Christoffel derivatives; the chart-level wrapper
`CoordinateMetric.riemann` lives in `Metrics/CoordinateMetric.lean`.

## ii. Key results

- `CoordinateCurvature.riemann` : component-level Riemann curvature.
- `CoordinateCurvature.riemann_eq_riemannFromData`,
  `CoordinateCurvature.riemann_eq_riemannFromData_of_eventuallyEq` : identification with
  `riemannFromData`.
- `CoordinateCurvature.riemann_const` : vanishing curvature for a constant metric.

## iii. Table of contents

- A. Riemann curvature from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Riemann curvature from a coordinate metric

The antisymmetrized derivative of the Christoffel symbols plus the quadratic connection terms gives
the Riemann tensor of the coordinate metric.

-/



/-- Feeding `riemannFromData` the metric's actual partial derivatives of `christoffel` reproduces
`riemann`. -/
private lemma riemann_eq_riemannFromData {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν =
      riemannFromData (christoffel g ginv)
        (fun μ y a b c => coordDeriv μ (fun z => christoffel g ginv z a b c) y)
        x ρ σ μ ν :=
  rfl





end CoordinateCurvature


end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate metrics

Coordinate-chart metric fields, their pointwise `MetricTensor` restrictions, and the chart-level
connection and curvature operators.

## i. Overview

A `CoordinateMetric n` collects a coordinate-dependent symmetric metric field `g_{ij}(x)`, its
inverse `g^{ij}(x)`, and the regular chart domain on which the two are two-sided inverses. At a
point of that domain `CoordinateMetric.metricTensor` restricts the field to a pointwise
`MetricTensor n`. On the chart, `CoordinateMetric.christoffel` assembles the Levi-Civita symbols
from the field and its inverse, `CoordinateMetric.geodesicAccel` gives the geodesic acceleration,
and `CoordinateMetric.riemann`, `CoordinateMetric.ricciTensor`, `CoordinateMetric.ricciScalar`,
and `CoordinateMetric.einsteinTensor` evaluate the curvature componentwise.

## ii. Key results

- `CoordinateMetric`, `CoordinateMetric.metricTensor` : coordinate metric field with its regular
  domain and pointwise `MetricTensor` restriction.
- `CoordinateMetric.christoffel`, `CoordinateMetric.geodesicAccel`, `CoordinateMetric.IsGeodesic`,
  `CoordinateMetric.isGeodesic_iff` : chart connection and geodesic motion.
- `CoordinateMetric.riemann`, `CoordinateMetric.ricciTensor`, `CoordinateMetric.ricciScalar`,
  `CoordinateMetric.einsteinTensor` : Levi-Civita curvature of a coordinate metric.

## iii. Table of contents

- A. Coordinate metrics and pointwise restrictions
- B. Connection, geodesics, and curvature

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=58). [ref: Carroll1997]
-/


namespace GeneralRelativity

/-!

## A. Coordinate metrics and pointwise restrictions

A coordinate metric field carries its own regularity domain, so pointwise `MetricTensor`s — and
with them the inverse-metric contractions — exist exactly at the chart points where `g` and
`ginv` are two-sided inverses.

-/









/-!

## B. Connection, geodesics, and curvature

The Levi-Civita connection is assembled from the metric field and its explicit inverse;
contracting the derivatives of the symbols gives the Riemann, Ricci, scalar, and Einstein tensors
componentwise, and the same symbols give the affine geodesic equation of the chart.

-/

























/-- The Einstein tensor of a coordinate metric is the Einstein tensor of its metric field and its
inverse. -/
@[simp] private lemma CoordinateMetric.einsteinTensor_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (i j : Fin n) :
    C.einsteinTensor x i j = CoordinateCurvature.einsteinTensor C.g C.ginv x i j := rfl

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# FLRW spacetime metric and inverse

Comoving spherical FLRW spacetimes `FLRWSpacetime` with diagonal metric and inverse, their
symmetry and two-sided invertibility, and the induced `MetricTensor 4` and `CoordinateMetric 4`.

## i. Overview

The homogeneous, isotropic Friedmann–Lemaître–Robertson–Walker (FLRW) spacetime in comoving
spherical coordinates `x = (t, r, θ, φ)` is parameterized by a scale factor `a(t)` and normalized
spatial curvature `k`, carrying the diagonal line element:

`g = diag(-1, a(t)² / (1 - k r²), a(t)² r², a(t)² r² sin²θ)`.

This module establishes the symmetry and two-sided invertibility of the inverse `metricInv` on the
regular chart domain, and constructs the resulting `MetricTensor 4` and `CoordinateMetric 4`.

## ii. Key results

- `FLRWSpacetime` : comoving FLRW spacetime parameterized by scale factor `a` and curvature `k`.
- `FLRWSpacetime.metric`, `FLRWSpacetime.metricInv` : diagonal FLRW metric and inverse in
  comoving coordinates `(t, r, θ, φ)`.
- `FLRWSpacetime.metric_symm`, `FLRWSpacetime.metric_mul_inv`, `FLRWSpacetime.metricInv_mul` :
  symmetry and two-sided inverse identities on the regular coordinate domain.
- `FLRWSpacetime.metricTensor`, `FLRWSpacetime.toCoordinateMetric` : `MetricTensor 4` at a regular
  point and `CoordinateMetric 4` on the regular chart.

## iii. Table of contents

- A. FLRW spacetime structure, metric, and CoordinateMetric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 27.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/


open GeneralRelativity

namespace Cosmology

namespace FLRW

/-!

## A. FLRW spacetime structure, metric, and CoordinateMetric

In comoving coordinates `(t, r, θ, φ)`, the spatially homogeneous and isotropic FLRW line element
is diagonal, invertible whenever the scale factor `a(t)`, radius `r`, `1 - k r²`, and `sin θ` are
non-zero.

-/



namespace FLRWSpacetime







/-- Off-diagonal entries of the FLRW inverse metric vanish. -/
@[simp] private lemma metricInv_offdiag (S : FLRWSpacetime) (x : Fin 4 → ℝ) {i j : Fin 4}
    (hij : i ≠ j) : S.metricInv x i j = 0 := by
  simp [metricInv, hij]

















/-- The covariant field of `S.toCoordinateMetric` is `S.metric`. -/
@[simp] private lemma toCoordinateMetric_g (S : FLRWSpacetime) :
    S.toCoordinateMetric.g = S.metric := rfl

/-- The inverse field of `S.toCoordinateMetric` is `S.metricInv`. -/
@[simp] private lemma toCoordinateMetric_ginv (S : FLRWSpacetime) :
    S.toCoordinateMetric.ginv = S.metricInv := rfl

end FLRWSpacetime

end FLRW

end Cosmology

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# FLRW Christoffel symbols and curvature

Closed-form Levi-Civita Christoffel symbols, partial-derivative tables, and metric-level curvature
of the FLRW coordinate metric.

## i. Overview

For an FLRW spacetime in comoving coordinates `(t, r, θ, φ)`, this module derives the Levi-Civita
connection directly from the metric components:

1. Defines closed-form tables `FLRWSpacetime.christoffel` and `FLRWSpacetime.christoffelDeriv`.
2. Proves all 64 Christoffel symbols and all 256 partial derivatives match the general coordinate
   expressions (`christoffel_eq`, `eventually_christoffel_eq`, `pd_christoffel_eq_deriv`).
3. Identifies the coordinate Riemann tensor with `riemannFromData` (`riemann_eq_data_raw`).
4. Contracts it to the Ricci tensor, Ricci scalar, and Einstein tensor of the coordinate metric.

## ii. Key results

- `FLRWSpacetime.christoffel`, `FLRWSpacetime.christoffelDeriv` : closed-form Christoffel and
  partial-derivative tables.
- `FLRWSpacetime.christoffel_eq`, `FLRWSpacetime.eventually_christoffel_eq`,
  `FLRWSpacetime.pd_christoffel_eq_deriv` : coordinate-metric connection identities.
- `FLRWSpacetime.riemann_eq_data_raw` : coordinate Riemann tensor from the Christoffel data.
- `FLRWSpacetime.riemann_eq_data`, `FLRWSpacetime.ricciTensor`, `FLRWSpacetime.ricciScalar`,
  `FLRWSpacetime.einsteinTensor` : metric-level curvature of the FLRW coordinate metric.

## iii. Table of contents

- A. Christoffel symbols and derivative tables
- B. Metric-level Ricci, scalar, and Einstein tensors

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 27.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/


open GeneralRelativity

namespace Cosmology

namespace FLRW

open GeneralRelativity.CoordinateCurvature

namespace FLRWSpacetime

/-!

## A. Christoffel symbols and derivative tables

Evaluating the coordinate Christoffel symbols and their partial derivatives isolates the
Hubble-rate terms `a' / a`, spatial curvature factor `1 - k r²`, and angular factors across all
256 index combinations.

-/

-- Factored out separately from `CoordinateCurvature.christoffel` so symbolic time derivatives
-- of `S.a(t)` remain isolated from metric-inverse index sums.


-- Decouples scalar derivative evaluation from `CoordinateCurvature.riemann` assembly.


@[simp]
private lemma metricDeriv_phi_eq_zero (S : FLRWSpacetime) (x : Fin 4 → ℝ) (c d : Fin 4) :
    coordDeriv 3 (fun y => S.metric y c d) x = 0 :=
  coordDeriv_const_slice 3 (S.metric x c d) fun _ => by simp [metric]

/-- Derivative of the squared scale factor with respect to comoving coordinate time. -/
private lemma hasDerivAt_a_sq (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) :
    HasDerivAt (fun s : ℝ => S.a s ^ 2) (2 * S.a (x 0) * deriv S.a (x 0)) (x 0) := by
  exact (ha_diff.hasDerivAt.pow 2).congr_deriv (by ring)

/-- Derivative of `a * a'` with respect to comoving coordinate time. -/
private lemma hasDerivAt_a_mul_deriv_a (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    HasDerivAt (fun s : ℝ => S.a s * deriv S.a s)
      ((deriv S.a (x 0)) ^ 2 + S.a (x 0) * deriv (deriv S.a) (x 0)) (x 0) := by
  exact (ha1.hasDerivAt.mul ha2.hasDerivAt).congr_deriv (by ring)

/-- Derivative of the spatial curvature denominator `1 - k s²`. -/
private lemma hasDerivAt_one_sub_k_sq (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ => 1 - S.k * s ^ 2) (-2 * S.k * x 1) (x 1) := by
  exact ((hasDerivAt_const (x 1) 1).sub ((hasDerivAt_pow 2 (x 1)).const_mul S.k)).congr_deriv
    (by ring)

private lemma pd_t_11 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) :
    coordDeriv 0 (fun y => S.metric y 1 1) x
      = 2 * S.a (x 0) * deriv S.a (x 0) / (1 - S.k * (x 1) ^ 2) := by
  have haSq := hasDerivAt_a_sq S x ha_diff
  have hfun : (fun s : ℝ => S.metric (Function.update x 0 s) 1 1)
      = fun s : ℝ => S.a s ^ 2 / (1 - S.k * (x 1) ^ 2) := by
    funext s; simp [metric]
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (haSq.div_const (1 - S.k * (x 1) ^ 2)))]

private lemma pd_t_22 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) :
    coordDeriv 0 (fun y => S.metric y 2 2) x = 2 * S.a (x 0) * deriv S.a (x 0) * (x 1) ^ 2 := by
  have haSq := hasDerivAt_a_sq S x ha_diff
  have hfun : (fun s : ℝ => S.metric (Function.update x 0 s) 2 2)
      = fun s : ℝ => S.a s ^ 2 * (x 1) ^ 2 := by
    funext s; simp [metric]
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (haSq.mul_const ((x 1) ^ 2)))]

private lemma pd_t_33 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) :
    coordDeriv 0 (fun y => S.metric y 3 3) x
      = 2 * S.a (x 0) * deriv S.a (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  have haSq := hasDerivAt_a_sq S x ha_diff
  have hfun : (fun s : ℝ => S.metric (Function.update x 0 s) 3 3)
      = fun s : ℝ => S.a s ^ 2 * ((x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
    funext s; simp [metric, mul_assoc]
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (haSq.mul_const ((x 1) ^ 2 * Real.sin (x 2) ^ 2)))]
  ring

private lemma pd_t (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha_diff : DifferentiableAt ℝ S.a (x 0))
    (c d : Fin 4) :
    coordDeriv 0 (fun y => S.metric y c d) x
      = if c = 1 ∧ d = 1 then 2 * S.a (x 0) * deriv S.a (x 0) / (1 - S.k * (x 1) ^ 2)
        else if c = 2 ∧ d = 2 then 2 * S.a (x 0) * deriv S.a (x 0) * (x 1) ^ 2
        else if c = 3 ∧ d = 3 then
          2 * S.a (x 0) * deriv S.a (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2
        else 0 := by
  fin_cases c <;> fin_cases d <;>
    first
    | exact pd_t_11 S x ha_diff
    | exact pd_t_22 S x ha_diff
    | exact pd_t_33 S x ha_diff
    | simp [coordDeriv, metric]

private lemma pd_r_11 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) :
    coordDeriv 1 (fun y => S.metric y 1 1) x
      = (S.a (x 0)) ^ 2 * (2 * S.k * x 1) / (1 - S.k * (x 1) ^ 2) ^ 2 := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 1 1)
      = fun s : ℝ => S.a (x 0) ^ 2 * (1 - S.k * s ^ 2)⁻¹ := by
    funext s; simp [metric, div_eq_mul_inv]
  have hden := hasDerivAt_one_sub_k_sq S x
  have hd : HasDerivAt (fun s : ℝ => S.a (x 0) ^ 2 * (1 - S.k * s ^ 2)⁻¹)
      (S.a (x 0) ^ 2 * (-(-2 * S.k * x 1) / (1 - S.k * (x 1) ^ 2) ^ 2)) (x 1) := by
    exact (hden.inv hkr).const_mul (S.a (x 0) ^ 2)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  ring

private lemma pd_r_22 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.metric y 2 2) x = 2 * (S.a (x 0)) ^ 2 * x 1 := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 2 2)
      = fun s : ℝ => S.a (x 0) ^ 2 * s ^ 2 := by
    funext s; simp [metric]
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ ((hasDerivAt_pow 2 (x 1)).const_mul (S.a (x 0) ^ 2)))]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma pd_r_33 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.metric y 3 3) x =
      2 * (S.a (x 0)) ^ 2 * x 1 * Real.sin (x 2) ^ 2 := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 3 3)
      = fun s : ℝ => s ^ 2 * (S.a (x 0) ^ 2 * Real.sin (x 2) ^ 2) := by
    funext s; simp [metric]; ring
  have hd := (hasDerivAt_pow 2 (x 1)).mul_const (S.a (x 0) ^ 2 * Real.sin (x 2) ^ 2)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma pd_r (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0)
    (c d : Fin 4) :
    coordDeriv 1 (fun y => S.metric y c d) x
      = if c = 1 ∧ d = 1 then
          (S.a (x 0)) ^ 2 * (2 * S.k * x 1) / (1 - S.k * (x 1) ^ 2) ^ 2
        else if c = 2 ∧ d = 2 then 2 * (S.a (x 0)) ^ 2 * x 1
        else if c = 3 ∧ d = 3 then 2 * (S.a (x 0)) ^ 2 * x 1 * Real.sin (x 2) ^ 2
        else 0 := by
  fin_cases c <;> fin_cases d <;>
    first
    | exact pd_r_11 S x hkr
    | exact pd_r_22 S x
    | exact pd_r_33 S x
    | simp [coordDeriv, metric]

private lemma pd_theta_33 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.metric y 3 3) x
      = 2 * (S.a (x 0)) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 2 s) 3 3)
      = fun s : ℝ => (S.a (x 0) ^ 2 * (x 1) ^ 2) * Real.sin s ^ 2 := by
    funext s; simp [metric, mul_assoc]
  have hsinSq : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (hsinSq.const_mul (S.a (x 0) ^ 2 * (x 1) ^ 2)))]
  ring

private lemma pd_theta (S : FLRWSpacetime) (x : Fin 4 → ℝ) (c d : Fin 4) :
    coordDeriv 2 (fun y => S.metric y c d) x
      = if c = 3 ∧ d = 3 then
          2 * (S.a (x 0)) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)
        else 0 := by
  fin_cases c <;> fin_cases d <;>
    first
    | exact pd_theta_33 S x
    | simp [coordDeriv, metric]

/-- Time components (`m = 0`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m0 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) (i j : Fin 4) :
    CoordinateCurvature.christoffel S.metric S.metricInv x 0 i j = S.christoffel x 0 i j := by
  rw [christoffel_diag S.metric S.metricInv x 0 i j
    (fun l hl => S.metricInv_offdiag x (Ne.symm hl))]
  fin_cases i <;> fin_cases j <;>
    simp [christoffel, metricInv, pd_t S x ha_diff, pd_r S x hkr, pd_theta S x] <;>
    field_simp [ha, hr, hkr, hsin]

/-- Radial components (`m = 1`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m1 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) (i j : Fin 4) :
    CoordinateCurvature.christoffel S.metric S.metricInv x 1 i j = S.christoffel x 1 i j := by
  rw [christoffel_diag S.metric S.metricInv x 1 i j
    (fun l hl => S.metricInv_offdiag x (Ne.symm hl))]
  fin_cases i <;> fin_cases j <;>
    simp [christoffel, metricInv, pd_t S x ha_diff, pd_r S x hkr, pd_theta S x] <;>
    field_simp [ha, hr, hkr, hsin]

/-- Polar components (`m = 2`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m2 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) (i j : Fin 4) :
    CoordinateCurvature.christoffel S.metric S.metricInv x 2 i j = S.christoffel x 2 i j := by
  rw [christoffel_diag S.metric S.metricInv x 2 i j
    (fun l hl => S.metricInv_offdiag x (Ne.symm hl))]
  fin_cases i <;> fin_cases j <;>
    simp [christoffel, metricInv, pd_t S x ha_diff, pd_r S x hkr, pd_theta S x] <;>
    field_simp [ha, hr, hkr, hsin]

/-- Azimuthal components (`m = 3`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m3 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) (i j : Fin 4) :
    CoordinateCurvature.christoffel S.metric S.metricInv x 3 i j = S.christoffel x 3 i j := by
  rw [christoffel_diag S.metric S.metricInv x 3 i j
    (fun l hl => S.metricInv_offdiag x (Ne.symm hl))]
  fin_cases i <;> fin_cases j <;>
    simp [christoffel, metricInv, pd_t S x ha_diff, pd_r S x hkr, pd_theta S x] <;>
    field_simp [ha, hr, hkr, hsin]

/-- All 64 Christoffel symbols computed from the FLRW coordinate metric match
`FLRWSpacetime.christoffel`. -/
private lemma christoffel_eq (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : DifferentiableAt ℝ S.a (x 0)) :
    ∀ m i j, CoordinateCurvature.christoffel S.metric S.metricInv x m i j =
      S.christoffel x m i j := by
  intro m i j
  fin_cases m
  · exact christoffel_eq_m0 S x ha hr hkr hsin ha_diff i j
  · exact christoffel_eq_m1 S x ha hr hkr hsin ha_diff i j
  · exact christoffel_eq_m2 S x ha hr hkr hsin ha_diff i j
  · exact christoffel_eq_m3 S x ha hr hkr hsin ha_diff i j

/-- Neighbourhood equality between the coordinate Christoffel symbols and the closed-form
`FLRWSpacetime.christoffel` around a regular chart point `x`. -/
private lemma eventually_christoffel_eq (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha : S.a (x 0) ≠ 0) (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t) (m i j : Fin 4) :
    (fun y => CoordinateCurvature.christoffel S.metric S.metricInv y m i j)
      =ᶠ[nhds x] fun y => S.christoffel y m i j := by
  have hc0 : Continuous (fun y : Fin 4 → ℝ => y 0) := continuous_apply 0
  have hc1 : Continuous (fun y : Fin 4 → ℝ => y 1) := continuous_apply 1
  have hc2 : Continuous (fun y : Fin 4 → ℝ => y 2) := continuous_apply 2
  have ha_cont : ContinuousAt S.a (x 0) := ha_diff.self_of_nhds.continuousAt
  have ha' : ∀ᶠ y in nhds x, S.a (y 0) ≠ 0 :=
    (hc0.continuousAt (x := x)).tendsto.eventually (ha_cont.eventually_ne ha)
  have hr' : ∀ᶠ y in nhds x, y 1 ≠ 0 := hc1.continuousAt.eventually_ne hr
  have hkr_cont : Continuous (fun y : Fin 4 → ℝ => 1 - S.k * (y 1) ^ 2) :=
    continuous_const.sub (continuous_const.mul (hc1.pow 2))
  have hkr' : ∀ᶠ y in nhds x, 1 - S.k * (y 1) ^ 2 ≠ 0 := hkr_cont.continuousAt.eventually_ne hkr
  have hsin' : ∀ᶠ y in nhds x, Real.sin (y 2) ≠ 0 :=
    (hc2.continuousAt (x := x)).tendsto.eventually
      (Real.continuous_sin.continuousAt.eventually_ne hsin)
  have hdiff' : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.a (y 0) :=
    hc0.continuousAt.tendsto.eventually ha_diff
  filter_upwards [ha', hr', hkr', hsin', hdiff'] with y hya hyr hykr hysin hydiff
  exact S.christoffel_eq y hya hyr hykr hysin hydiff m i j

/-- Neighbourhood equality promotes `christoffel_eq` to partial derivatives along every coordinate
axis `μ`. -/
private lemma pd_christoffel_eq (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t) (μ m i j : Fin 4) :
    coordDeriv μ (fun y => CoordinateCurvature.christoffel S.metric S.metricInv y m i j) x
      = coordDeriv μ (fun y => S.christoffel y m i j) x :=
  coordDeriv_congr_nhds μ x (S.eventually_christoffel_eq x ha hr hkr hsin ha_diff m i j)

private lemma pd_G_0_011 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    coordDeriv 0 (fun y => S.christoffel y 0 1 1) x = S.christoffelDeriv 0 x 0 1 1 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 0 s) 0 1 1)
      = fun s : ℝ => (S.a s * deriv S.a s) / (1 - S.k * (x 1) ^ 2) := by
    funext s; simp [christoffel]
  have haa' := hasDerivAt_a_mul_deriv_a S x ha1 ha2
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (haa'.div_const (1 - S.k * (x 1) ^ 2)))]
  simp [christoffelDeriv]

private lemma pd_G_0_022 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    coordDeriv 0 (fun y => S.christoffel y 0 2 2) x = S.christoffelDeriv 0 x 0 2 2 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 0 s) 0 2 2)
      = fun s : ℝ => (S.a s * deriv S.a s) * (x 1) ^ 2 := by
    funext s; simp [christoffel]
  have haa' := hasDerivAt_a_mul_deriv_a S x ha1 ha2
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (haa'.mul_const ((x 1) ^ 2)))]
  simp [christoffelDeriv]

private lemma pd_G_0_033 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    coordDeriv 0 (fun y => S.christoffel y 0 3 3) x = S.christoffelDeriv 0 x 0 3 3 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 0 s) 0 3 3)
      = fun s : ℝ => (S.a s * deriv S.a s) * ((x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
    funext s; simp [christoffel, mul_assoc]
  have haa' := hasDerivAt_a_mul_deriv_a S x ha1 ha2
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (haa'.mul_const ((x 1) ^ 2 * Real.sin (x 2) ^ 2)))]
  have hval : S.christoffelDeriv 0 x 0 3 3 =
      ((deriv S.a (x 0)) ^ 2 + S.a (x 0) * deriv (deriv S.a) (x 0)) *
        (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
    simp [christoffelDeriv]
  rw [hval]
  ring

private lemma pd_G_0_H (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0))
    (m i j : Fin 4)
    (hmatch : (m = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))
      ∨ (m = 2 ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))
      ∨ (m = 3 ∧ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)))) :
    coordDeriv 0 (fun y => S.christoffel y m i j) x = S.christoffelDeriv 0 x m i j := by
  have hH' : deriv (fun s : ℝ => deriv S.a s / S.a s) (x 0)
      = (deriv (deriv S.a) (x 0) * S.a (x 0) - (deriv S.a (x 0)) ^ 2) / (S.a (x 0)) ^ 2 := by
    exact ((ha2.hasDerivAt.div ha1.hasDerivAt ha).congr_deriv (by ring)).deriv
  rcases hmatch with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hfun : (fun s => S.christoffel (Function.update x 0 s) 1 0 1)
      = fun s => deriv S.a s / S.a s := funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hH']; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 0 s) 1 1 0)
      = fun s => deriv S.a s / S.a s := funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hH']; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 0 s) 2 0 2)
      = fun s => deriv S.a s / S.a s := funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hH']; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 0 s) 2 2 0)
      = fun s => deriv S.a s / S.a s := funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hH']; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 0 s) 3 0 3)
      = fun s => deriv S.a s / S.a s := funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hH']; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 0 s) 3 3 0)
      = fun s => deriv S.a s / S.a s := funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hH']; simp [christoffelDeriv]

private lemma pd_G_eq_0 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0))
    (m i j : Fin 4) :
    coordDeriv 0 (fun y => S.christoffel y m i j) x = S.christoffelDeriv 0 x m i j := by
  fin_cases m <;>
    (fin_cases i <;> fin_cases j <;>
      first
      | exact pd_G_0_011 S x ha1 ha2
      | exact pd_G_0_022 S x ha1 ha2
      | exact pd_G_0_033 S x ha1 ha2
      | exact pd_G_0_H S x ha ha1 ha2 _ _ _ (by decide)
      | simp [coordDeriv, christoffel, christoffelDeriv])

private lemma pd_G_1_011 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) :
    coordDeriv 1 (fun y => S.christoffel y 0 1 1) x = S.christoffelDeriv 1 x 0 1 1 := by
  have hfun : (fun s => S.christoffel (Function.update x 1 s) 0 1 1)
      = fun s => (S.a (x 0) * deriv S.a (x 0)) * (1 - S.k * s ^ 2)⁻¹ := by
    funext s; simp [christoffel, div_eq_mul_inv]
  have hden := hasDerivAt_one_sub_k_sq S x
  have hd : HasDerivAt (fun s : ℝ => (S.a (x 0) * deriv S.a (x 0)) * (1 - S.k * s ^ 2)⁻¹)
      ((S.a (x 0) * deriv S.a (x 0)) * (-(-2 * S.k * x 1) / (1 - S.k * (x 1) ^ 2) ^ 2)) (x 1) := by
    exact (hden.inv hkr).const_mul (S.a (x 0) * deriv S.a (x 0))
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  ring

private lemma pd_G_1_022 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.christoffel y 0 2 2) x = S.christoffelDeriv 1 x 0 2 2 := by
  have hfun : (fun s => S.christoffel (Function.update x 1 s) 0 2 2)
      = fun s => (S.a (x 0) * deriv S.a (x 0)) * s ^ 2 := by
    funext s; simp [christoffel]
  rw [coordDeriv_of_hasDerivAt _
    (hfun ▸ ((hasDerivAt_pow 2 (x 1)).const_mul (S.a (x 0) * deriv S.a (x 0))))]
  simp [christoffelDeriv]
  ring

private lemma pd_G_1_033 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.christoffel y 0 3 3) x = S.christoffelDeriv 1 x 0 3 3 := by
  have hfun : (fun s => S.christoffel (Function.update x 1 s) 0 3 3)
      = fun s => s ^ 2 * (S.a (x 0) * deriv S.a (x 0) * Real.sin (x 2) ^ 2) := by
    funext s; simp [christoffel]; ring
  rw [coordDeriv, hfun,
    ((hasDerivAt_pow 2 (x 1)).mul_const (S.a (x 0) * deriv S.a (x 0) * Real.sin (x 2) ^ 2)).deriv]
  simp [christoffelDeriv]
  ring

private lemma pd_G_1_111 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) :
    coordDeriv 1 (fun y => S.christoffel y 1 1 1) x = S.christoffelDeriv 1 x 1 1 1 := by
  have hfun : (fun s => S.christoffel (Function.update x 1 s) 1 1 1)
      = fun s => S.k * s / (1 - S.k * s ^ 2) := by
    funext s; simp [christoffel]
  have hden := hasDerivAt_one_sub_k_sq S x
  have hnum : HasDerivAt (fun s : ℝ => S.k * s) S.k (x 1) := by
    exact ((hasDerivAt_id (x 1)).const_mul S.k).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ => S.k * s / (1 - S.k * s ^ 2))
      ((S.k * (1 - S.k * (x 1) ^ 2) - (S.k * x 1) * (-2 * S.k * x 1)) /
        (1 - S.k * (x 1) ^ 2) ^ 2) (x 1) := by
    exact hnum.div hden hkr
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  ring

private lemma pd_G_1_122 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.christoffel y 1 2 2) x = S.christoffelDeriv 1 x 1 2 2 := by
  have hfun : (fun s => S.christoffel (Function.update x 1 s) 1 2 2)
      = fun s => -(s * (1 - S.k * s ^ 2)) := by
    funext s; simp [christoffel]
  have hden := hasDerivAt_one_sub_k_sq S x
  have hd : HasDerivAt (fun s : ℝ => -(s * (1 - S.k * s ^ 2)))
      (-(1 * (1 - S.k * (x 1) ^ 2) + x 1 * (-2 * S.k * x 1))) (x 1) := by
    exact ((hasDerivAt_id (x 1)).mul hden).neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  ring

private lemma pd_G_1_133 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.christoffel y 1 3 3) x = S.christoffelDeriv 1 x 1 3 3 := by
  have hfun : (fun s => S.christoffel (Function.update x 1 s) 1 3 3)
      = fun s => -(s * (1 - S.k * s ^ 2)) * Real.sin (x 2) ^ 2 := by
    funext s; simp [christoffel]
  have hden := hasDerivAt_one_sub_k_sq S x
  have hd : HasDerivAt (fun s : ℝ => -(s * (1 - S.k * s ^ 2)) * Real.sin (x 2) ^ 2)
      ((-(1 * (1 - S.k * (x 1) ^ 2) + x 1 * (-2 * S.k * x 1))) * Real.sin (x 2) ^ 2) (x 1) := by
    exact ((hasDerivAt_id (x 1)).mul hden).neg.mul_const (Real.sin (x 2) ^ 2)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  have hval : S.christoffelDeriv 1 x 1 3 3
    = -(1 - 3 * S.k * (x 1) ^ 2) * Real.sin (x 2) ^ 2 := by
    simp [christoffelDeriv]
  rw [hval]
  ring

private lemma pd_G_1_inv (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (m i j : Fin 4)
    (hmatch : (m = 2 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))
      ∨ (m = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)))) :
    coordDeriv 1 (fun y => S.christoffel y m i j) x = S.christoffelDeriv 1 x m i j := by
  have hinv : deriv (fun s : ℝ => 1 / s) (x 1) = -1 / (x 1) ^ 2 := by
    rw [show (fun s : ℝ => 1 / s) = fun s : ℝ => s⁻¹ by funext s; simp [one_div]]
    rw [(hasDerivAt_inv hr).deriv]
    ring
  rcases hmatch with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hfun : (fun s => S.christoffel (Function.update x 1 s) 2 1 2) = fun s => 1 / s :=
      funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hinv]; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 1 s) 2 2 1) = fun s => 1 / s :=
      funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hinv]; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 1 s) 3 1 3) = fun s => 1 / s :=
      funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hinv]; simp [christoffelDeriv]
  · have hfun : (fun s => S.christoffel (Function.update x 1 s) 3 3 1) = fun s => 1 / s :=
      funext fun s => by simp [christoffel]
    rw [coordDeriv, hfun, hinv]; simp [christoffelDeriv]

private lemma pd_G_eq_1 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (m i j : Fin 4) :
    coordDeriv 1 (fun y => S.christoffel y m i j) x = S.christoffelDeriv 1 x m i j := by
  fin_cases m <;>
    (fin_cases i <;> fin_cases j <;>
      first
      | exact pd_G_1_011 S x hkr
      | exact pd_G_1_022 S x
      | exact pd_G_1_033 S x
      | exact pd_G_1_111 S x hkr
      | exact pd_G_1_122 S x
      | exact pd_G_1_133 S x
      | exact pd_G_1_inv S x hr _ _ _ (by decide)
      | simp [coordDeriv, christoffel, christoffelDeriv])

private lemma pd_G_2_033 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.christoffel y 0 3 3) x = S.christoffelDeriv 2 x 0 3 3 := by
  have hfun : (fun s => S.christoffel (Function.update x 2 s) 0 3 3)
      = fun s => (S.a (x 0) * deriv S.a (x 0) * (x 1) ^ 2) * Real.sin s ^ 2 := by
    funext s; simp [christoffel]
  have hsinSq : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  rw [coordDeriv_of_hasDerivAt _
    (hfun ▸ (hsinSq.const_mul (S.a (x 0) * deriv S.a (x 0) * (x 1) ^ 2)))]
  simp [christoffelDeriv]

private lemma pd_G_2_133 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.christoffel y 1 3 3) x = S.christoffelDeriv 2 x 1 3 3 := by
  have hfun : (fun s => S.christoffel (Function.update x 2 s) 1 3 3)
      = fun s => -(x 1 * (1 - S.k * (x 1) ^ 2) * Real.sin s ^ 2) := by
    funext s; simp [christoffel]
  have hsinSq : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ => -(x 1 * (1 - S.k * (x 1) ^ 2) * Real.sin s ^ 2))
      (-(x 1 * (1 - S.k * (x 1) ^ 2) * (2 * Real.sin (x 2) * Real.cos (x 2)))) (x 2) := by
    exact (hsinSq.const_mul (x 1 * (1 - S.k * (x 1) ^ 2))).neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]

private lemma pd_G_2_233 (S : FLRWSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.christoffel y 2 3 3) x = S.christoffelDeriv 2 x 2 3 3 := by
  have hfun : (fun s => S.christoffel (Function.update x 2 s) 2 3 3)
      = fun s => -(Real.sin s * Real.cos s) := by
    funext s; simp [christoffel]
  have h := ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg
  have hderiv : deriv (fun s => -(Real.sin s * Real.cos s)) (x 2)
      = Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
    exact (h.congr_deriv (by ring)).deriv
  rw [coordDeriv, hfun, hderiv]
  simp [christoffelDeriv]

private lemma pd_G_2_323 (S : FLRWSpacetime) (x : Fin 4 → ℝ)
    (hsin : Real.sin (x 2) ≠ 0) :
    coordDeriv 2 (fun y => S.christoffel y 3 2 3) x = S.christoffelDeriv 2 x 3 2 3 := by
  have hfun : (fun s => S.christoffel (Function.update x 2 s) 3 2 3)
      = fun s => Real.cos s / Real.sin s := by
    funext s; simp [christoffel]
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have h := (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) hsin
  have h1 : -Real.sin (x 2) * Real.sin (x 2) - Real.cos (x 2) * Real.cos (x 2) = -1 := by
    linear_combination -hsc
  have hderiv : deriv (fun s => Real.cos s / Real.sin s) (x 2) = -1 / Real.sin (x 2) ^ 2 := by
    exact (h.congr_deriv (by rw [h1])).deriv
  rw [coordDeriv, hfun, hderiv]
  simp [christoffelDeriv]

private lemma pd_G_eq_2 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (hsin : Real.sin (x 2) ≠ 0)
    (m i j : Fin 4) :
    coordDeriv 2 (fun y => S.christoffel y m i j) x = S.christoffelDeriv 2 x m i j := by
  fin_cases m <;>
    (fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | exact pd_G_2_033 S x
      | exact pd_G_2_133 S x
      | exact pd_G_2_233 S x
      | exact pd_G_2_323 S x hsin
      | simp [coordDeriv, christoffel, christoffelDeriv])

/-- All 256 partial derivatives of `FLRWSpacetime.christoffel` match
`FLRWSpacetime.christoffelDeriv`. -/
private lemma pd_christoffel_eq_deriv (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha1 : DifferentiableAt ℝ S.a (x 0)) (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0))
    (μ m i j : Fin 4) :
    coordDeriv μ (fun y => S.christoffel y m i j) x = S.christoffelDeriv μ x m i j := by
  fin_cases μ
  · exact pd_G_eq_0 S x ha ha1 ha2 m i j
  · exact pd_G_eq_1 S x hr hkr m i j
  · exact pd_G_eq_2 S x hsin m i j
  · have hc : coordDeriv 3 (fun y => S.christoffel y m i j) x = 0 :=
      coordDeriv_const_slice 3 (S.christoffel x m i j) fun _ => by simp [christoffel]
    simp [hc, christoffelDeriv]

/-- The coordinate Riemann tensor of an FLRW spacetime equals
`riemannFromData S.christoffel S.christoffelDeriv`. -/
private lemma riemann_eq_data_raw (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) (ρ σ μ ν : Fin 4) :
    CoordinateCurvature.riemann S.metric S.metricInv x ρ σ μ ν
      = riemannFromData S.christoffel S.christoffelDeriv x ρ σ μ ν := by
  rw [riemann_eq_riemannFromData]
  have ha1 := ha_diff.self_of_nhds
  have h1 := (S.pd_christoffel_eq x ha hr hkr hsin ha_diff μ ρ ν σ).trans
    (S.pd_christoffel_eq_deriv x ha hr hkr hsin ha1 ha2 μ ρ ν σ)
  have h2 := (S.pd_christoffel_eq x ha hr hkr hsin ha_diff ν ρ μ σ).trans
    (S.pd_christoffel_eq_deriv x ha hr hkr hsin ha1 ha2 ν ρ μ σ)
  simp only [riemannFromData, h1, h2, S.christoffel_eq x ha hr hkr hsin ha1]

/-!

## B. Metric-level Ricci, scalar, and Einstein tensors

Contracting the closed-form FLRW Riemann tensor yields the diagonal Ricci components, scalar
curvature `R = 6 (a''/a + (a'/a)² + k/a²)`, and Einstein tensor directly from the metric.

-/

private lemma ricci_00 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 0 0
      = -3 * deriv (deriv S.a) (x 0) / S.a (x 0) := by
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data_raw x ha hr hkr hsin ha_diff ha2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [ha]
  ring

private lemma ricci_11 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 1 1
      = (S.a (x 0) * deriv (deriv S.a) (x 0) + 2 * (deriv S.a (x 0)) ^ 2 + 2 * S.k)
          / (1 - S.k * (x 1) ^ 2) := by
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data_raw x ha hr hkr hsin ha_diff ha2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [ha, hr, hkr]
  ring

private lemma ricci_22 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 2 2
      = (S.a (x 0) * deriv (deriv S.a) (x 0) + 2 * (deriv S.a (x 0)) ^ 2 + 2 * S.k)
          * (x 1) ^ 2 := by
  have hkr' : 1 - (x 1) ^ 2 * S.k ≠ 0 := by rwa [mul_comm]
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data_raw x ha hr hkr hsin ha_diff ha2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [ha, hr, hkr, hkr', hsin]
  rw [Real.sin_sq (x 2)]
  ring

private lemma ricci_33 (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 3 3
      = (S.a (x 0) * deriv (deriv S.a) (x 0) + 2 * (deriv S.a (x 0)) ^ 2 + 2 * S.k) * (x 1) ^ 2
          * Real.sin (x 2) ^ 2 := by
  have hkr' : 1 - (x 1) ^ 2 * S.k ≠ 0 := by rwa [mul_comm]
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data_raw x ha hr hkr hsin ha_diff ha2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [ha, hr, hkr, hkr', hsin]
  ring

private lemma ricci_offdiag (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) {σ ν : Fin 4} (h : σ ≠ ν) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν <;> try exact absurd rfl h
  all_goals
    simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
      S.riemann_eq_data_raw x ha hr hkr hsin ha_diff ha2,
      riemannFromData, christoffel, christoffelDeriv]
  all_goals ring

/-- Complete coordinate Ricci tensor of an FLRW spacetime. -/
private lemma ricciTensor_raw (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) (σ ν : Fin 4) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x σ ν
      = if σ = ν then
          if σ = 0 then -3 * deriv (deriv S.a) (x 0) / S.a (x 0)
          else if σ = 1 then
            (S.a (x 0) * deriv (deriv S.a) (x 0) + 2 * (deriv S.a (x 0)) ^ 2 + 2 * S.k)
              / (1 - S.k * (x 1) ^ 2)
          else if σ = 2 then
            (S.a (x 0) * deriv (deriv S.a) (x 0) + 2 * (deriv S.a (x 0)) ^ 2 + 2 * S.k)
              * (x 1) ^ 2
          else
            (S.a (x 0) * deriv (deriv S.a) (x 0) + 2 * (deriv S.a (x 0)) ^ 2 + 2 * S.k)
              * (x 1) ^ 2 * Real.sin (x 2) ^ 2
        else 0 := by
  by_cases h : σ = ν
  · subst h
    fin_cases σ
    · simpa using ricci_00 S x ha hr hkr hsin ha_diff ha2
    · simpa using ricci_11 S x ha hr hkr hsin ha_diff ha2
    · simpa using ricci_22 S x ha hr hkr hsin ha_diff ha2
    · simpa using ricci_33 S x ha hr hkr hsin ha_diff ha2
  · simp [h, ricci_offdiag S x ha hr hkr hsin ha_diff ha2 h]

/-- FLRW scalar curvature `R = 6 (a'' / a + (a' / a)² + k / a²)`. -/
private lemma ricciScalar_raw (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    CoordinateCurvature.ricciScalar S.metric S.metricInv x
      = 6 * (deriv (deriv S.a) (x 0) / S.a (x 0) + (deriv S.a (x 0) / S.a (x 0)) ^ 2
          + S.k / (S.a (x 0)) ^ 2) := by
  simp only [CoordinateCurvature.ricciScalar, S.ricciTensor_raw x ha hr hkr hsin ha_diff ha2]
  simp only [Fin.sum_univ_four, metricInv, Matrix.of_apply, Fin.reduceEq, ↓reduceIte,
    Fin.isValue, mul_zero, add_zero, zero_add]
  field_simp [ha, hr, hkr, hsin]
  ring

/-- Complete FLRW Einstein tensor: `G_{00} = 3 ((a'/a)² + k/a²)` and
`G_{ii} = -(2 a''/a + (a'/a)² + k/a²) g_{ii}` for spatial indices `i = 1, 2, 3`. -/
private lemma einsteinTensor_raw (S : FLRWSpacetime) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0)
    (hr : x 1 ≠ 0) (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) (i j : Fin 4) :
    CoordinateCurvature.einsteinTensor S.metric S.metricInv x i j
      = if i = j then
          if i = 0 then 3 * ((deriv S.a (x 0) / S.a (x 0)) ^ 2 + S.k / (S.a (x 0)) ^ 2)
          else -(2 * (deriv (deriv S.a) (x 0) / S.a (x 0))
            + (deriv S.a (x 0) / S.a (x 0)) ^ 2 + S.k / (S.a (x 0)) ^ 2) * S.metric x i j
        else 0 := by
  simp only [CoordinateCurvature.einsteinTensor, S.ricciTensor_raw x ha hr hkr hsin ha_diff ha2,
    S.ricciScalar_raw x ha hr hkr hsin ha_diff ha2, metric]
  fin_cases i <;> fin_cases j <;> simp
  · field_simp [ha]; ring
  · field_simp [ha, hkr]; ring
  · field_simp [ha]; ring
  · field_simp [ha]; ring







/-- The FLRW Einstein tensor, stated with the chart-level `CoordinateMetric` operator. -/
private lemma einsteinTensor (S : FLRWSpacetime) (p : S.RegularPoint)
    (ha_diff : ∀ᶠ t in nhds (p.x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (p.x 0)) (i j : Fin 4) :
    S.toCoordinateMetric.einsteinTensor p.x i j
      = if i = j then
          if i = 0 then 3 * ((deriv S.a (p.x 0) / S.a (p.x 0)) ^ 2 + S.k / (S.a (p.x 0)) ^ 2)
          else -(2 * (deriv (deriv S.a) (p.x 0) / S.a (p.x 0))
            + (deriv S.a (p.x 0) / S.a (p.x 0)) ^ 2 + S.k / (S.a (p.x 0)) ^ 2) * S.metric p.x i j
        else 0 := by
  simp only [CoordinateMetric.einsteinTensor_apply, S.toCoordinateMetric_g,
    S.toCoordinateMetric_ginv]
  exact S.einsteinTensor_raw p.x p.ha p.hr p.hkr p.hsin ha_diff ha2 i j

end FLRWSpacetime

end FLRW

end Cosmology

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# The Newtonian gravitational constant

Newton's gravitational constant `G`, in the format of `Physlib/Units/Constants.lean`, together with
geometric and natural unit systems in which `c = G = k_B = 1`.

## i. Overview

Newton's universal gravitational constant `G` has dimension `L³ M⁻¹ T⁻²` (`L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ *
T𝓭⁻¹ * T𝓭⁻¹`) and CODATA 2022 recommended SI value `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`. Because the
dimensions of `c` (`L T⁻¹`), `G` (`L³ M⁻¹ T⁻²`), and `k_B` (`M L² T⁻² Θ⁻¹`) are linearly
independent in the `(L, T, M, Θ)` base space, `exists_units_c_G_kB_eq_one` parallels
`Physlib.Units.Constants.exists_units_constants_eq_one` by constructing systems of units in which
`c`, `G`, and `k_B` simultaneously take the numerical value `1`.

## ii. Key results

- `GravitationalConstant` : Newton's gravitational constant in a chosen but arbitrary system of
  units.
- `gravitationalConstantDimension`, `GravitationalConstant.instHasDim` : The dimension
  `L³ M⁻¹ T⁻²` of Newton's gravitational constant.
- `gravitationalConstant`, `gravitationalConstant_in_SI` : The gravitational constant in our world,
  `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²` (CODATA 2022).
- `GravitationalConstant.toWithDim`, `GravitationalConstant.toWithDim_scaleUnit` : The
  gravitational constant as a dimensioned quantity and unit-scaling equivariance.
- `exists_units_c_G_kB_eq_one` : Existence of a system of units `u : LTMCTUnitChoices` in which
  `(speedOfLight u).val = 1`, `(gravitationalConstant u).val = 1`, and
  `(boltzmannConstant u).val = 1`.

## iii. Table of contents

- A. The type
- B. Instances
- C. Positivity
- D. The dimension
- E. Specific to the gravitational constant
  - E.1. The instance of one
  - E.2. As a dimensioned quantity
- F. The value in our world
- G. Natural and geometric unit systems

## iv. References

* International Bureau of Weights and Measures (BIPM), *The International System of Units (SI
  Brochure)*, 9th ed. (2019), Sec. 2.2
  (https://www.bipm.org/documents/d/guest/si-brochure-9-en-pdf). [ref: bipm_si_brochure_2019]
* P. J. Mohr, D. B. Newell, B. N. Taylor, and E. Tiesinga, *CODATA Recommended Values of the
  Fundamental Physical Constants: 2022*, *Reviews of Modern Physics* 97(2), 025002 (2025),
  "Newtonian constant of gravitation" entry (https://physics.nist.gov/cgi-bin/cuu/Value?bg).
  [ref: CODATA2022]
* R. M. Wald, *General Relativity* (1984), App. F. [ref: wald_1984_general_relativity]
-/


open scoped NNReal

/-!

## A. The type

Following `Physlib/Units/Constants.lean`, `GravitationalConstant` packages a positive real value
representing Newton's constant in an arbitrary choice of units.

-/



namespace GravitationalConstant

/-!

## B. Instances

This section registers `PositiveRealUnitCore` and the real coercion so `GravitationalConstant`
transforms automatically under changes of `LTMCTUnitChoices`.

-/







/-!

## C. Positivity

Basic positivity, nonnegativity, and nonvanishing lemmas for the numerical value of the
gravitational constant in any unit system.

-/





@[simp]
private lemma val_ne_zero (G : GravitationalConstant) : (G : ℝ) ≠ 0 := ne_of_gt G.pos

/-!

## D. The dimension

Newton's constant carries the mechanical dimension `L³ M⁻¹ T⁻²`, matching `G M / r²` having the
dimension of acceleration.

-/







/-!

## E. Specific to the gravitational constant

### E.1. The instance of one

We define the instance of one for `GravitationalConstant` to be the gravitational constant equal to
`1`, corresponding to geometric or Planck units.

-/





/-!

### E.2. As a dimensioned quantity

Embedding `GravitationalConstant` into `WithDim` relates unit scaling directly to the dimensional
scale factor of `L³ M⁻¹ T⁻²`.

-/











end GravitationalConstant

/-!

## F. The value in our world

The SI value is fixed from the CODATA 2022 recommended value `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`.

-/





/-!

## G. Natural and geometric unit systems

Rescaling the SI length, mass, and temperature units simultaneously sets `c = 1`, `G = 1`, and
`k_B = 1` in `LTMCTUnitChoices`.

-/

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Deriving the Friedmann equations from Einstein's field equations

Comoving perfect-fluid stress-energy in an FLRW chart, and derivation of `Physlib.Cosmology.FLRW`'s
first- and second-order Friedmann equations for an arbitrary speed of light and Newton's
gravitational constant from the FLRW Einstein field equations.

## i. Overview

Equating the FLRW Einstein tensor with the stress-energy tensor of a comoving perfect fluid —
energy density `ρ`, pressure `p`, and four-velocity `u = ∂_t` in comoving coordinates — gives the
first and second Friedmann equations and their equivalence with the Einstein field equations.

Whereas `Physlib.Cosmology.FLRW` postulates the two Friedmann equations as ordinary differential
equations for a cosmological model with scale factor `a(t)`, this module derives them directly from
Einstein's field equations `G_{ij} + Λ g_{ij} = (8 π G / c⁴) T_{ij}` for a homogeneous, isotropic
metric filled with a comoving perfect fluid, with `G` the gravitational constant and `c` the speed
of light. Reparametrizing cosmic time `t` by the length-dimensioned coordinate `τ = c t` gives
`flrwScaleFactorOfReal` and `FLRWSpacetime.ofCosmology` and yields
`Cosmology.FLRW.FriedmannSolution` directly from the Einstein equations.

## ii. Key results

- `FLRWSpacetime.einsteinTensor_00_iff_friedmann`,
  `FLRWSpacetime.einsteinTensor_spatial_iff_friedmann`,
  `FLRWSpacetime.einsteinTensor_iff_friedmann` : equivalence of the comoving perfect-fluid
  Einstein equations with the two Friedmann equations.
- `flrwScaleFactorOfReal`, `FLRWSpacetime.ofCosmology` : scale factor in coordinate time `τ = c t`
  and corresponding FLRW spacetime geometry.
- `hasDerivAt_flrwScaleFactorOfReal`, `eventually_differentiableAt_flrwScaleFactorOfReal`,
  `deriv_flrwScaleFactorOfReal_eq`, `hasDerivAt_deriv_flrwScaleFactorOfReal` : first- and
  second-derivative relations between cosmic-time derivatives and `τ = c t` derivatives.
- `einsteinTensor_ofCosmology_iff_friedmann`, `friedmannSolution_of_einsteinTensor` :
  equivalence between the FLRW Einstein field equations and `FirstOrderFriedmann` /
  `SecondOrderFriedmann`, constructing a `Cosmology.FLRW.FriedmannSolution`.

## iii. Table of contents

- A. Comoving perfect fluid and Einstein–Friedmann equivalence
- B. Real-coordinate scale factor and Friedmann derivation

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 27.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/


open GeneralRelativity

namespace Cosmology

namespace FLRW

open GeneralRelativity.CoordinateCurvature

/-!

## A. Comoving perfect fluid and Einstein–Friedmann equivalence

Equating the FLRW Einstein tensor with the comoving perfect-fluid stress-energy tensor directly
recovers the first and second Friedmann equations for an arbitrary speed of light and Newton's
gravitational constant.

-/

namespace FLRWSpacetime

/-- The `(0, 0)` Einstein equation `G_{00} + Λ g_{00} = (8 π G / c⁴) T_{00}` for an FLRW spacetime
and a comoving perfect fluid is equivalent to the first-order Friedmann energy-density equation in
coordinate time `τ = c t`. -/
private lemma einsteinTensor_00_iff_friedmann (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : GravitationalConstant) (ρ p : ℝ) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0) (hr : x 1 ≠ 0)
    (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    (S.toCoordinateMetric.einsteinTensor x 0 0 + Λ * S.metric x 0 0
        = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * GeneralRelativity.perfectFluidStressEnergy c ρ p (S.metric x) 0 0)
      ↔ (deriv S.a (x 0) / S.a (x 0)) ^ 2
          = (8 * Real.pi * G.val / (3 * (c : ℝ) ^ 2)) * ρ - S.k / (S.a (x 0)) ^ 2 + Λ / 3 := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  rw [S.einsteinTensor ⟨x, ha, hr, hkr, hsin⟩ ha_diff ha2 0 0]
  simp only [metric, GeneralRelativity.perfectFluidStressEnergy, Matrix.of_apply, ↓reduceIte, and_self, mul_one]
  have hrhs : 8 * Real.pi * G.val / (c : ℝ) ^ 4 * (ρ * (c : ℝ) ^ 2 + p + p * -1)
      = 8 * Real.pi * G.val / (c : ℝ) ^ 2 * ρ := by
    field_simp [hc]
    ring
  rw [hrhs]
  have hdiv : 8 * Real.pi * G.val / (3 * (c : ℝ) ^ 2) * ρ
      = (8 * Real.pi * G.val / (c : ℝ) ^ 2 * ρ) / 3 := by
    field_simp [hc]
  rw [hdiv]
  constructor <;> intro h <;> linarith

/-- Algebraic core of the spatial Friedmann equation: given the first-order equation
`(ȧ/a)² = 8πG ρ / (3 c²) - k/a² + Λ/3`, the spatial Einstein equation
`-(2 ä/a + (ȧ/a)² + k/a²) + Λ = 8πG p / c⁴` is equivalent to the acceleration equation
`ä/a = -4πG (ρ + 3p/c²) / (3 c²) + Λ/3`. -/
private lemma spatial_coef_eq (c : SpeedOfLight) (Λ G ρ p a adot addot k : ℝ)
    (hc : (c : ℝ) ≠ 0)
    (hf1 : (adot / a) ^ 2 = 8 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ - k / a ^ 2 + Λ / 3) :
    -(2 * (addot / a) + (adot / a) ^ 2 + k / a ^ 2) + Λ = 8 * Real.pi * G / (c : ℝ) ^ 4 * p ↔
      addot / a = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ / 3 := by
  have hrhs : -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2)
      = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ) - 4 * Real.pi * G / (c : ℝ) ^ 4 * p := by
    field_simp [hc]
    ring
  have h8 : 8 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ
      = 2 * (4 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ) := by ring
  have h8p : 8 * Real.pi * G / (c : ℝ) ^ 4 * p
      = 2 * (4 * Real.pi * G / (c : ℝ) ^ 4 * p) := by ring
  rw [hrhs]
  constructor <;> intro h <;> linarith

/-- Given the first-order Friedmann equation, the spatial diagonal Einstein equation `(1, 1)` is
equivalent to the second-order Friedmann acceleration equation in coordinate time `τ = c t`. -/
private lemma einsteinTensor_spatial_iff_friedmann (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : GravitationalConstant) (ρ p : ℝ) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0) (hr : x 1 ≠ 0)
    (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0))
    (hf1 : (deriv S.a (x 0) / S.a (x 0)) ^ 2
      = (8 * Real.pi * G.val / (3 * (c : ℝ) ^ 2)) * ρ - S.k / (S.a (x 0)) ^ 2 + Λ / 3) :
    (S.toCoordinateMetric.einsteinTensor x 1 1 + Λ * S.metric x 1 1
        = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * GeneralRelativity.perfectFluidStressEnergy c ρ p (S.metric x) 1 1)
      ↔ deriv (deriv S.a) (x 0) / S.a (x 0)
          = -(4 * Real.pi * G.val / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ / 3 := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have hg11 : S.a (x 0) ^ 2 / (1 - S.k * x 1 ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 ha) hkr
  rw [S.einsteinTensor ⟨x, ha, hr, hkr, hsin⟩ ha_diff ha2 1 1]
  simp only [metric, GeneralRelativity.perfectFluidStressEnergy, Matrix.of_apply, Fin.isValue, one_ne_zero,
    false_and, ↓reduceIte, mul_zero, zero_add]
  have hfac : -(2 * (deriv (deriv S.a) (x 0) / S.a (x 0)) + (deriv S.a (x 0) / S.a (x 0)) ^ 2
        + S.k / (S.a (x 0)) ^ 2) * (S.a (x 0) ^ 2 / (1 - S.k * x 1 ^ 2))
        + Λ * (S.a (x 0) ^ 2 / (1 - S.k * x 1 ^ 2))
      = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * (p * (S.a (x 0) ^ 2 / (1 - S.k * x 1 ^ 2))) ↔
      -(2 * (deriv (deriv S.a) (x 0) / S.a (x 0)) + (deriv S.a (x 0) / S.a (x 0)) ^ 2
        + S.k / (S.a (x 0)) ^ 2) + Λ = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * p := by
    constructor <;> intro h
    · exact mul_right_cancel₀ hg11 (by linear_combination h)
    · linear_combination (S.a (x 0) ^ 2 / (1 - S.k * x 1 ^ 2)) * h
  rw [hfac]
  exact spatial_coef_eq c Λ G.val ρ p (S.a (x 0)) (deriv S.a (x 0))
    (deriv (deriv S.a) (x 0)) S.k hc hf1

/-- Einstein's equation `G_{ij} + Λ g_{ij} = (8 π G / c⁴) T_{ij}` for an FLRW spacetime and a
comoving perfect fluid is equivalent to the first- and second-order Friedmann equations in
coordinate time `τ = c t`. -/
private lemma einsteinTensor_iff_friedmann (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : GravitationalConstant) (ρ p : ℝ) (x : Fin 4 → ℝ) (ha : S.a (x 0) ≠ 0) (hr : x 1 ≠ 0)
    (hkr : 1 - S.k * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (ha_diff : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (x 0)) :
    (∀ i j, S.toCoordinateMetric.einsteinTensor x i j + Λ * S.metric x i j
        = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * GeneralRelativity.perfectFluidStressEnergy c ρ p (S.metric x) i j)
      ↔ ((deriv S.a (x 0) / S.a (x 0)) ^ 2
            = (8 * Real.pi * G.val / (3 * (c : ℝ) ^ 2)) * ρ - S.k / (S.a (x 0)) ^ 2 + Λ / 3)
          ∧ (deriv (deriv S.a) (x 0) / S.a (x 0)
              = -(4 * Real.pi * G.val / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2)
                + Λ / 3) := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  constructor
  · intro h
    have hf1 := (S.einsteinTensor_00_iff_friedmann c Λ G ρ p x ha hr hkr hsin ha_diff ha2).mp
      (h 0 0)
    exact ⟨hf1,
      (S.einsteinTensor_spatial_iff_friedmann c Λ G ρ p x ha hr hkr hsin ha_diff ha2 hf1).mp
        (h 1 1)⟩
  · rintro ⟨hf1, hf2⟩ i j
    rw [S.einsteinTensor ⟨x, ha, hr, hkr, hsin⟩ ha_diff ha2 i j]
    have hcoef : -(2 * (deriv (deriv S.a) (x 0) / S.a (x 0))
        + (deriv S.a (x 0) / S.a (x 0)) ^ 2 + S.k / (S.a (x 0)) ^ 2) + Λ
        = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * p :=
      (spatial_coef_eq c Λ G.val ρ p (S.a (x 0)) (deriv S.a (x 0)) (deriv (deriv S.a) (x 0))
        S.k hc hf1).mpr hf2
    fin_cases i <;> fin_cases j <;> simp [metric, GeneralRelativity.perfectFluidStressEnergy]
    · have hrhs0 : 8 * Real.pi * G.val / (c : ℝ) ^ 4 * (ρ * (c : ℝ) ^ 2)
          = 3 * (8 * Real.pi * G.val / (3 * (c : ℝ) ^ 2) * ρ) := by
        field_simp [hc]
      rw [hrhs0]
      linarith
    · linear_combination (S.a (x 0) ^ 2 / (1 - S.k * x 1 ^ 2)) * hcoef
    · linear_combination (S.a (x 0) ^ 2 * x 1 ^ 2) * hcoef
    · linear_combination (S.a (x 0) ^ 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2) * hcoef

end FLRWSpacetime

/-!

## B. Real-coordinate scale factor and Friedmann derivation

Rewriting a cosmological model's scale factor `a(t)` as a function of the length-dimensioned time
coordinate `τ = c t` relates the FLRW Einstein tensor directly to the first- and second-order
Friedmann equations in `Physlib.Cosmology.FLRW`.

-/





/-- Evaluating `flrwScaleFactorOfReal` at `τ = c t` recovers the scale factor at cosmic time
`t`. -/
private lemma flrwScaleFactorOfReal_mul (c : SpeedOfLight) (U : Cosmology.FLRW) (t : Time) :
    flrwScaleFactorOfReal c U ((c : ℝ) * t.val) = U.a t := by
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  simp only [flrwScaleFactorOfReal, heq]

/-- Neighbourhood membership of the rescaled cosmic time `τ / c` in the model's open time
interval. -/
private lemma eventually_div_mem_I (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    ∀ᶠ τ in nhds ((c : ℝ) * t.val), (⟨τ / (c : ℝ)⟩ : Time) ∈ U.I := by
  have hcont : Continuous (fun τ : ℝ => (⟨τ / (c : ℝ)⟩ : Time)) :=
    Time.toRealCLE.symm.continuous.comp (continuous_id.div_const (c : ℝ))
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  exact (hcont.tendsto ((c : ℝ) * t.val)).eventually (heq.symm ▸ U.isOpen_I.mem_nhds ht)

/-- Pointwise derivative of the rescaled scale factor `τ ↦ a(τ / c)` in coordinate time `τ`. -/
private lemma hasDerivAt_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) {τ : ℝ}
    (hτ : (⟨τ / (c : ℝ)⟩ : Time) ∈ U.I) :
    HasDerivAt (flrwScaleFactorOfReal c U) (Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ)) τ := by
  have h1 : HasDerivAt (fun s : ℝ => U.a ⟨s⟩) (Time.deriv U.a ⟨τ / (c : ℝ)⟩) (τ / (c : ℝ)) :=
    Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a hτ)
  have h2 : HasDerivAt (fun s : ℝ => s / (c : ℝ)) (1 / (c : ℝ)) τ :=
    (hasDerivAt_id τ).div_const (c : ℝ)
  have hcomp := h1.scomp τ h2
  exact hcomp.congr_deriv (by simp [smul_eq_mul, div_eq_mul_inv, mul_comm])

/-- Neighbourhood differentiability of the rescaled scale factor around coordinate time
`τ = c t`. -/
private lemma eventually_differentiableAt_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW)
    {t : Time} (ht : t ∈ U.I) :
    ∀ᶠ τ in nhds ((c : ℝ) * t.val), DifferentiableAt ℝ (flrwScaleFactorOfReal c U) τ := by
  filter_upwards [eventually_div_mem_I c U ht] with τ hτ
  exact (hasDerivAt_flrwScaleFactorOfReal c U hτ).differentiableAt

/-- First derivative of the rescaled scale factor at `τ = c t`: `da/dτ = (1 / c) ∂ₜ a`. -/
private lemma deriv_flrwScaleFactorOfReal_eq (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    deriv (flrwScaleFactorOfReal c U) ((c : ℝ) * t.val) = Time.deriv U.a t / (c : ℝ) := by
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  have hτ : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) ∈ U.I := heq.symm ▸ ht
  simpa [heq] using (hasDerivAt_flrwScaleFactorOfReal c U hτ).deriv

/-- Second derivative of the rescaled scale factor at `τ = c t`: `d²a/dτ² = (1 / c²) ∂ₜ² a`. -/
private lemma hasDerivAt_deriv_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    HasDerivAt (deriv (flrwScaleFactorOfReal c U))
      (Time.deriv (Time.deriv U.a) t / (c : ℝ) ^ 2) ((c : ℝ) * t.val) := by
  have heq : deriv (flrwScaleFactorOfReal c U) =ᶠ[nhds ((c : ℝ) * t.val)]
      fun τ => Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ) := by
    filter_upwards [eventually_div_mem_I c U ht] with τ hτ
    exact (hasDerivAt_flrwScaleFactorOfReal c U hτ).deriv
  have h1 : HasDerivAt (fun s : ℝ => Time.deriv U.a ⟨s⟩)
      (Time.deriv (Time.deriv U.a) t) ((c : ℝ) * t.val / (c : ℝ)) := by
    have ht' : (c : ℝ) * t.val / (c : ℝ) = t.val := mul_div_cancel_left₀ t.val c.val_ne_zero
    rw [ht']
    exact Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_deriv_a ht)
  have h2 : HasDerivAt (fun s : ℝ => s / (c : ℝ)) (1 / (c : ℝ)) ((c : ℝ) * t.val) :=
    (hasDerivAt_id ((c : ℝ) * t.val)).div_const (c : ℝ)
  have hcomp1 := (h1.scomp ((c : ℝ) * t.val) h2).const_smul (1 / (c : ℝ))
  have hcomp : HasDerivAt (fun τ : ℝ => Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ))
      (Time.deriv (Time.deriv U.a) t / (c : ℝ) ^ 2) ((c : ℝ) * t.val) := by
    have hfun :
        (fun τ : ℝ => Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ)) =
        (1 / (c : ℝ)) • ((fun s : ℝ => Time.deriv U.a ⟨s⟩) ∘
          (fun s : ℝ => s / (c : ℝ))) := by
      ext τ
      simp [Pi.smul_apply, Function.comp_def, smul_eq_mul, div_eq_inv_mul]
    rw [hfun]
    exact hcomp1.congr_deriv (by simp [smul_eq_mul]; ring)
  exact hcomp.congr_of_eventuallyEq heq

/-- Rescaling `τ = c t` between the coordinate-time and physical-time first-order Friedmann
equations. -/
private lemma coordinateTime_firstOrder_iff (c : SpeedOfLight) (Λ g ρ k adot a : ℝ)
    (hc : (c : ℝ) ≠ 0) (ha : a ≠ 0) :
    (adot / (c : ℝ) / a) ^ 2
        = 8 * Real.pi * g / (3 * (c : ℝ) ^ 2) * ρ - k / a ^ 2 + Λ / 3 ↔
      (adot / a) ^ 2 = 8 * Real.pi * g / 3 * ρ - k * (c : ℝ) ^ 2 / a ^ 2 + Λ * (c : ℝ) ^ 2 / 3 := by
  constructor <;> intro h
  · have := congrArg (· * (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith
  · have := congrArg (· / (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith

/-- Rescaling `τ = c t` between the coordinate-time and physical-time second-order Friedmann
equations. -/
private lemma coordinateTime_secondOrder_iff (c : SpeedOfLight) (Λ g ρ p addot a : ℝ)
    (hc : (c : ℝ) ≠ 0) (ha : a ≠ 0) :
    addot / (c : ℝ) ^ 2 / a
        = -(4 * Real.pi * g / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ / 3 ↔
      addot / a = -(4 * Real.pi * g / 3) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ * (c : ℝ) ^ 2 / 3 := by
  constructor <;> intro h
  · have := congrArg (· * (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith
  · have := congrArg (· / (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith






end FLRW

end Cosmology

end

open GeneralRelativity GeneralRelativity.CoordinateCurvature Cosmology Cosmology.FLRW

theorem solution (c : SpeedOfLight) (U : Cosmology.FLRW)
    (F : Cosmology.CosmicFluid) (Λ : ℝ) (G : GravitationalConstant) {t : Time} (ht : t ∈ U.I)
    (x : Fin 4 → ℝ) (hx0 : x 0 = (c : ℝ) * t.val) (hr : x 1 ≠ 0)
    (hkr : 1 - U.geometry.curvature * (x 1) ^ 2 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    (∀ i j, (FLRWSpacetime.ofCosmology c U).toCoordinateMetric.einsteinTensor x i j
          + Λ * (FLRWSpacetime.ofCosmology c U).metric x i j
        = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * GeneralRelativity.perfectFluidStressEnergy c (F.ρ t) (F.p t)
            ((FLRWSpacetime.ofCosmology c U).metric x) i j)
      ↔ Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann U.a F.ρ U.geometry.curvature Λ
            G.val c t
          ∧ Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann U.a F.ρ F.p Λ G.val c t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have ha0_eq : flrwScaleFactorOfReal c U (x 0) = U.a t := by
    rw [hx0]
    exact flrwScaleFactorOfReal_mul c U t
  have ha : (FLRWSpacetime.ofCosmology c U).a (x 0) ≠ 0 := by
    simp only [FLRWSpacetime.ofCosmology, ha0_eq]
    exact U.a_ne_zero ht
  have ha_diff : ∀ᶠ τ in nhds (x 0), DifferentiableAt ℝ (FLRWSpacetime.ofCosmology c U).a τ := by
    rw [hx0]
    exact eventually_differentiableAt_flrwScaleFactorOfReal c U ht
  have hd2 := hasDerivAt_deriv_flrwScaleFactorOfReal c U ht
  have ha2 : DifferentiableAt ℝ (deriv (FLRWSpacetime.ofCosmology c U).a) (x 0) := by
    rw [hx0]
    exact hd2.differentiableAt
  have hd1_eq : deriv (flrwScaleFactorOfReal c U) (x 0) = Time.deriv U.a t / (c : ℝ) := by
    rw [hx0]
    exact deriv_flrwScaleFactorOfReal_eq c U ht
  have hd2_eq : deriv (deriv (flrwScaleFactorOfReal c U)) (x 0)
      = Time.deriv (Time.deriv U.a) t / (c : ℝ) ^ 2 := by
    rw [hx0]
    exact hd2.deriv
  rw [(FLRWSpacetime.ofCosmology c U).einsteinTensor_iff_friedmann c Λ G (F.ρ t) (F.p t) x
    ha hr hkr hsin ha_diff ha2]
  simp only [Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann,
    Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann, FLRWSpacetime.ofCosmology,
    ha0_eq, hd1_eq, hd2_eq]
  have hau : U.a t ≠ 0 := U.a_ne_zero ht
  exact and_congr
    (coordinateTime_firstOrder_iff c Λ G.val (F.ρ t) U.geometry.curvature (Time.deriv U.a t)
      (U.a t) hc hau)
    (coordinateTime_secondOrder_iff c Λ G.val (F.ρ t) (F.p t) (Time.deriv (Time.deriv U.a) t)
      (U.a t) hc hau)
