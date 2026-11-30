-- Prove2me | solution 1 for GeneralRelativity.Schwarzschild.SchwarzschildSpacetime.ricci_flat_and_kretschmann
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:07:20.279606+00:00
-- url     : https://prove2.me/submissions/13800d03-6e99-46d6-b914-62ebadce3d36

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_74.hex_ac.Def_PhyslibSchwarzschildCoordinates
import Definitions.hex_d8.hex_60.Def_PhyslibSchwarzschildDeSitterCoordinates
import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_2a.hex_4f.Thm_GeneralRelativity_SchwarzschildDeSitter_SchwarzschildDeSitterSpacetime_ricciTensor_eq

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

















/-- The Ricci tensor of a coordinate metric is the Ricci tensor of its metric field and its
inverse. -/
@[simp] private lemma CoordinateMetric.ricciTensor_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (σ ν : Fin n) :
    C.ricciTensor x σ ν = CoordinateCurvature.ricciTensor C.g C.ginv x σ ν := rfl









end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Schwarzschild black hole spacetime

Exterior Schwarzschild black hole structure `SchwarzschildSpacetime`, its radial metric function
`f(r) = 1 - 2M/r`, radial Christoffel symbols, direct coordinate-level Riemann components, and
matching to the exterior of `IncompressibleSphere`.

## i. Overview

Starting from the line element `g = diag(-f, f⁻¹, r², r² sin²θ)` with radial metric function
`f = 1 - 2M/r`, where `M` is the mass of `S : SchwarzschildSpacetime`, this module views the metric
as a `StaticSpherical.StaticSphericalMetric`, computes radial derivatives of the metric and its static Newtonian
potential `Φ = -M/r`, and evaluates the radial Christoffel symbols `Γ^t_{tr}` and `Γ^r_{rr}`
from the metric components.

Note that this module uses the `(-, +, +, +)` signature (`g_tt = -f`), whereas
`IncompressibleSphere.gttOut` stores the positive factor `f = 1 - r_s / r` directly.

## ii. Key results

- `SchwarzschildSpacetime`, `SchwarzschildSpacetime.metricFn`,
  `SchwarzschildSpacetime.toStaticSpherical`, `SchwarzschildSpacetime.toCoordinateMetric`,
  `SchwarzschildSpacetime.metric`, `SchwarzschildSpacetime.metricInv` : Schwarzschild spacetime
  structure, metric function `1 - 2M / r`, and coordinate metric.
- `SchwarzschildSpacetime.ofIncompressibleSphere`,
  `SchwarzschildSpacetime.metricFn_ofIncompressibleSphere`,
  `SchwarzschildSpacetime.metric_tt_ofIncompressibleSphere`,
  `SchwarzschildSpacetime.metric_rr_ofIncompressibleSphere` : exterior matching with
  `IncompressibleSphere`.
- `SchwarzschildSpacetime.christoffelTtr_from_metric`,
  `SchwarzschildSpacetime.christoffelRrr_from_metric` : radial Christoffel symbols derived from
  the metric.

The coordinate Riemann, Ricci, scalar, and Einstein tensors are proved in
`Schwarzschild/CoordinateCurvature.lean` from `SchwarzschildSpacetime.toCoordinateMetric`.

## iii. Table of contents

- A. Metric function and radial Christoffel symbols
- B. Exterior matching with the incompressible sphere

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1-6.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 & Ch. 31.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace Schwarzschild

/-!

## A. Metric function and radial Christoffel symbols

From the Schwarzschild metric function `f = 1 - 2M/r` and diagonal inverse metric
`diag(-f⁻¹, f, r⁻², r⁻² sin⁻²θ)`, differentiating the radial metric components determines the mixed
Christoffel symbols `Γ^t_{tr}` and `Γ^r_{rr}`.

-/



namespace SchwarzschildSpacetime

















/-- The covariant field of `S.toCoordinateMetric` is `S.metric`. -/
@[simp] private lemma toCoordinateMetric_g (S : SchwarzschildSpacetime) :
    S.toCoordinateMetric.g = S.metric := rfl

/-- The inverse field of `S.toCoordinateMetric` is `S.metricInv`. -/
@[simp] private lemma toCoordinateMetric_ginv (S : SchwarzschildSpacetime) :
    S.toCoordinateMetric.ginv = S.metricInv := rfl























/-!

## B. Exterior matching with the incompressible sphere

Matching the exterior mass `M = r_s / 2` to the constant-density sphere connects the point-mass
Schwarzschild geometry to the uniform-density stellar interior. The Riemann, Ricci, scalar, and
Einstein tensors are computed from the coordinate metric in `Schwarzschild/CoordinateCurvature.lean`.

-/









end SchwarzschildSpacetime

end Schwarzschild

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Schwarzschild curvature in the orthonormal frame

The Schwarzschild Weyl tensor, Ricci flatness, Kretschmann scalar, and Newtonian tidal potential
in the orthonormal frame `(t, r, θ, φ)`.

## i. Overview

In the orthonormal frame `(t, r, θ, φ)`, the Schwarzschild curvature is a purely electric Weyl
tensor determined by `E = diag(0, -2k, k, k)` with `k = M / r³`:

`R_{ijlm} = δ_{il} E_{jm} - δ_{im} E_{jl} - δ_{jl} E_{im} + δ_{jm} E_{il}`.

This module builds that tensor as a `RiemannTensor 4`, proves its Ricci flatness against
`minkowski` (via the general Ricci contraction), computes its sum of squares `48 k²` (yielding
the Kretschmann scalar `48 M² / r⁶` for any `SchwarzschildSpacetime`), and proves it is purely
electric. The final Section C works the opposite way round: rather than deriving the tidal
eigenvalues from the curvature tensor, it postulates the coordinate-frame entries
`∓g_{tt} (2M/r³)` and `g^{rr} (M/r³)` and shows that frame rescaling of `SchwarzschildSpacetime`
metric components reproduces the eigenvalues of the Hessian of `Φ = -M / r`, thereby certifying
that the postulated eigenvalues agree with the metric. (Here `tidalPart (-2M/r³) (M/r³)` is the
Hessian of `Φ`, not the frame Riemann tensor.)

## ii. Key results

- `electricPart`, `electricPart_symm`, `electricPart_trace` : trace-free static Weyl electric
  matrix `diag(0, -2k, k, k)`.
- `electricWeylRiemann`, `ricci_eq_zero`, `electricWeyl_frameSumOfSquares_eq` : Schwarzschild
  frame curvature `RiemannTensor 4`, Ricci flatness, and frame sum of squares `48 k²`.
- `weyl_purely_electric` : every component with one temporal index vanishes.
- `SchwarzschildSpacetime.frameRiemann`, `SchwarzschildSpacetime.kretschmann_scalar`,
  `SchwarzschildSpacetime.tidalPart_eq_electricPart`,
  `SchwarzschildSpacetime.electricPart_from_metric` : Schwarzschild spacetime frame curvature,
  Kretschmann invariant `48 M² / r⁶`, tidal Hessian match, and metric electric eigenvalues.

## iii. Table of contents

- A. The electric Weyl tensor and frame curvature
- B. Ricci flatness, Kretschmann scalar, and purely electric property
- C. Tidal Hessian and electric eigenvalues for SchwarzschildSpacetime

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1-6.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 & Ch. 31.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace Schwarzschild

/-!

## A. The electric Weyl tensor and frame curvature

In a static orthonormal frame `(t, r, θ, φ)` outside a spherical mass, tidal gravity is captured by
the trace-free electric part `E = diag(0, -2k, k, k)` of the Weyl tensor, with `k = M / r³`.

-/









/-!

## B. Ricci flatness, Kretschmann scalar, and purely electric property

Contracting `electricWeylRiemann k` with the Minkowski frame metric yields zero Ricci tensor, while
squaring all 256 frame components yields `48 k²`.

-/



/-- The frame Kretschmann sum of squares of `electricWeylRiemann k` equals `48 k²`. -/
private lemma electricWeyl_frameSumOfSquares_eq (k : ℝ) :
    (electricWeylRiemann k).frameSumOfSquares = 48 * k ^ 2 := by
  simp [RiemannTensor.frameSumOfSquares, electricWeylRiemann, electricPart, Fin.sum_univ_four,
    two_mul, add_assoc]
  ring



/-!

## C. Tidal Hessian and electric eigenvalues for SchwarzschildSpacetime

In the weak-field exterior region, the radial tidal eigenvalues `diag(0, -2M/r³, M/r³, M/r³)` of
a `SchwarzschildSpacetime` match both the Newtonian potential Hessian and the orthonormal-frame
components rescaled from the Schwarzschild coordinate metric.

-/



namespace SchwarzschildSpacetime



/-- The Schwarzschild Kretschmann scalar `48 M² / r⁶` in the orthonormal frame at radius `r`. -/
private lemma kretschmann_scalar (S : SchwarzschildSpacetime) (r : ℝ) (hr : r ≠ 0) :
    (S.frameRiemann r).frameSumOfSquares = 48 * S.M ^ 2 / r ^ 6 := by
  rw [frameRiemann, electricWeyl_frameSumOfSquares_eq]
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr
  field_simp













end SchwarzschildSpacetime

end Schwarzschild

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Schwarzschild–de Sitter curvature from the metric components

Derivation of the six independent Riemann curvature components and `Λ`-independent Weyl electric
eigenvalues directly from `SchwarzschildDeSitterSpacetime`.

## i. Overview

With radial metric function `f = 1 - 2M/r - Λr²/3` (`SchwarzschildDeSitterSpacetime.metricFn`)
and half-derivative `n = f'/2 = M/r² - Λr/3` (`SchwarzschildDeSitterSpacetime.metricFnHalfDeriv`),
the mixed radial Christoffel symbols are `Γ^t_{tr} = n / f` and `Γ^r_{rr} = -n / f`.
Differentiating these expressions yields all six independent Riemann components for general `Λ`:

- `R^t{}_{rtr} = (2M / r³ + Λ / 3) / f`,
- `R^t{}_{θtθ} = R^r{}_{θrθ} = Λ r² / 3 - M / r`,
- `R^t{}_{φtφ} = R^r{}_{φrφ} = (Λ r² / 3 - M / r) sin²θ`,
- `R^θ{}_{φθφ} = (2M / r + Λ r² / 3) sin²θ`.

Lowering into the orthonormal frame and subtracting the trace piece `-(Λ / 3) g` recovers
`electricPart (M / r³)` for every `Λ`: the cosmological constant shifts Ricci curvature while
leaving the Weyl tidal field unchanged.

## ii. Key results

- `SchwarzschildDeSitterSpacetime`, `SchwarzschildDeSitterSpacetime.metric`,
  `SchwarzschildDeSitterSpacetime.metricInv`, `SchwarzschildDeSitterSpacetime.toCoordinateMetric`,
  `SchwarzschildDeSitterSpacetime.metricFn`,
  `SchwarzschildDeSitterSpacetime.metricFnHalfDeriv` : Schwarzschild–de Sitter spacetime structure,
  coordinate metric, inverse, and metric function.
- `SchwarzschildDeSitterSpacetime.metricFn_zero_lambda` : reduction to
  `SchwarzschildSpacetime.metricFn` at `Λ = 0`.
- `SchwarzschildDeSitterSpacetime.riemann_t_rtr`,
  `SchwarzschildDeSitterSpacetime.riemann_t_thetatheta`,
  `SchwarzschildDeSitterSpacetime.riemann_t_phitphi`,
  `SchwarzschildDeSitterSpacetime.riemann_r_thetar`,
  `SchwarzschildDeSitterSpacetime.riemann_r_phirphi`,
  `SchwarzschildDeSitterSpacetime.riemann_theta_phitheta` : all six Riemann components for general
  `Λ`.
- `SchwarzschildDeSitterSpacetime.weyl_rr`, `SchwarzschildDeSitterSpacetime.weyl_thetatheta`,
  `SchwarzschildDeSitterSpacetime.weyl_phiphi` : `Λ`-independence of the Weyl electric eigenvalues.

## iii. Table of contents

- A. Metric function, half-derivative, and Christoffel symbols
- B. The six Riemann components for general `Λ`
- C. `Λ`-independence of the Weyl electric eigenvalues

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1) & Sec. 4.2.
  [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 & Ch. 27.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace SchwarzschildDeSitter

/-!

## A. Metric function, half-derivative, and Christoffel symbols

The Kottler metric is determined by the radial metric function `f(r) = 1 - 2M/r - Λr²/3`, whose
half-derivative `n(r) = M/r² - Λr/3` governs all non-vanishing radial Christoffel symbols.

-/



namespace SchwarzschildDeSitterSpacetime



-- Factored out to avoid repeated factor-of-2 cancellation in Christoffel and Riemann expressions.












/-- The covariant field of `S.toCoordinateMetric` is `S.metric`. -/
@[simp] private lemma toCoordinateMetric_g (S : SchwarzschildDeSitterSpacetime) :
    S.toCoordinateMetric.g = S.metric := rfl

/-- The inverse field of `S.toCoordinateMetric` is `S.metricInv`. -/
@[simp] private lemma toCoordinateMetric_ginv (S : SchwarzschildDeSitterSpacetime) :
    S.toCoordinateMetric.ginv = S.metricInv := rfl

/-- At `Λ = 0`, the Kottler radial metric function reduces to the Schwarzschild metric
function. -/
private lemma metricFn_zero_lambda (M r : ℝ) :
    (SchwarzschildDeSitterSpacetime.mk M 0).metricFn r =
      (Schwarzschild.SchwarzschildSpacetime.mk M).metricFn r := by
  simp [metricFn, Schwarzschild.SchwarzschildSpacetime.metricFn]





















/-!

## B. The six Riemann components for general `Λ`

Each independent Riemann curvature component combines the Kottler mass potential `-M/r` with the
cosmological constant contribution `Λr²/3`.

-/



















/-!

## C. `Λ`-independence of the Weyl electric eigenvalues

Subtracting the isotropic cosmological trace part `(Λ / 3) g` in the orthonormal frame isolates
the pure Weyl tidal tensor `electricPart (M / r³)`, demonstrating that `Λ` does not affect local
tidal stretching.

-/







end SchwarzschildDeSitterSpacetime

end SchwarzschildDeSitter

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Schwarzschild curvature from the coordinate metric

Vacuum Schwarzschild Riemann, Ricci, scalar, and Einstein tensors obtained from the coordinate
metric by specializing `SchwarzschildDeSitterSpacetime` to `Λ = 0`.

## i. Overview

Specializing `S.toDeSitter` (`⟨S.M, 0⟩ : SchwarzschildDeSitterSpacetime`) to `Λ = 0` matches
`S.metric` and `S.metricInv`, recovering all six independent Riemann components, Ricci flatness
`Ric = 0`, vanishing scalar curvature `R = 0`, and vacuum Einstein equations `G = 0`.

## ii. Key results

- `SchwarzschildSpacetime.toDeSitter` : Schwarzschild–de Sitter embedding at `Λ = 0`.
- `SchwarzschildSpacetime.toDeSitter_M`, `SchwarzschildSpacetime.toDeSitter_Λ`,
  `SchwarzschildSpacetime.toDeSitter_metricFn`, `SchwarzschildSpacetime.toDeSitter_metric`,
  `SchwarzschildSpacetime.toDeSitter_metricInv` : reduction from `toDeSitter` at `Λ = 0`.
- `SchwarzschildSpacetime.riemann_components_from_coordinateMetric` : all six independent
  Schwarzschild Riemann components computed from the coordinate metric.
- `SchwarzschildSpacetime.ricciTensor_eq_zero`, `SchwarzschildSpacetime.ricciScalar_eq_zero`,
  `SchwarzschildSpacetime.einsteinTensor_eq_zero` : vacuum Einstein solution theorems.

## iii. Table of contents

- A. Schwarzschild specialization at `Λ = 0`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1-6.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 & Ch. 31.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace Schwarzschild

open GeneralRelativity.CoordinateCurvature GeneralRelativity.SchwarzschildDeSitter

namespace SchwarzschildSpacetime

/-!

## A. Schwarzschild specialization at `Λ = 0`

Because a Schwarzschild black hole is the zero-cosmological-constant limit of Schwarzschild–de
Sitter spacetime, its coordinate Riemann, Ricci, scalar, and Einstein tensors follow by evaluating
at `Λ = 0`.

-/







/-- At `Λ = 0`, `S.toDeSitter.metricFn` agrees pointwise with `S.metricFn`. -/
@[simp]
private lemma toDeSitter_metricFn (S : SchwarzschildSpacetime) (r : ℝ) :
    S.toDeSitter.metricFn r = S.metricFn r :=
  SchwarzschildDeSitterSpacetime.metricFn_zero_lambda S.M r

/-- At `Λ = 0`, `S.toDeSitter.metric` reduces to `S.metric`. -/
private lemma toDeSitter_metric (S : SchwarzschildSpacetime) : S.toDeSitter.metric = S.metric := by
  ext x i j
  simp [SchwarzschildDeSitterSpacetime.metric, SchwarzschildDeSitterSpacetime.toStaticSpherical,
    StaticSpherical.StaticSphericalMetric.metric, metric, toStaticSpherical]

/-- At `Λ = 0`, `S.toDeSitter.metricInv` reduces to `S.metricInv`. -/
private lemma toDeSitter_metricInv (S : SchwarzschildSpacetime) :
    S.toDeSitter.metricInv = S.metricInv := by
  ext x i j
  simp [SchwarzschildDeSitterSpacetime.metricInv, SchwarzschildDeSitterSpacetime.toStaticSpherical,
    StaticSpherical.StaticSphericalMetric.metricInv, metricInv, toStaticSpherical]



/-- Metric-level Ricci flatness for Schwarzschild: `Ric = 0` directly from `S.metric` and
`S.metricInv`. -/
private lemma ricciTensor_eq_zero (S : SchwarzschildSpacetime)
    (p : S.toStaticSpherical.RegularPoint) (σ ν : Fin 4) :
    S.toCoordinateMetric.ricciTensor p.x σ ν = 0 := by
  simp only [CoordinateMetric.ricciTensor_apply, S.toCoordinateMetric_g, S.toCoordinateMetric_ginv]
  have hf0 : S.toDeSitter.toStaticSpherical.metricFn (p.x 1) ≠ 0 := by
    change S.toDeSitter.metricFn (p.x 1) ≠ 0
    rw [S.toDeSitter_metricFn]
    exact p.hf
  have h := S.toDeSitter.ricciTensor_eq ⟨p.x, p.hr, hf0, p.hsin⟩ σ ν
  simp only [CoordinateMetric.ricciTensor_apply, S.toDeSitter.toCoordinateMetric_g,
    S.toDeSitter.toCoordinateMetric_ginv] at h
  rw [S.toDeSitter_metric, S.toDeSitter_metricInv] at h
  have hΛ : S.toDeSitter.Λ = 0 := rfl
  simpa only [hΛ, zero_mul] using h





end SchwarzschildSpacetime

end Schwarzschild

end GeneralRelativity

end

open GeneralRelativity
open GeneralRelativity.Schwarzschild
open GeneralRelativity.Schwarzschild.SchwarzschildSpacetime

theorem solution (S : SchwarzschildSpacetime) :
    (∀ (p : S.toStaticSpherical.RegularPoint) (σ ν : Fin 4),
      S.toCoordinateMetric.ricciTensor p.x σ ν = 0) ∧
    (∀ (r : ℝ), r ≠ 0 → (S.frameRiemann r).frameSumOfSquares = 48 * S.M ^ 2 / r ^ 6) :=
  ⟨S.ricciTensor_eq_zero, S.kretschmann_scalar⟩
