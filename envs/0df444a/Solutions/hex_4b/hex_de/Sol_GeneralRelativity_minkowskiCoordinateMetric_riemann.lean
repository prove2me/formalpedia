-- Prove2me | solution 1 for GeneralRelativity.minkowskiCoordinateMetric_riemann
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:41:52.092649+00:00
-- url     : https://prove2.me/submissions/a6a3cd3c-4769-4d3f-8e8a-007bb4f23fba

import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_f1.hex_fe.Def_PhyslibMinkowskiCoordinates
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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







/-- The coordinate partial derivative of a constant field vanishes. -/
lemma coordDeriv_const {n : ℕ} (μ : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun _ => c) x = 0 := by
  simp [coordDeriv]

/-- `coordDeriv` depends only on the pointwise values of the field. -/
lemma coordDeriv_congr {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (h : ∀ y, f y = g y) : coordDeriv μ f x = coordDeriv μ g x := by
  simp only [coordDeriv]
  exact congrArg (fun F => deriv F (x μ)) (funext fun s => h _)

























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





/-- A constant metric has vanishing Christoffel symbols at every point. -/
lemma christoffel_const {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (G : Tensor2 n)
    (hg : ∀ x, g x = G) (x : Fin n → ℝ) (k i j : Fin n) :
    christoffel g ginv x k i j = 0 := by
  have hpd : ∀ (μ a b : Fin n), coordDeriv μ (fun y => g y a b) x = 0 := by
    intro μ a b
    rw [coordDeriv_congr μ x (fun y => by rw [hg y])]
    exact coordDeriv_const μ (G a b) x
  simp only [christoffel]
  rw [Finset.sum_eq_zero (fun l _ => by rw [hpd i j l, hpd j i l, hpd l i j]; ring)]
  ring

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







/-- A constant metric has zero Riemann curvature at every point. -/
lemma riemann_const {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (G : Tensor2 n)
    (hg : ∀ x, g x = G) (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν = 0 := by
  have hc := fun y => christoffel_const g ginv G hg y
  have h1 : coordDeriv μ (fun y => christoffel g ginv y ρ ν σ) x = 0 := by
    rw [coordDeriv_congr μ x (fun y => hc y ρ ν σ)]
    exact coordDeriv_const μ 0 x
  have h2 : coordDeriv ν (fun y => christoffel g ginv y ρ μ σ) x = 0 := by
    rw [coordDeriv_congr ν x (fun y => hc y ρ μ σ)]
    exact coordDeriv_const ν 0 x
  have h3 : (∑ l, (christoffel g ginv x ρ μ l * christoffel g ginv x l ν σ
              - christoffel g ginv x ρ ν l * christoffel g ginv x l μ σ)) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    rw [hc x ρ μ l, hc x ρ ν l, hc x l ν σ, hc x l μ σ]
    ring
  rw [riemann, h1, h2, h3]
  ring

end CoordinateCurvature


end GeneralRelativity

end

open GeneralRelativity

theorem solution (x : Fin 4 → ℝ) (ρ σ μ ν : Fin 4) :
    minkowskiCoordinateMetric.riemann x ρ σ μ ν = 0 :=
  CoordinateCurvature.riemann_const minkowskiCoordinateMetric.g minkowskiCoordinateMetric.ginv
    minkowskiMetric4 (fun _ => rfl) x ρ σ μ ν
