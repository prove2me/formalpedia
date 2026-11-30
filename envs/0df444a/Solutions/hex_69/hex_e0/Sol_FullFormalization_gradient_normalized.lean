-- Prove2me | solution 1 for FullFormalization.gradient_normalized
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-09T05:52:38.624972+00:00
-- url     : https://prove2.me/submissions/5a8be39f-7a11-4946-bd07-b235901d0ca7

-- Generated from F:/20261008/FullFormalization\FullFormalization\TheoremA.lean (Phase 3-4): proof kept, declaration hoisted out
-- of its namespace as the top-level `theorem solution`, shorter
-- helpers pasted verbatim, imports rewritten to Def bundles and
-- Thm_ stubs.
/-
  FullFormalization.TheoremA

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`.
  Theorem A (source lines 17-56, boxed at line 3002) assembled from the pieces
  that are already verified elsewhere in this development.

  The three layers:

  * `nag_upper_bound_normalized` — (1.1)/(17.1) in the normalised setting
    `L = 1`, `x⋆ = 0`, `f⋆ = 0`, where the initial point is `r` and the radius is
    `‖r‖`: `F_N - f⋆ = F_N ≤ τ_N ‖r‖²`.  For `N ≥ 2` this is the master
    certificate (7.1) of section 12 — `CertificateIdentities` (9.1), (10.1),
    (11.1), (11.2) fed into `MasterCertificate.telescope` — combined with the
    nonnegativity of the interpolation residual (2.2), of the square terms
    (sections 14-16) and of the weights (section 13).  For `N = 1` it is the
    dedicated certificate (18.1) of section 18 (`NAGUpperBound.boundary_bound`),
    whose value `1/6` is exactly `τ_1`, so the two branches join without gap.

  * `theorem_A_upper` — the general `L, R` form (19.1)/(32.1).  Given an
    admissible `f` with optimiser `x⋆` and `‖x₀ - x⋆‖ ≤ R`, the normalised
    function is `f_N y = (f (x⋆ + R y) - f⋆)/(L R²)`, which is
    `NormalizedAtZero`; `Scaling.gradient_scaled` and `Scaling.differentiable_scaled`
    (with the local `gradient_normalized`/`gradient_const_add`) show that both
    NAG trajectories are related by `x_k = x⋆ + R · x_k^N` (proved directly, as
    in `Scaling.nag_pair_scaled`, but starting from the general `x₀`), and
    `nag_upper_bound_normalized` applied to `f_N` then gives the bound.

  * `theorem_A_attainment` / `theorem_A` / `theorem_A_sup` — the equality case of
    section 20: the one-dimensional Huber function (`Huber1D.huber_attainment`)
    is `NormalizedAtZero` and attains `τ_N` exactly.  **The supremum claim is
    stated in both forms**: `theorem_A_sup` is the literal `sSup` statement, and
    `theorem_A` is the equivalent pair "every admissible function satisfies the
    upper bound" ∧ "some admissible function attains it".  The pair form is the
    one used to *prove* the supremum (upper half + attained value), and the two
    forms are equivalent, so neither weakens the mathematics.
    (`theorem_A_attainment_admissible` records the same attainment in the
    source's own `Admissible`-class vocabulary.)

  **Scalar-multiplication pitfall** (hit three times earlier in this project):
  a bare `(1/2) • v` elaborates the numeral at type `ℕ`.  Every scalar in this
  file is written with an explicit `ℝ` ascription, e.g. `((1 : ℝ) / 2) • v`.

  Nothing is postulated: no `sorry`, `admit`, `axiom` or `unsafe`.
-/

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Definitions.hex_3d.hex_76.Def_Certificate
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_1b.hex_e5.Def_Huber1D
import Definitions.hex_5c.hex_18.Def_NAGUpperBound
import Definitions.hex_1a.hex_87.Def_Positivity
import Definitions.hex_6a.hex_9f.Def_RationalNAG
import Definitions.hex_27.hex_ab.Def_Scaling
import Definitions.hex_3a.hex_b9.Def_TheoremA
import Theorems.hex_4c.hex_41.Thm_FullFormalization_comp_smul_one
import Theorems.hex_53.hex_e0.Thm_FullFormalization_toDual_smul_real

open scoped Gradient RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace FullFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### (1.1) / (17.1): the upper bound in the normalised setting -/



/-! ### Auxiliary gradient lemmas for the scaling (32.1) -/











/-! ### (19.1): the general `L, R` upper bound -/



/-! ### (20.4): the matching lower bound, and Theorem A -/











end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open FullFormalization in

theorem solution {f : E → ℝ} (hd : Differentiable ℝ f) {L R : ℝ} (hL : 0 < L)
    (hR : 0 < R) (xstar y : E) :
    ∇ (fun z : E => (1 / (L * R ^ 2)) * (f (xstar + R • z) - f xstar)) y
      = (1 / (L * R)) • ∇ f (xstar + R • y) := by
  have hφ : HasFDerivAt (fun z : E => xstar + R • z) (R • (1 : E →L[ℝ] E)) y := by
    have h : HasFDerivAt (fun z : E => xstar + R • z)
        ((0 : E →L[ℝ] E) + R • (1 : E →L[ℝ] E)) y :=
      (hasFDerivAt_const xstar y).add ((hasFDerivAt_id y).const_smul R)
    simpa using h
  have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f (xstar + R • y)))
      (xstar + R • y) := by
    have h := (hd (xstar + R • y)).hasFDerivAt
    rwa [← toDual_gradient] at h
  have hcomp : HasFDerivAt (fun z : E => f (xstar + R • z))
      ((InnerProductSpace.toDual ℝ E (∇ f (xstar + R • y))).comp
        (R • (1 : E →L[ℝ] E))) y := by
    simpa [Function.comp_def] using hf.comp y hφ
  have hval : (InnerProductSpace.toDual ℝ E (∇ f (xstar + R • y))).comp
        (R • (1 : E →L[ℝ] E))
      = InnerProductSpace.toDual ℝ E (R • ∇ f (xstar + R • y)) := by
    rw [toDual_smul_real, comp_smul_one]
  have hcomp' : HasFDerivAt (fun z : E => f (xstar + R • z))
      (InnerProductSpace.toDual ℝ E (R • ∇ f (xstar + R • y))) y := by
    rwa [hval] at hcomp
  have h2 : HasFDerivAt (fun z : E => f (xstar + R • z) - f xstar)
      (InnerProductSpace.toDual ℝ E (R • ∇ f (xstar + R • y))) y :=
    hcomp'.sub_const (f xstar)
  have h3 : HasFDerivAt (fun z : E => (1 / (L * R ^ 2)) * (f (xstar + R • z) - f xstar))
      ((1 / (L * R ^ 2)) • InnerProductSpace.toDual ℝ E (R • ∇ f (xstar + R • y))) y :=
    h2.const_mul (1 / (L * R ^ 2))
  have hsc : (1 / (L * R ^ 2)) • (R • ∇ f (xstar + R • y))
      = (1 / (L * R)) • ∇ f (xstar + R • y) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [← toDual_smul_real, hsc] at h3
  have hg : HasGradientAt (fun z : E => (1 / (L * R ^ 2)) * (f (xstar + R • z) - f xstar))
      ((1 / (L * R)) • ∇ f (xstar + R • y)) y := h3
  exact hg.gradient
