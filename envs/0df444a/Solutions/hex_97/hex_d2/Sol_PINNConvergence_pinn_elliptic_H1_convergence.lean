-- Prove2me | solution 1 for PINNConvergence.pinn_elliptic_H1_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:53:09.688819+00:00
-- url     : https://prove2.me/submissions/9e4e50da-441d-422c-b6b3-c8f65c48c828

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

section
/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing
      the origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

Source: alejandro-soto-franco/EllipticPDE, commit d25bc25df4289edc13cb4fa6b79a7d88cbe5b12b. Sections combined for pinned-platform use.
-/
section
/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/



/-!
# H¹ and H₀¹ as weak-derivative Hilbert spaces

We realise `W^{1,2}(Ω)` as the **graph of the weak-gradient operator** inside the Hilbert space
`L²(Ω) × (L²(Ω))ᵈ` (encoded as `PiLp 2` over `Fin (d+1)`: coordinate `0` is the function,
coordinate `i.succ` the `i`-th weak partial). The weak-gradient relation is orthogonality to a
family of explicit "constraint vectors", so `W^{1,2}` is an orthogonal complement: closed,
complete, and a real Hilbert space with no further work.
-/


open MeasureTheory
open scoped RealInnerProductSpace ENNReal Distributions

noncomputable section

namespace MeasureTheory.L2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The real `L²` inner product of two classes is the integral of the product of their
representatives. -/
lemma real_inner_eq_integral (f g : Lp ℝ 2 μ) : ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => Real.inner_apply _ _)

/-- The squared `L²` norm of a real class is the integral of the square of a representative. -/
lemma norm_sq_eq_integral_sq (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, real_inner_eq_integral]
  simp_rw [pow_two]

/-- The product of two real `L²` classes is integrable. -/
lemma integrable_mul (f g : Lp ℝ 2 μ) : Integrable (fun x => f x * g x) μ :=
  (L2.integrable_inner f g).congr (Filter.Eventually.of_forall fun _ => Real.inner_apply _ _)

/-- The square of a real `L²` class is integrable. -/
lemma integrable_sq (f : Lp ℝ 2 μ) : Integrable (fun x => f x ^ 2) μ :=
  (integrable_mul f f).congr (Filter.Eventually.of_forall fun _ => (pow_two _).symm)

end MeasureTheory.L2

namespace EllipticPdes.Sobolev

variable {d : ℕ}

/-- The real `L²` space on a domain `Ω ⊆ ℝ^d` (restricted Lebesgue measure). -/
abbrev L2D (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict Ω)

/-- Ambient Hilbert space for the graph encoding: a function value together with `d` gradient
components, with the ℓ² (H¹) inner product. Coordinate `0` is the function; coordinate `i.succ`
is the `i`-th weak partial derivative. -/
abbrev H1amb (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp 2 (fun _ : Fin (d + 1) => L2D Ω)

namespace H1amb

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The function component of an ambient vector (coordinate `0`). -/
def fn (U : H1amb Ω) : L2D Ω := U 0

/-- The `i`-th gradient component of an ambient vector (coordinate `i.succ`). -/
def grad (U : H1amb Ω) (i : Fin d) : L2D Ω := U i.succ

/-- The function component is coordinate `0`. -/
lemma fn_def (U : H1amb Ω) : U.fn = U 0 := rfl

/-- The `i`-th gradient component is coordinate `i.succ`. -/
lemma grad_def (U : H1amb Ω) (i : Fin d) : U.grad i = U i.succ := rfl

/-- The `H¹` norm splits into the function part and the gradient part. -/
lemma norm_sq_eq (U : H1amb Ω) : ‖U‖ ^ 2 = ‖U.fn‖ ^ 2 + ∑ i, ‖U.grad i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  rfl

/-- The function part is bounded by the `H¹` norm. -/
lemma norm_fn_le (U : H1amb Ω) : ‖U.fn‖ ≤ ‖U‖ := PiLp.norm_apply_le U 0

/-- Each gradient component is bounded by the `H¹` norm. -/
lemma norm_grad_le (U : H1amb Ω) (i : Fin d) : ‖U.grad i‖ ≤ ‖U‖ := PiLp.norm_apply_le U i.succ

/-- The `H¹` inner product is the sum of the `L²` inner products of the function parts and of
the gradient components. -/
lemma inner_eq (U V : H1amb Ω) : ⟪U, V⟫ = ⟪U.fn, V.fn⟫ + ∑ i, ⟪U.grad i, V.grad i⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  rfl

end H1amb

/-- Inner product of a single-coordinate vector against an ambient vector picks out the
coordinate: `⟪single j a, U⟫ = ⟪a, U j⟫`. -/
lemma inner_single_left {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (j : Fin (d + 1)) (a : L2D Ω) (U : H1amb Ω) :
    ⟪PiLp.single 2 j a, U⟫ = ⟪a, U j⟫ := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same]
  · intro b _ hb
    rw [PiLp.single_eq_of_ne (p := 2) hb]
    simp
  · simp

/-! ### Test functions and their `L²` classes -/

/-- The `i`-th classical partial derivative of `φ` (a directional `fderiv`). -/
def partialD (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)

/-- The `i`-th partial derivative at a point is the `fderiv` applied to the `i`-th basis
vector. -/
lemma partialD_apply (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialD i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

/-- At a point of differentiability the `i`-th partial derivative is the line derivative along
the `i`-th basis vector. -/
lemma partialD_eq_lineDeriv {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    partialD i φ x = lineDeriv ℝ φ x (EuclideanSpace.single i 1) :=
  hφ.lineDeriv_eq_fderiv.symm

/-- `partialD` is additive on differentiable functions. -/
lemma partialD_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) (i : Fin d) :
    partialD i (φ + ψ) = partialD i φ + partialD i ψ := by
  funext x
  simp only [partialD, Pi.add_apply]
  rw [fderiv_add (hφ x) (hψ x), _root_.add_apply]

/-- `partialD` commutes with scalar multiplication on differentiable functions. -/
lemma partialD_const_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ) (c : ℝ) (i : Fin d) :
    partialD i (c • φ) = c • partialD i φ := by
  funext x
  simp only [partialD, Pi.smul_apply]
  rw [fderiv_const_smul (hφ x) c, _root_.smul_apply]

/-- The classical partial of the zero function is zero. -/
lemma partialD_zero (i : Fin d) :
    partialD i (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  funext x; simp [partialD]

/-- The topological support of a partial derivative sits inside the support of the
function: off `tsupport φ` the function is locally zero, so `fderiv` vanishes. -/
lemma tsupport_partialD_subset (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (partialD i φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ) (EuclideanSpace.single i 1)

/-- A smooth, compactly supported test function whose support sits inside `Ω`. -/
def IsTestFn (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

namespace IsTestFn

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A test function is smooth. -/
lemma contDiff (h : IsTestFn Ω φ) : ContDiff ℝ (⊤ : ℕ∞) φ := h.1

/-- A test function has compact support. -/
lemma hasCompactSupport (h : IsTestFn Ω φ) : HasCompactSupport φ := h.2.1

/-- The support of a test function lies in the domain. -/
lemma tsupport_subset (h : IsTestFn Ω φ) : tsupport φ ⊆ Ω := h.2.2

/-- A test function is differentiable. -/
lemma differentiable (h : IsTestFn Ω φ) : Differentiable ℝ φ := h.1.differentiable (by simp)

/-- A test function is continuous. -/
lemma continuous (h : IsTestFn Ω φ) : Continuous φ := h.1.continuous

/-- Test functions are monotone in the domain: a test function of `Ω` is a test
function of any superset. -/
lemma mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω ⊆ Ω')
    (h : IsTestFn Ω φ) : IsTestFn Ω' φ :=
  ⟨h.1, h.2.1, h.2.2.trans hsub⟩

/-- Each partial derivative of a test function is continuous. -/
lemma continuous_partialD (h : IsTestFn Ω φ) (i : Fin d) : Continuous (partialD i φ) :=
  ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Each partial derivative of a test function has compact support. -/
lemma hasCompactSupport_partialD (h : IsTestFn Ω φ) (i : Fin d) :
    HasCompactSupport (partialD i φ) := by
  exact h.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

/-- `φ` being a test function is preserved under sums. -/
lemma add (h : IsTestFn Ω φ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (h' : IsTestFn Ω ψ) :
    IsTestFn Ω (φ + ψ) :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by
    refine Set.Subset.trans ?_ (Set.union_subset h.2.2 h'.2.2)
    refine (closure_mono (Function.support_add φ ψ)).trans ?_
    rw [closure_union]
    exact subset_rfl⟩

/-- `φ` being a test function is preserved under scalar multiplication. -/
lemma const_smul (h : IsTestFn Ω φ) (c : ℝ) : IsTestFn Ω (c • φ) :=
  ⟨h.1.const_smul c,
    h.2.1.of_isClosed_subset isClosed_closure (tsupport_smul_subset_right (fun _ => c) φ),
    (tsupport_smul_subset_right (fun _ => c) φ).trans h.2.2⟩

/-- The zero function is a test function. -/
lemma zero : IsTestFn Ω (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

/-- A test function lies in `L²(Ω)`. -/
lemma memLp (h : IsTestFn Ω φ) : MemLp φ 2 (volume.restrict Ω) :=
  h.continuous.memLp_of_hasCompactSupport h.2.1

alias mem_lp := memLp

/-- Each partial derivative of a test function lies in `L²(Ω)`. -/
lemma memLp_partialD (h : IsTestFn Ω φ) (i : Fin d) :
    MemLp (partialD i φ) 2 (volume.restrict Ω) :=
  (h.continuous_partialD i).memLp_of_hasCompactSupport (h.hasCompactSupport_partialD i)

/-- The `L²(Ω)` class of a test function. -/
def testCls (h : IsTestFn Ω φ) : L2D Ω := h.memLp.toLp φ

/-- The `L²(Ω)` class of the `i`-th partial derivative of a test function. -/
def partialCls (h : IsTestFn Ω φ) (i : Fin d) : L2D Ω :=
  (h.memLp_partialD i).toLp (partialD i φ)

/-- A representative of `testCls` is the test function almost everywhere. -/
@[simp] lemma coeFn_testCls (h : IsTestFn Ω φ) : ⇑h.testCls =ᵐ[volume.restrict Ω] φ :=
  h.memLp.coeFn_toLp

/-- A representative of `partialCls` is the classical partial derivative almost everywhere. -/
@[simp] lemma coeFn_partialCls (h : IsTestFn Ω φ) (i : Fin d) :
    ⇑(h.partialCls i) =ᵐ[volume.restrict Ω] partialD i φ :=
  (h.memLp_partialD i).coeFn_toLp

/-- Constraint vector: orthogonality to it expresses one instance of the weak-gradient
relation `⟪U₀, [∂ᵢφ]⟫ + ⟪U_{i+1}, [φ]⟫ = 0` (coordinate `0` is the function, coordinate
`i.succ` the `i`-th weak partial). -/
def constraintVec (h : IsTestFn Ω φ) (i : Fin d) : H1amb Ω :=
  PiLp.single 2 0 (h.partialCls i) + PiLp.single 2 i.succ h.testCls

/-- Pairing a constraint vector against `U` extracts the weak-gradient relation. -/
lemma inner_constraintVec (h : IsTestFn Ω φ) (i : Fin d) (U : H1amb Ω) :
    ⟪h.constraintVec i, U⟫ = ⟪h.partialCls i, U 0⟫ + ⟪h.testCls, U i.succ⟫ := by
  rw [constraintVec, inner_add_left, inner_single_left, inner_single_left]

/-- A test function embedded as its graph `(φ, ∇φ)` in the ambient space: coordinate `0`
is the function, coordinate `i.succ` its `i`-th classical (= weak) partial. -/
def testGraph (h : IsTestFn Ω φ) : H1amb Ω :=
  WithLp.toLp 2 (Fin.cons h.testCls (fun i => h.partialCls i))

/-- Simp lemma: `testGraph h 0 = testCls h`. -/
@[simp] lemma testGraph_zero (h : IsTestFn Ω φ) : h.testGraph 0 = h.testCls := by
  rw [testGraph, PiLp.toLp_apply, Fin.cons_zero]

/-- Simp lemma: `testGraph h i.succ = partialCls h i`. -/
@[simp] lemma testGraph_succ (h : IsTestFn Ω φ) (i : Fin d) :
    h.testGraph i.succ = h.partialCls i := by
  rw [testGraph, PiLp.toLp_apply, Fin.cons_succ]

/-- The graph embedding is additive: `(φ + ψ)` graphs to the sum of the graphs. -/
lemma testGraph_add (h : IsTestFn Ω φ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h' : IsTestFn Ω ψ) :
    h.testGraph + h'.testGraph = (h.add h').testGraph := by
  apply PiLp.ext
  intro j
  rw [PiLp.add_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [testGraph_zero, testCls]
    rw [← MemLp.toLp_add]
  · simp only [testGraph_succ, partialCls]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (partialD_add (h.1.differentiable (by simp)) (h'.1.differentiable (by simp)) i).symm)

/-- The graph embedding commutes with scalar multiplication. -/
lemma testGraph_const_smul (h : IsTestFn Ω φ) (c : ℝ) :
    c • h.testGraph = (h.const_smul c).testGraph := by
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [testGraph_zero, testCls]
    rw [← MemLp.toLp_const_smul]
  · simp only [testGraph_succ, partialCls]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (partialD_const_smul (h.1.differentiable (by simp)) c i).symm)

/-- The graph of the zero function is the zero vector. -/
lemma testGraph_zero_fn : (IsTestFn.zero (Ω := Ω)).testGraph = 0 := by
  apply PiLp.ext
  intro j
  rw [PiLp.zero_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [testGraph_zero, testCls, MemLp.toLp_zero]
  · simp only [testGraph_succ, partialCls]
    rw [MemLp.toLp_congr (IsTestFn.zero.memLp_partialD i) MemLp.zero
        (Filter.EventuallyEq.of_eq (partialD_zero i)), MemLp.toLp_zero]

/-- A test function of an open set is a Mathlib test function `𝓓(Ω, ℝ)`. -/
def toTestFunction {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (h : IsTestFn Ω φ) : 𝓓((⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  ⟨φ, h.contDiff, h.hasCompactSupport, h.tsupport_subset⟩

/-- The function of `toTestFunction` is the test function itself. -/
@[simp] lemma coe_toTestFunction {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (h : IsTestFn Ω φ) : ⇑(h.toTestFunction hΩ) = φ := rfl

end IsTestFn

/-- For an open set, `IsTestFn` is the predicate of being (the function of) a Mathlib test
function `𝓓(Ω, ℝ)`. -/
lemma isTestFn_iff_testFunction {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTestFn Ω φ ↔ ∃ ψ : 𝓓((⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ⇑ψ = φ :=
  ⟨fun h => ⟨h.toTestFunction hΩ, rfl⟩, by
    rintro ⟨ψ, rfl⟩
    exact ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩⟩

/-- The real `L²(Ω)` inner product of two `MemLp.toLp` classes is the integral of the
product over `Ω`. -/
lemma inner_toLp_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in Ω, f x * g x := by
  rw [L2.real_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a ha hb
  rw [ha, hb]

/-! ### Weak-gradient graph space `W^{1,2}(Ω)` -/

/-- The set of all constraint vectors over `Ω`. -/
def constraintSet (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (H1amb Ω) :=
  { w | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : IsTestFn Ω φ) (i : Fin d),
      w = h.constraintVec i }

/-- `W^{1,2}(Ω)`: functions paired with their weak `L²` gradient, realised as the
orthogonal complement of the constraint vectors inside the ambient Hilbert space. As an
orthogonal complement it is automatically a closed, complete, real Hilbert space. -/
def W12 (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1amb Ω) :=
  (Submodule.span ℝ (constraintSet Ω))ᗮ

/-- `W^{1,2}(Ω)` is complete, being an orthogonal complement in a Hilbert space. -/
instance instCompleteSpaceW12 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (W12 Ω) :=
  inferInstanceAs (CompleteSpace (Submodule.span ℝ (constraintSet Ω))ᗮ)

namespace W12

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The function component of an element of `W^{1,2}(Ω)`. -/
def fn (U : W12 Ω) : L2D Ω := H1amb.fn (U : H1amb Ω)

/-- The `i`-th weak partial derivative of an element of `W^{1,2}(Ω)`. -/
def grad (U : W12 Ω) (i : Fin d) : L2D Ω := H1amb.grad (U : H1amb Ω) i

/-- The function component is coordinate `0`. -/
lemma fn_def (U : W12 Ω) : fn U = (U : H1amb Ω) 0 := rfl

/-- The `i`-th weak partial derivative is coordinate `i.succ`. -/
lemma grad_def (U : W12 Ω) (i : Fin d) : grad U i = (U : H1amb Ω) i.succ := rfl

/-- The `W^{1,2}` norm splits into the function part and the gradient part. -/
lemma norm_sq_eq (U : W12 Ω) : ‖U‖ ^ 2 = ‖fn U‖ ^ 2 + ∑ i, ‖grad U i‖ ^ 2 :=
  H1amb.norm_sq_eq (U : H1amb Ω)

end W12

/-- Membership in `W^{1,2}(Ω)` is exactly the weak-gradient relation tested against every
test function: `⟪U₀, [∂ᵢφ]⟫ + ⟪U_{i+1}, [φ]⟫ = 0`. This is what makes an element of `W12`
a function (`U 0`) together with its weak `L²` gradient (`U ∘ Fin.succ`). -/
lemma mem_W12_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (U : H1amb Ω) :
    U ∈ W12 Ω ↔ ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : IsTestFn Ω φ) (i : Fin d),
      ⟪h.partialCls i, U 0⟫ + ⟪h.testCls, U i.succ⟫ = 0 := by
  rw [W12, Submodule.mem_orthogonal]
  constructor
  · intro hU φ h i
    have hmem := hU (h.constraintVec i) (Submodule.subset_span ⟨φ, h, i, rfl⟩)
    rwa [h.inner_constraintVec] at hmem
  · intro hU u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨φ, h, i, rfl⟩ := hx
        rw [h.inner_constraintVec]; exact hU φ h i
    | zero => simp
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ih => rw [inner_smul_left]; simp [ih]

/-! ### H₀¹(Ω) as the closure of the test functions -/

/-- The set of test-function graphs over `Ω`. -/
def testGraphSet (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (H1amb Ω) :=
  { U | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : IsTestFn Ω φ), U = h.testGraph }

/-- The test-function graphs already form a submodule: smooth compactly supported
functions are closed under sums and scalar multiples, and the graph embedding is linear.
This identifies `Submodule.span ℝ (testGraphSet Ω)` with `testGraphSet Ω` itself. -/
def testGraphSubmodule (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1amb Ω) where
  carrier := testGraphSet Ω
  add_mem' := by
    rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, h', rfl⟩
    exact ⟨φ + ψ, h.add h', h.testGraph_add h'⟩
  zero_mem' := ⟨0, IsTestFn.zero, IsTestFn.testGraph_zero_fn.symm⟩
  smul_mem' := by
    rintro c _ ⟨φ, h, rfl⟩
    exact ⟨c • φ, h.const_smul c, h.testGraph_const_smul c⟩

/-- The span of the test-function graphs equals the test-function graphs. -/
lemma span_testGraphSet (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule.span ℝ (testGraphSet Ω) = testGraphSubmodule Ω :=
  Submodule.span_eq (testGraphSubmodule Ω)

/-- `H₀¹(Ω) = W₀^{1,2}(Ω)`: the closure of the smooth compactly supported functions
inside the ambient `H¹` space. As a topological closure it is automatically a closed,
complete, real Hilbert space. -/
def H01 (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (H1amb Ω) :=
  (Submodule.span ℝ (testGraphSet Ω)).topologicalClosure

/-- `H₀¹(Ω)` is complete, being a topological closure in a Hilbert space. -/
instance instCompleteSpaceH01 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (H01 Ω) :=
  inferInstanceAs (CompleteSpace (Submodule.span ℝ (testGraphSet Ω)).topologicalClosure)

/-- `H₀¹(Ω)` is the closure of the set of test-function graphs. -/
lemma coe_H01 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (H01 Ω : Set (H1amb Ω)) = closure (testGraphSet Ω) := by
  rw [H01, Submodule.topologicalClosure_coe, span_testGraphSet]
  rfl

/-- A closed set containing every test-function graph contains `H₀¹(Ω)`. -/
lemma H01_subset_of_isClosed {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (H1amb Ω)}
    (hS : IsClosed S) (h : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsTestFn Ω φ),
      hφ.testGraph ∈ S) :
    (H01 Ω : Set (H1amb Ω)) ⊆ S := by
  rw [coe_H01]
  exact closure_minimal (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ) hS

/-- A closed submodule containing every test-function graph contains `H₀¹(Ω)`. -/
lemma H01_le_of_isClosed {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Submodule ℝ (H1amb Ω)}
    (hS : IsClosed (S : Set (H1amb Ω)))
    (h : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsTestFn Ω φ), hφ.testGraph ∈ S) :
    H01 Ω ≤ S :=
  H01_subset_of_isClosed hS h

namespace H01

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The function component of an element of `H₀¹(Ω)`. -/
def fn (U : H01 Ω) : L2D Ω := H1amb.fn (U : H1amb Ω)

/-- The `i`-th weak partial derivative of an element of `H₀¹(Ω)`. -/
def grad (U : H01 Ω) (i : Fin d) : L2D Ω := H1amb.grad (U : H1amb Ω) i

/-- The function component is coordinate `0`. -/
lemma fn_def (U : H01 Ω) : fn U = (U : H1amb Ω) 0 := rfl

/-- The `i`-th weak partial derivative is coordinate `i.succ`. -/
lemma grad_def (U : H01 Ω) (i : Fin d) : grad U i = (U : H1amb Ω) i.succ := rfl

/-- The `H₀¹` norm splits into the function part and the gradient part. -/
lemma norm_sq_eq (U : H01 Ω) : ‖U‖ ^ 2 = ‖fn U‖ ^ 2 + ∑ i, ‖grad U i‖ ^ 2 :=
  H1amb.norm_sq_eq (U : H1amb Ω)

end H01

/-- Integrability of a product where one factor is a continuous compactly supported map. -/
private lemma integrable_mul_of_compactSupport
    {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hws : HasCompactSupport w) :
    Integrable (fun x => u x * w x) volume :=
  (hu.mul hw).integrable_of_hasCompactSupport (hws.mul_left)

/-- **Classical gradient of a test function as a weak gradient.** Hence every test
function's graph lies in `W^{1,2}(Ω)`. This is the integration-by-parts step (no boundary
term, by compact support). -/
lemma testGraph_mem_W12 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsTestFn Ω φ) :
    h.testGraph ∈ W12 Ω := by
  rw [mem_W12_iff]
  intro ψ g i
  simp only [IsTestFn.testGraph_zero, IsTestFn.testGraph_succ,
    IsTestFn.partialCls, IsTestFn.testCls]
  rw [inner_toLp_eq, inner_toLp_eq]
  -- Pass from `∫ … in Ω` to `∫ … ` over the whole space (both integrands vanish off `Ω`).
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (h.2.2 hc)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (g.2.2 hc)), zero_mul])]
  -- Integration by parts: `∫ ψ · ∂ᵢφ = - ∫ ∂ᵢψ · φ`, so the two terms cancel.
  simp only [partialD]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (integrable_mul_of_compactSupport (g.continuous_partialD i) h.continuous h.2.1)
        (integrable_mul_of_compactSupport g.continuous (h.continuous_partialD i)
          (h.hasCompactSupport_partialD i))
        (integrable_mul_of_compactSupport g.continuous h.continuous h.2.1)
        (fun x _ => (g.1.differentiable (by simp)).differentiableAt)
        (fun x _ => (h.1.differentiable (by simp)).differentiableAt)]
  rw [add_neg_cancel]

/-- `H₀¹(Ω) ⊆ W^{1,2}(Ω)`: every element of `H₀¹` is a function with a weak `L²` gradient.

Public because it is the bridge between the two solution spaces the library uses. The
interior regularity chain quantifies over `H01 Ω`, while Evans §6.3.1 Theorem 1 and
Fernández-Real and Ros-Oton both state the interior theory over the ambient Sobolev space,
so a generalisation of that chain runs through `W12 Ω` and needs this inclusion from outside
this file. -/
lemma H01_le_W12 (Ω : Set (EuclideanSpace ℝ (Fin d))) : H01 Ω ≤ W12 Ω := by
  apply Submodule.topologicalClosure_minimal
  · rw [Submodule.span_le]
    rintro U ⟨φ, h, rfl⟩
    exact testGraph_mem_W12 h
  · exact (Submodule.span ℝ (constraintSet Ω)).isClosed_orthogonal

end EllipticPdes.Sobolev
end

section
/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/



/-!
# Classical weak maximum principle

The weak maximum principle for a `C²` subsolution of a non-divergence-form elliptic equation
on a bounded open set: the maximum over the closure is attained on the boundary.

The results are stated on a finite-dimensional real inner product space `E` for the operator
`L u = -tr (A D²u) + D u (b) + c u` defined below, with `A x` a
symmetric uniformly elliptic endomorphism field and `b` bounded along a unit vector `e`. At an
interior maximum of a `C²` function the gradient vanishes and the Hessian is negative
semidefinite, so the principal part is nonnegative there; a strict subsolution therefore has no
interior maximum. The general case perturbs by `ε exp(λ ⟪e, x⟫)`, a strict subsolution for `λ`
large, and lets `ε` tend to zero. The Euclidean statements with a coefficient matrix and the
operator `nondivOp` follow from the general ones through the dictionary at the end of the file.

The coefficients are asked to be symmetric, uniformly elliptic and, for the transport term,
bounded on the set; the sources also ask for continuity, which the proof does not use.

## Main declarations

* `IsLocalMax.fderiv_fderiv_nonpos`: the Hessian is negative semidefinite at a local maximum.
* `EllipticPdes.Classical.traceHessian`: `tr (A D²u(x))`, the contraction of the Hessian against an
  endomorphism, defined through the canonical tensor and independent of any basis;
  `traceHessian_nonpos` is the trace inequality.
* `EllipticPdes.Classical.nondivOperator`: the operator `L`, with its linearity lemmas.
* `EllipticPdes.Classical.IsUniformlyElliptic`: the symmetric uniformly elliptic coefficient.
* `EllipticPdes.Classical.expInner`: the perturbation `exp (λ ⟪e, x⟫)` and its image under `L`.
* `EllipticPdes.Classical.weak_maximum_principle`: the weak maximum principle for a
  subsolution with no zeroth-order term.
* `EllipticPdes.Classical.weak_minimum_principle`: the same for a supersolution.
* `EllipticPdes.Classical.weak_maximum_principle_of_nonneg`: the weak maximum principle with
  nonnegative zeroth-order coefficient, through the positive part on the boundary.
* `EllipticPdes.Classical.comparison_principle`, `dirichlet_unique`: the corollaries.
* `EllipticPdes.Classical.nondivOp`: the Euclidean operator with a coefficient matrix, and
  the Euclidean forms of the principles above.

## References

L. C. Evans, *Partial Differential Equations* (2nd ed.), §6.4.1 Theorem 1 (p. 344) and
Theorem 2 (p. 346);
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
§3.1 Theorem 3.1 (p. 32) and Corollary 3.2 (p. 33).
-/


open Set Filter Topology InnerProductSpace Metric TensorProduct
open scoped RealInnerProductSpace

noncomputable section

/-- **One-dimensional second-order test.** A function with a continuous second derivative
near `0` and a local maximum at `0` has nonpositive second derivative at `0`. -/
theorem IsLocalMax.deriv2_nonpos {φ φ' φ'' : ℝ → ℝ} (hmax : IsLocalMax φ 0)
    (h1 : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t) (h2 : ∀ᶠ t in 𝓝 0, HasDerivAt φ' (φ'' t) t)
    (hc : ContinuousAt φ'' 0) : φ'' 0 ≤ 0 := by
  by_contra hpos
  have h0 : φ' 0 = 0 := hmax.hasDerivAt_eq_zero h1.self_of_nhds
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp
    (h1.and (h2.and (hc.eventually (lt_mem_nhds (lt_of_not_ge hpos)))))
  have hmem : ∀ t ∈ Ioo (-ε) ε, dist t 0 < ε := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hmono : StrictMonoOn φ' (Ioo (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => ?_) fun t ht => ?_
    · exact (hall (hmem t ht)).2.1.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      rw [(hall (hmem t ht)).2.1.deriv]
      exact (hall (hmem t ht)).2.2
  have hpos' : ∀ t ∈ Ioo 0 ε, 0 < φ' t := fun t ht => by
    simpa [h0] using hmono ⟨by linarith, hε⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
  have hφmono : StrictMonoOn φ (Ico 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t ht => ?_) fun t ht => ?_
    · exact (hall (hmem t ⟨by linarith [ht.1], ht.2⟩)).1.continuousAt.continuousWithinAt
    · rw [interior_Ico] at ht
      rw [(hall (hmem t ⟨by linarith [ht.1], ht.2⟩)).1.deriv]
      exact hpos' t ht
  obtain ⟨η, hη, hmax'⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨t, ht0, htε, htη⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < η :=
    ⟨(ε ⊓ η) / 2, by positivity, by linarith [inf_le_left (a := ε) (b := η)],
      by linarith [inf_le_right (a := ε) (b := η)]⟩
  have hlt := hφmono ⟨le_rfl, hε⟩ ⟨ht0.le, htε⟩ ht0
  have hle := hmax' (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htη)
  linarith

section Line
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line `s ↦ x₀ + s ξ` has velocity `ξ`. -/
theorem hasDerivAt_add_smul (x₀ ξ : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x₀ + s • ξ) ξ t := by
  simpa using ((hasDerivAt_id t).smul_const ξ).const_add x₀

/-- The derivative of a differentiable function along a line. -/
theorem HasDerivAt.comp_line {u : E → ℝ} {x₀ ξ : E} {t : ℝ}
    (hu : DifferentiableAt ℝ u (x₀ + t • ξ)) :
    HasDerivAt (fun s => u (x₀ + s • ξ)) (fderiv ℝ u (x₀ + t • ξ) ξ) t :=
  hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul x₀ ξ t)

/-- **Hessian at a local maximum.** A function `C²` at a local maximum `x₀` has
`D²u(x₀)(ξ, ξ) ≤ 0` for every direction `ξ`. -/
theorem IsLocalMax.fderiv_fderiv_nonpos {u : E → ℝ} {x₀ : E} (hmax : IsLocalMax u x₀)
    (hu : ContDiffAt ℝ 2 u x₀) (ξ : E) : fderiv ℝ (fderiv ℝ u) x₀ ξ ξ ≤ 0 := by
  have hline : Continuous fun s : ℝ => x₀ + s • ξ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : Tendsto (fun s : ℝ => x₀ + s • ξ) (𝓝 0) (𝓝 x₀) := by
    simpa using hline.tendsto 0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x₀ + s • ξ) :=
    hline0.eventually (hu.eventually (by decide))
  have hd2 : ∀ y, ContDiffAt ℝ 2 u y → DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy =>
    (hy.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  refine IsLocalMax.deriv2_nonpos (φ := fun s => u (x₀ + s • ξ))
    (φ' := fun s => fderiv ℝ u (x₀ + s • ξ) ξ)
    (φ'' := fun s => fderiv ℝ (fderiv ℝ u) (x₀ + s • ξ) ξ ξ) ?_ ?_ ?_ ?_ |>.trans_eq' (by simp)
  · have hm0 : IsLocalMax u ((fun s : ℝ => x₀ + s • ξ) 0) := by simpa using hmax
    exact hm0.comp_continuous (g := fun s : ℝ => x₀ + s • ξ) (b := 0) hline.continuousAt
  · filter_upwards [hev] with s hs
    exact HasDerivAt.comp_line (hs.differentiableAt (by simp))
  · filter_upwards [hev] with s hs
    have h := ((hd2 _ hs).hasFDerivAt.clm_apply
      (hasFDerivAt_const ξ (x₀ + s • ξ))).comp_hasDerivAt s (hasDerivAt_add_smul x₀ ξ s)
    exact h.congr_deriv (by simp)
  · have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x₀ :=
      ((hu.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
    exact ((hcont.comp_of_eq hline.continuousAt (by simp)).clm_apply continuousAt_const).clm_apply
      continuousAt_const

end Line

namespace EllipticPdes.Classical

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The contraction `tr (A D²u(x))` of the Hessian of `u` at `x` against an endomorphism `A`,
that is `∑ᵢ D²u(x)(A vᵢ, vᵢ)` for any orthonormal basis `v`
(`traceHessian_eq_sum`). It is the second-order part of a non-divergence-form operator, and
`traceHessian 1 u` is the Laplacian. -/
noncomputable def traceHessian (A : E →L[ℝ] E) (u : E → ℝ) (x : E) : ℝ :=
  tensorIteratedFDerivTwo ℝ u x
    (TensorProduct.map A.toLinearMap LinearMap.id (canonicalCovariantTensor E))

/-- `tr (A D²u(x))` is `∑ᵢ D²u(x)(A vᵢ, vᵢ)` for every orthonormal basis `v`. -/
theorem traceHessian_eq_sum {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (u : E → ℝ) (x : E) :
    traceHessian A u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (A (v i)) (v i) := by
  simp [traceHessian, canonicalCovariantTensor_eq_sum E v,
    tensorIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_two_apply, map_sum]

/-- `tr (A D²u(x))` in terms of the iterated derivative. -/
theorem traceHessian_eq_sum_iteratedFDeriv {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (u : E → ℝ) (x : E) :
    traceHessian A u x = ∑ i, iteratedFDeriv ℝ 2 u x ![A (v i), v i] := by
  simp [traceHessian, canonicalCovariantTensor_eq_sum E v,
    tensorIteratedFDerivTwo_eq_iteratedFDeriv,
    map_sum]

/-- `tr (A D²u)` is linear in `u` at a point where both functions are `C²`. -/
theorem traceHessian_add_smul (A : E →L[ℝ] E) {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (ε : ℝ) :
    traceHessian A (fun y => u y + ε * v y) x = traceHessian A u x + ε * traceHessian A v x := by
  have h : iteratedFDeriv ℝ 2 (fun y => u y + ε * v y) x
      = iteratedFDeriv ℝ 2 u x + ε • iteratedFDeriv ℝ 2 v x := by
    rw [← iteratedFDeriv_const_smul_apply' (a := ε) hv]
    exact iteratedFDeriv_add_apply hu (hv.const_smul ε)
  simp only [traceHessian_eq_sum_iteratedFDeriv (stdOrthonormalBasis ℝ E), h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp

/-- `tr (A D²u)` vanishes on constants. -/
theorem traceHessian_const (A : E →L[ℝ] E) (K : ℝ) (x : E) :
    traceHessian A (fun _ => K) x = 0 := by
  simp [traceHessian_eq_sum_iteratedFDeriv (stdOrthonormalBasis ℝ E),
    iteratedFDeriv_const_of_ne two_ne_zero]

/-- **Trace inequality.** For a symmetric positive semidefinite `A` and a function whose Hessian
at `x` is negative semidefinite, `tr (A D²u(x)) ≤ 0`. In an eigenbasis of `A` the sum is
`∑ μᵢ D²u(x)(wᵢ, wᵢ)` with `μᵢ ≥ 0`. -/
theorem traceHessian_nonpos {A : E →L[ℝ] E} (hsymm : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ ξ, 0 ≤ ⟪A ξ, ξ⟫) {u : E → ℝ} {x : E}
    (h : ∀ ξ, fderiv ℝ (fderiv ℝ u) x ξ ξ ≤ 0) : traceHessian A u x ≤ 0 := by
  rw [traceHessian_eq_sum (hsymm.eigenvectorBasis rfl)]
  refine Finset.sum_nonpos fun i _ => ?_
  set w := hsymm.eigenvectorBasis rfl i
  have hAw : A w = (hsymm.eigenvalues rfl i) • w := hsymm.apply_eigenvectorBasis rfl i
  have hμ : 0 ≤ hsymm.eigenvalues rfl i := by
    have := hpsd w
    rw [hAw, real_inner_smul_left, real_inner_self_eq_norm_sq,
      (hsymm.eigenvectorBasis rfl).norm_eq_one i] at this
    simpa using this
  rw [hAw, map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hμ (h w)

/-- `tr (A D²u)` is nonpositive at a local maximum of a `C²` function, for `A` symmetric and
positive semidefinite. -/
theorem traceHessian_nonpos_of_isLocalMax {A : E →L[ℝ] E} (hsymm : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ ξ, 0 ≤ ⟪A ξ, ξ⟫) {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hmax : IsLocalMax u x) : traceHessian A u x ≤ 0 :=
  traceHessian_nonpos hsymm hpsd (hmax.fderiv_fderiv_nonpos hu)

/-- **Non-divergence-form operator** `L u = -tr (A D²u) + D u (b) + c u`. -/
noncomputable def nondivOperator (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) (u : E → ℝ)
    (x : E) : ℝ :=
  -traceHessian (A x) u x + fderiv ℝ u x (b x) + c x * u x

/-- **Operator at an interior local maximum.** The gradient vanishes and the Hessian
contraction is nonpositive, so `L u ≥ c u` there. -/
theorem le_nondivOperator_of_isLocalMax {A : E → E →L[ℝ] E} {b : E → E} {c : E → ℝ} {x : E}
    (hsymm : (A x : E →ₗ[ℝ] E).IsSymmetric) (hpsd : ∀ ξ, 0 ≤ ⟪A x ξ, ξ⟫) {u : E → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) : c x * u x ≤ nondivOperator A b c u x := by
  have := traceHessian_nonpos_of_isLocalMax hsymm hpsd hu hmax
  rw [nondivOperator, hmax.fderiv_eq_zero]
  simp only [zero_apply, add_zero]
  linarith

/-- **Linearity of the operator** at a point where both functions are `C²`. -/
theorem nondivOperator_add_smul (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (ε : ℝ) :
    nondivOperator A b c (fun y => u y + ε * v y) x
      = nondivOperator A b c u x + ε * nondivOperator A b c v x := by
  have h1 := hu.differentiableAt (by simp)
  have h2 := hv.differentiableAt (by simp)
  simp only [nondivOperator, traceHessian_add_smul _ hu hv, fderiv_fun_add h1 (h2.const_mul ε),
    fderiv_const_mul h2 ε, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- The operator on a constant. -/
theorem nondivOperator_const (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) (K : ℝ) (x : E) :
    nondivOperator A b c (fun _ => K) x = c x * K := by
  simp [nondivOperator, traceHessian_const]

/-- The operator on a function minus a constant. -/
theorem nondivOperator_sub_const (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (K : ℝ) :
    nondivOperator A b c (fun y => u y - K) x = nondivOperator A b c u x - c x * K := by
  have h := nondivOperator_add_smul A b c hu (contDiffAt_const (c := (1 : ℝ))) (-K) (x := x)
  simp only [nondivOperator_const, mul_one] at h
  have e : (fun y => u y - K) = fun y => u y + -K := by ext; ring
  rw [e, h]
  ring

/-- The operator on a negative. -/
theorem nondivOperator_neg (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    nondivOperator A b c (fun y => -u y) x = -nondivOperator A b c u x := by
  have h := nondivOperator_add_smul A b c (contDiffAt_const (c := (0 : ℝ))) hu (-1) (x := x)
  simp only [nondivOperator_const, mul_zero, zero_add, neg_mul, one_mul] at h
  simpa using h

/-- The operator on a difference. -/
theorem nondivOperator_sub (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    nondivOperator A b c (fun y => u y - v y) x
      = nondivOperator A b c u x - nondivOperator A b c v x := by
  have h := nondivOperator_add_smul A b c hu hv (-1)
  have e : (fun y => u y + (-1) * v y) = fun y => u y - v y := by ext; ring
  rw [e] at h
  rw [h]
  ring

/-- The operator at a point depends only on the germ of the function. -/
theorem nondivOperator_congr_of_eventuallyEq (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ)
    {u v : E → ℝ} {x : E} (h : u =ᶠ[𝓝 x] v) :
    nondivOperator A b c u x = nondivOperator A b c v x := by
  simp only [nondivOperator, traceHessian_eq_sum_iteratedFDeriv (stdOrthonormalBasis ℝ E),
    h.fderiv_eq, h.eq_of_nhds, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- Changing the zeroth-order coefficient changes the operator by the difference times the
function. -/
theorem nondivOperator_congr_zeroth (A : E → E →L[ℝ] E) (b : E → E) (c c' : E → ℝ) (u : E → ℝ)
    (x : E) : nondivOperator A b c' u x = nondivOperator A b c u x + (c' x - c x) * u x := by
  unfold nondivOperator
  ring


/-- The trace of `A` against a Hessian of rank one plus a multiple of the inner product:
if `D²u(x)(ξ, η) = α ⟪p, ξ⟫ ⟪q, η⟫ + β ⟪ξ, η⟫` then `tr (A D²u(x)) = α ⟪p, A q⟫ + β tr A`. -/
theorem traceHessian_eq_of_fderiv_fderiv {A : E →L[ℝ] E} {u : E → ℝ} {x : E} {α β : ℝ} {p q : E}
    (h : ∀ ξ η, fderiv ℝ (fderiv ℝ u) x ξ η = α * ⟪p, ξ⟫ * ⟪q, η⟫ + β * ⟪ξ, η⟫) :
    traceHessian A u x = α * ⟪p, A q⟫ + β * LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := by
  let v := stdOrthonormalBasis ℝ E
  have h1 : ⟪p, A q⟫ = ∑ i, ⟪p, A (v i)⟫ * ⟪q, v i⟫ := by
    conv_lhs => rw [← v.sum_repr' q]
    simp [map_sum, inner_sum, real_inner_smul_right, mul_comm, real_inner_comm]
  rw [traceHessian_eq_sum v, LinearMap.trace_eq_sum_inner _ v, h1, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, real_inner_comm (v i) (A (v i))]
  simp only [ContinuousLinearMap.coe_coe]
  ring

end Hessian

section Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `A` is a symmetric, uniformly elliptic coefficient on `U` with constant `θ`:
`θ ‖ξ‖² ≤ ⟪A x ξ, ξ⟫` for all `x ∈ U`. -/
structure IsUniformlyElliptic (A : E → E →L[ℝ] E) (U : Set E) (θ : ℝ) : Prop where
  /-- The ellipticity constant is positive. -/
  pos : 0 < θ
  /-- The coefficient is symmetric. -/
  symm : ∀ x ∈ U, (A x : E →ₗ[ℝ] E).IsSymmetric
  /-- The quadratic form is bounded below by `θ ‖ξ‖²`. -/
  coercive : ∀ x ∈ U, ∀ ξ, θ * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫

namespace IsUniformlyElliptic

variable {A : E → E →L[ℝ] E} {U V : Set E} {θ : ℝ}

/-- A uniformly elliptic coefficient has a nonnegative quadratic form. -/
theorem psd (h : IsUniformlyElliptic A U θ) {x : E} (hx : x ∈ U) (ξ : E) : 0 ≤ ⟪A x ξ, ξ⟫ :=
  (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.coercive x hx ξ)

/-- Uniform ellipticity restricts to a subset. -/
theorem mono (h : IsUniformlyElliptic A U θ) (hVU : V ⊆ U) : IsUniformlyElliptic A V θ :=
  ⟨h.pos, fun x hx => h.symm x (hVU hx), fun x hx => h.coercive x (hVU hx)⟩

/-- At a unit vector `e` the coefficient is at least `θ`. -/
theorem le_inner_self (h : IsUniformlyElliptic A U θ) {x : E} (hx : x ∈ U) {e : E}
    (he : ‖e‖ = 1) : θ ≤ ⟪A x e, e⟫ := by
  simpa [he] using h.coercive x hx e

end IsUniformlyElliptic

end Elliptic

section ExpInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The perturbation `x ↦ exp (λ ⟪e, x⟫)`. -/
def expInner (lam : ℝ) (e x : E) : ℝ := Real.exp (lam * ⟪e, x⟫)

/-- The perturbation is positive. -/
theorem expInner_pos (lam : ℝ) (e x : E) : 0 < expInner lam e x := Real.exp_pos _

/-- The perturbation is smooth. -/
theorem contDiff_expInner (lam : ℝ) (e : E) {n : WithTop ℕ∞} : ContDiff ℝ n (expInner lam e) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))

/-- The derivative of the perturbation. -/
theorem hasFDerivAt_expInner (lam : ℝ) (e x : E) :
    HasFDerivAt (expInner lam e) (expInner lam e x • (lam • innerSL ℝ e)) x := by
  have h1 : HasFDerivAt (fun y : E => lam * ⟪e, y⟫) (lam • innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt.const_mul lam
  exact (Real.hasDerivAt_exp (lam * ⟪e, x⟫)).comp_hasFDerivAt x h1

/-- The derivative of the perturbation on a vector. -/
theorem fderiv_expInner_apply (lam : ℝ) (e x ξ : E) :
    fderiv ℝ (expInner lam e) x ξ = lam * expInner lam e x * ⟪e, ξ⟫ := by
  simp [(hasFDerivAt_expInner lam e x).fderiv]
  ring

/-- The second derivative of the perturbation. -/
theorem fderiv_fderiv_expInner_apply (lam : ℝ) (e x ξ η : E) :
    fderiv ℝ (fderiv ℝ (expInner lam e)) x ξ η = lam ^ 2 * expInner lam e x * ⟪e, ξ⟫ * ⟪e, η⟫ := by
  have hf : fderiv ℝ (expInner lam e) = fun y => expInner lam e y • (lam • innerSL ℝ e) :=
    funext fun y => (hasFDerivAt_expInner lam e y).fderiv
  rw [hf, ((hasFDerivAt_expInner lam e x).smul_const (lam • innerSL ℝ e)).fderiv]
  simp
  ring

variable [FiniteDimensional ℝ E]

/-- **Operator on the perturbation.** -/
theorem nondivOperator_expInner (A : E → E →L[ℝ] E) (b : E → E) (c : E → ℝ) (lam : ℝ) (e x : E) :
    nondivOperator A b c (expInner lam e) x
      = (-(lam ^ 2 * ⟪e, A x e⟫) + lam * ⟪e, b x⟫ + c x) * expInner lam e x := by
  rw [nondivOperator, traceHessian_eq_of_fderiv_fderiv (α := lam ^ 2 * expInner lam e x) (β := 0)
    (p := e) (q := e) fun ξ η => by simp [fderiv_fderiv_expInner_apply]]
  simp [fderiv_expInner_apply]
  ring

end ExpInner


end EllipticPdes.Classical

section Topology

/-- A bounded nonempty set in a nontrivial real normed space has nonempty frontier. -/
theorem Bornology.IsBounded.frontier_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {U : Set E} (hb : Bornology.IsBounded U) (hne : U.Nonempty) :
    (frontier U).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Ne, frontier_eq_empty_iff]
  rintro (h | h)
  · exact hne.ne_empty h
  · exact NormedSpace.unbounded_univ ℝ E (h ▸ hb)

/-- A function continuous on the compact closure of a nonempty open set and with no local
maximum in the set attains its maximum over the closure on the frontier. -/
theorem IsOpen.exists_mem_frontier_isMaxOn_of_not_isLocalMax {X : Type*} [TopologicalSpace X]
    {U : Set X} {w : X → ℝ} (hU : IsOpen U) (hcl : IsCompact (closure U)) (hne : U.Nonempty)
    (hw : ContinuousOn w (closure U)) (hno : ∀ z ∈ U, ¬ IsLocalMax w z) :
    ∃ z ∈ frontier U, ∀ x ∈ closure U, w x ≤ w z := by
  obtain ⟨z, hz, hmax⟩ := hcl.exists_isMaxOn (hne.mono subset_closure) hw
  refine ⟨z, ?_, fun x hx => hmax hx⟩
  rw [hU.frontier_eq]
  exact ⟨hz, fun hzU => hno z hzU (hmax.isLocalMax (mem_of_superset (hU.mem_nhds hzU)
    subset_closure))⟩

end Topology

section MatrixTrace

open Matrix

/-- **Trace inequality.** For `A` positive semidefinite and `-H` positive semidefinite,
`∑ᵢⱼ Aᵢⱼ Hᵢⱼ ≤ 0`. Through the spectral theorem `A = U D U*`, the sum is the trace of `A H`,
which is the trace of `D (U* H U)`, a sum of nonnegative eigenvalues times the nonpositive
diagonal entries of `U* H U`. -/
theorem Matrix.PosSemidef.sum_mul_le_zero {n : Type*} [Fintype n]
    {A H : Matrix n n ℝ} (hA : A.PosSemidef) (hH : (-H).PosSemidef) :
    ∑ i, ∑ j, A i j * H i j ≤ 0 := by
  classical
  have hHs : ∀ i j, H i j = H j i := fun i j => by
    have := congrFun (congrFun hH.1 i) j
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_apply, Matrix.neg_apply] at this
    linarith
  have htr : ∑ i, ∑ j, A i j * H i j = trace (A * H) := by
    simp only [trace, diag_apply, mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hHs i j]
  set U : Matrix n n ℝ := (hA.1.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : A = U * diagonal hA.1.eigenvalues * star U := by
    have := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [RCLike.ofReal_real_eq_id, U] using this
  have hconj : (star U * (-H) * U).PosSemidef := by
    have := hH.conjTranspose_mul_mul_same U
    rwa [← star_eq_conjTranspose] at this
  have hdiag : ∀ k, (star U * H * U) k k ≤ 0 := fun k => by
    have h1 := hconj.diag_nonneg (i := k)
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply] at h1
    linarith
  rw [htr, show trace (A * H) = trace (diagonal hA.1.eigenvalues * (star U * H * U)) by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]]
  simp only [trace, diag_apply, diagonal_mul]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hA.eigenvalues_nonneg k)
    (hdiag k)

end MatrixTrace

namespace EllipticPdes.Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : E → E →L[ℝ] E} {b : E → E} {c : E → ℝ} {U : Set E} {θ B : ℝ}

namespace nondivOperator

/-- **The perturbation is a strict subsolution.** On a set where `A` is uniformly elliptic with
constant `θ` and `⟪b, e⟫ ≤ B` for a unit vector `e`, the function `exp (λ ⟪e, x⟫)` with
`λ = (B + 1) / θ` has `L v < 0` in the absence of a zeroth-order term. -/
theorem expInner_neg (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hB : 0 ≤ B) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) {z : E} (hz : z ∈ U) :
    nondivOperator A b (fun _ => 0) (expInner ((B + 1) / θ) e) z < 0 := by
  rw [nondivOperator_expInner]
  have hθ := hA.pos
  have hlam : (B + 1) / θ * θ = B + 1 := div_mul_cancel₀ _ hθ.ne'
  have hlam0 : 0 < (B + 1) / θ := by positivity
  have h1 : θ ≤ ⟪e, A z e⟫ := by simpa [real_inner_comm] using hA.le_inner_self hz he
  have h2 : ⟪e, b z⟫ ≤ B := by simpa [real_inner_comm] using hb z hz
  refine mul_neg_of_neg_of_pos ?_ (expInner_pos _ _ _)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ((B + 1) / θ)),
    mul_le_mul_of_nonneg_left h2 hlam0.le]

/-- **Weak maximum principle** (Evans §6.4.1 Theorem 1(i), Gilbarg and Trudinger Theorem 3.1). Let
`U` be a bounded open nonempty subset of a finite-dimensional real
inner product space, `L` a non-divergence-form operator with symmetric uniformly elliptic
coefficient, no zeroth-order term and transport `b` with `⟪b, e⟫ ≤ B` along a unit vector `e`, and
`u` a function `C²` on `U` and continuous on its closure with `L u ≤ 0` on `U`. Then the maximum
of `u` over the closure is attained on the boundary. -/
theorem weak_maximum_principle (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hsub : ∀ x ∈ U, nondivOperator A b (fun _ => 0) u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y := by
  have hcl := hUb.isCompact_closure
  set v := expInner ((max B 0 + 1) / θ) e with hv
  have hvd : ContDiff ℝ 2 v := contDiff_expInner _ _
  have hvc : Continuous v := hvd.continuous
  have hbB : ∀ x ∈ U, ⟪b x, e⟫ ≤ max B 0 := fun x hx => (hb x hx).trans (le_max_left _ _)
  -- for `ε > 0` the maximum of `u + ε v` over the closure lies on the frontier
  have key : ∀ ε > 0, ∃ z ∈ frontier U, ∀ x ∈ closure U, u x + ε * v x ≤ u z + ε * v z :=
    fun ε hε => hU.exists_mem_frontier_isMaxOn_of_not_isLocalMax hcl hUne
      (huc.add (continuousOn_const.mul hvc.continuousOn)) fun z hzU hloc => by
        have hu2 := hu.contDiffAt (hU.mem_nhds hzU)
        have hv2 : ContDiffAt ℝ 2 v z := hvd.contDiffAt
        have h1 := le_nondivOperator_of_isLocalMax (c := fun _ => (0 : ℝ)) (b := b)
          (hA.symm z hzU) (hA.psd hzU) (hu2.add (contDiffAt_const.mul hv2)) hloc
        rw [nondivOperator_add_smul A b _ hu2 hv2] at h1
        have h2 := expInner_neg hA he (le_max_right B 0) hbB hzU
        linarith [hsub z hzU, mul_neg_of_pos_of_neg hε h2]
  have hfr : IsCompact (frontier U) :=
    hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨z₁, hz₁, -⟩ := key 1 one_pos
  obtain ⟨y, hyfr, hymax⟩ := hfr.exists_isMaxOn ⟨z₁, hz₁⟩ (huc.mono frontier_subset_closure)
  refine ⟨y, hyfr, fun x hx => ?_⟩
  obtain ⟨z₀, -, hz₀⟩ := hcl.exists_isMaxOn ⟨x, hx⟩ hvc.continuousOn
  have hM : 0 < v z₀ := expInner_pos _ _ _
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨z, hzfr, hz⟩ := key (η / v z₀) (div_pos hη hM)
  have h1 := hz x hx
  have h2 : u z ≤ u y := hymax hzfr
  have h3 : v z ≤ v z₀ := hz₀ (frontier_subset_closure hzfr)
  have h4 : η / v z₀ * v z ≤ η := by
    calc η / v z₀ * v z ≤ η / v z₀ * v z₀ := by gcongr
      _ = η := div_mul_cancel₀ _ hM.ne'
  have h5 : 0 < η / v z₀ * v x := mul_pos (div_pos hη hM) (expInner_pos _ _ _)
  linarith

/-- **Weak minimum principle for supersolutions** (Evans §6.4.1 Theorem 1(ii)): a supersolution
attains its minimum over the closure on the boundary. -/
theorem weak_minimum_principle (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hsup : ∀ x ∈ U, 0 ≤ nondivOperator A b (fun _ => 0) u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x := by
  have hneg : ∀ x ∈ U, nondivOperator A b (fun _ => 0) (fun y => -u y) x ≤ 0 := fun x hx => by
    rw [nondivOperator_neg A b _ (hu.contDiffAt (hU.mem_nhds hx))]
    linarith [hsup x hx]
  obtain ⟨y, hy, hmax⟩ := weak_maximum_principle hU hUb hUne hA he hb hu.neg huc.neg hneg
  exact ⟨y, hy, fun x hx => by linarith [hmax x hx]⟩

/-- **Weak maximum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(i), Gilbarg and Trudinger Corollary 3.2). With `c ≥ 0`, a
subsolution is bounded on the closure by the maximum of its positive part over the boundary. -/
theorem weak_maximum_principle_of_nonneg (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsub : ∀ x ∈ U, nondivOperator A b c u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0 := by
  have : Nontrivial E := ⟨⟨e, 0, fun h => by simp [h] at he⟩⟩
  have hfr : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hyfr, hymax⟩ := hfr.exists_isMaxOn (hUb.frontier_nonempty hUne)
    (huc.mono frontier_subset_closure)
  refine ⟨y, hyfr, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  set K := max (u y) 0 with hK
  set V := U ∩ {z | K < u z} with hV
  have hVo : IsOpen V := hu.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hVU : V ⊆ U := inter_subset_left
  have hxV : x ∈ closure V := by
    have hev : ∀ᶠ z in 𝓝[U] x, K < u z :=
      ((huc x hx).mono subset_closure).eventually (lt_mem_nhds hlt)
    rw [mem_closure_iff_nhdsWithin_neBot, hV, nhdsWithin_inter_of_mem' hev]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨y', hy'fr, hy'max⟩ := weak_maximum_principle hVo (hUb.subset hVU)
    (closure_nonempty_iff.mp ⟨x, hxV⟩) (hA.mono hVU)
    he (fun z hz => hb z (hVU hz)) (hu.mono hVU) (huc.mono (closure_mono hVU)) fun z hz => by
      have := nondivOperator_congr_zeroth A b c (fun _ => 0) u z
      have h3 : 0 ≤ c z * u z := mul_nonneg (hc z (hVU hz)) ((le_max_right _ _).trans hz.2.le)
      linarith [hsub z (hVU hz), nondivOperator_congr_zeroth A b (fun _ => 0) c u z]
  have hy'cl := (hVo.frontier_eq ▸ hy'fr : y' ∈ closure V \ V)
  have hy'K : u y' ≤ K := by
    by_cases hy'U : y' ∈ U
    · exact not_lt.mp fun h => hy'cl.2 ⟨hy'U, h⟩
    · refine (hymax ?_).trans (le_max_left _ _)
      rw [hU.frontier_eq]
      exact ⟨closure_mono hVU hy'cl.1, hy'U⟩
  linarith [hy'max x hxV]

/-- **Strict maximum principle** (first step of the proof of Gilbarg and Trudinger Theorem 3.1). A
strict subsolution, meaning `L u < 0` at
a point, has no local maximum there whenever `c u ≥ 0` at the point. -/
theorem not_isLocalMax_of_neg {x₀ : E} (hsymm : (A x₀ : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ ξ, 0 ≤ ⟪A x₀ ξ, ξ⟫) {u : E → ℝ} (hu : ContDiffAt ℝ 2 u x₀)
    (hcu : 0 ≤ c x₀ * u x₀) (hstrict : nondivOperator A b c u x₀ < 0) : ¬ IsLocalMax u x₀ :=
  fun hmax => absurd (le_nondivOperator_of_isLocalMax (b := b) (c := c) hsymm hpsd hu hmax)
    (not_le.mpr (hstrict.trans_le hcu))

/-- **Comparison principle** (Gilbarg and Trudinger Theorem 3.3). With
`c ≥ 0`, if `L u ≤ L v` on the set and `u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem comparison_principle (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    (hc : ∀ x ∈ U, 0 ≤ c x) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOperator A b c u x ≤ nondivOperator A b c v x)
    (hbd : ∀ x ∈ frontier U, u x ≤ v x) : ∀ x ∈ closure U, u x ≤ v x := by
  obtain ⟨y, hy, hmax⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc
    (hu.add (contDiffOn_const.mul hv)) (huc.add (continuousOn_const.mul hvc)) (u := fun z =>
      u z + (-1) * v z) fun x hx => by
    rw [nondivOperator_add_smul A b c (hu.contDiffAt (hU.mem_nhds hx))
      (hv.contDiffAt (hU.mem_nhds hx))]
    linarith [hL x hx]
  intro x hx
  have h1 := hmax x hx
  rw [max_eq_right (by linarith [hbd y hy])] at h1
  linarith

/-- **Bound by the boundary values** (Gilbarg and Trudinger Corollary 3.2, second clause). With
`c ≥ 0`, a solution of `L u = 0` on a bounded open set is bounded in absolute value on the
closure by the maximum of `|u|` over the boundary. -/
theorem abs_le_of_eq_zero (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsol : ∀ x ∈ U, nondivOperator A b c u x = 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, |u x| ≤ |u y| := by
  have : Nontrivial E := ⟨⟨e, 0, fun h => by simp [h] at he⟩⟩
  have hfr : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hyfr, hymax⟩ := hfr.exists_isMaxOn (hUb.frontier_nonempty hUne)
    (huc.mono frontier_subset_closure).abs
  refine ⟨y, hyfr, fun x hx => ?_⟩
  obtain ⟨y₁, hy₁, h₁⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc hu huc
    fun z hz => (hsol z hz).le
  obtain ⟨y₂, hy₂, h₂⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc hu.neg huc.neg
    fun z hz => by rw [nondivOperator_neg A b c (hu.contDiffAt (hU.mem_nhds hz)), hsol z hz,
      neg_zero]
  have hx₁ : u x ≤ |u y| := (h₁ x hx).trans (max_le ((le_abs_self _).trans (hymax hy₁))
    (abs_nonneg _))
  have hx₂ : -u x ≤ |u y| := (h₂ x hx).trans (max_le ((neg_le_abs _).trans (hymax hy₂))
    (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith, hx₁⟩

/-- **Weak minimum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(ii)). With `c ≥ 0`, a supersolution is bounded below on the closure by the minimum of
its negative part over the boundary. -/
theorem weak_minimum_principle_of_nonneg (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsup : ∀ x ∈ U, 0 ≤ nondivOperator A b c u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, min (u y) 0 ≤ u x := by
  obtain ⟨y, hy, hmax⟩ := weak_maximum_principle_of_nonneg hU hUb hUne hA he hb hc hu.neg huc.neg
    fun x hx => by
      rw [nondivOperator_neg A b c (hu.contDiffAt (hU.mem_nhds hx))]
      linarith [hsup x hx]
  refine ⟨y, hy, fun x hx => ?_⟩
  have h := hmax x hx
  have e : min (u y) 0 = -max (-u y) 0 := by rw [← min_neg_neg, neg_neg, neg_zero]
  rw [e]
  linarith

/-- **Uniqueness for the Dirichlet problem** (Gilbarg and Trudinger Theorem 3.3). With `c ≥ 0`, two
functions
with the same image under `L` on the set and the same boundary values agree on the closure. -/
theorem dirichlet_unique (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hA : IsUniformlyElliptic A U θ) {e : E} (he : ‖e‖ = 1) (hb : ∀ x ∈ U, ⟪b x, e⟫ ≤ B)
    (hc : ∀ x ∈ U, 0 ≤ c x) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOperator A b c u x = nondivOperator A b c v x)
    (hbd : ∀ x ∈ frontier U, u x = v x) : ∀ x ∈ closure U, u x = v x := fun x hx =>
  le_antisymm
    (comparison_principle hU hUb hUne hA he hb hc hu hv huc hvc (fun x hx => (hL x hx).le)
      (fun x hx => (hbd x hx).le) x hx)
    (comparison_principle hU hUb hUne hA he hb hc hv hu hvc huc (fun x hx => (hL x hx).ge)
      (fun x hx => (hbd x hx).ge) x hx)

end nondivOperator

/-- **Trace inequality** for matrices (`Fin d`-indexed form). -/
theorem sum_mul_nonpos_of_posSemidef {d : ℕ} {A H : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hH : (-H).PosSemidef) : ∑ i, ∑ j, A i j * H i j ≤ 0 :=
  hA.sum_mul_le_zero hH

/-! ### Euclidean space with a coefficient matrix -/

open EllipticPdes.Sobolev (partialD partialD_apply)

variable {d : ℕ}

/-- **Hessian at an interior local maximum** on Euclidean space. -/
theorem sndFDeriv_nonpos_of_isLocalMax {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x₀) (hmax : IsLocalMax u x₀)
    (ξ : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fderiv ℝ u) x₀ ξ ξ ≤ 0 :=
  hmax.fderiv_fderiv_nonpos hu ξ

/-- **Non-divergence-form operator** `L u = -∑ aᵢⱼ ∂ᵢ∂ⱼ u + ∑ bᵢ ∂ᵢ u + c u` with a coefficient
matrix `a x` and transport `b x` on Euclidean space. -/
def nondivOp (a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(∑ i, ∑ j, a x i j * partialD i (partialD j u) x) + ∑ i, b x i * partialD i u x + c x * u x

/-- The endomorphism of Euclidean space with the matrix `M`. -/
abbrev matrixCLM (M : Fin d → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of M)

/-- The coordinates of `matrixCLM M ξ`. -/
theorem matrixCLM_apply (M : Fin d → Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matrixCLM M ξ i = ∑ j, M i j * ξ j := rfl

/-- The quadratic form of `matrixCLM M` is the quadratic form of `M`. -/
theorem inner_matrixCLM (M : Fin d → Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪matrixCLM M ξ, ξ⟫ = ∑ i, ∑ j, M i j * ξ i * ξ j := by
  simp only [PiLp.inner_apply, matrixCLM_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric matrix gives a symmetric endomorphism. -/
theorem isSymmetric_matrixCLM {M : Fin d → Fin d → ℝ} (h : ∀ i j, M i j = M j i) :
    ((matrixCLM M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun ξ η => by
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, matrixCLM_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]
  ring

/-- The trace of `matrixCLM M` is the trace of `M`. -/
theorem trace_matrixCLM (M : Fin d → Fin d → ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (matrixCLM M : _ →ₗ[ℝ] _) = ∑ i, M i i := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_left, matrixCLM_apply, PiLp.single_apply]

/-- `matrixCLM M` maps the `i`-th basis vector to the `i`-th column. -/
theorem matrixCLM_single (M : Fin d → Fin d → ℝ) (i : Fin d) :
    matrixCLM M (EuclideanSpace.single i 1) = ∑ j, M j i • EuclideanSpace.single j 1 := by
  ext k
  simp [matrixCLM_apply, Finset.sum_apply, PiLp.single_apply, Pi.single_apply]

/-- `tr (matrixCLM M D²u(x)) = ∑ᵢⱼ Mᵢⱼ D²u(x)(eᵢ, eⱼ)`. -/
theorem traceHessian_matrixCLM (M : Fin d → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    traceHessian (matrixCLM M) u x
      = ∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
  rw [traceHessian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply, matrixCLM_single, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]

/-- The second partial derivatives are the entries of the Hessian. -/
theorem partialD_partialD_eq {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (i j : Fin d) :
    partialD i (partialD j u) x
      = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have : partialD j u = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) := rfl
  rw [partialD_apply, this, fderiv_clm_apply hu (differentiableAt_const _)]
  simp

/-- The first partials are the coordinates of the derivative. -/
theorem fderiv_toLp_eq_sum (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) : fderiv ℝ u x (WithLp.toLp 2 v) = ∑ i, v i * partialD i u x := by
  have : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) = ∑ i, v i • EuclideanSpace.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]
  simp [partialD_apply]

/-- **The Euclidean operator is the coordinate-free one** for a function `C²` at the point. -/
theorem nondivOp_eq {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    nondivOp a b c u x = nondivOperator (fun y => matrixCLM (a y))
      (fun y => WithLp.toLp 2 (b y)) c u x := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  simp only [nondivOp, nondivOperator, traceHessian_matrixCLM, fderiv_toLp_eq_sum,
    partialD_partialD_eq hd2]

/-- Pointwise form of `nondivOp_eq` on an open set where `u` is `C²`. -/
theorem nondivOp_eq_of_contDiffOn {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    nondivOp a b c u x = nondivOperator (fun y => matrixCLM (a y))
      (fun y => WithLp.toLp 2 (b y)) c u x :=
  nondivOp_eq (hu.contDiffAt (hU.mem_nhds hx))

/-- The Euclidean ellipticity hypotheses make the matrix an elliptic endomorphism field. -/
theorem isUniformlyElliptic_matrixCLM {U : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) :
    IsUniformlyElliptic (fun x => matrixCLM (a x)) U θ :=
  ⟨hθ, fun x hx => isSymmetric_matrixCLM (hsymm x hx), fun x hx ξ => by
    rw [inner_matrixCLM, EuclideanSpace.norm_sq_eq]
    simpa using hell x hx (WithLp.ofLp ξ)⟩

/-- The coordinate bound `|bᵢ| ≤ B` gives `⟪b, e⟫ ≤ B` for the first basis vector `e`. -/
theorem exists_unit_inner_le (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {B : ℝ} (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      ∀ x ∈ U, ⟪(WithLp.toLp 2 (b x) : EuclideanSpace ℝ (Fin d)), e⟫ ≤ B :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, fun x hx => by
    rw [EuclideanSpace.inner_single_right]
    simpa using (abs_le.mp (hb x hx ⟨0, hd⟩)).2⟩

/-- The Euclidean hypotheses on the coefficients give the coordinate-free ones: the matrix is
uniformly elliptic as an endomorphism field, and `⟪b, e⟫ ≤ B` for the first basis vector. -/
theorem euclid_data (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {θ B : ℝ} (hθ : 0 < θ)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) :
    IsUniformlyElliptic (fun x => matrixCLM (a x)) U θ ∧
      ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
        ∀ x ∈ U, ⟪(WithLp.toLp 2 (b x) : EuclideanSpace ℝ (Fin d)), e⟫ ≤ B :=
  ⟨isUniformlyElliptic_matrixCLM hθ hsymm hell, exists_unit_inner_le hd hb⟩

/-- The trace of the matrix endomorphism is at most `d` times a bound on the entries. -/
theorem trace_matrixCLM_le {M : Fin d → Fin d → ℝ} {A : ℝ} (hM : ∀ i j, |M i j| ≤ A) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (matrixCLM M : _ →ₗ[ℝ] _) ≤ d * A := by
  rw [trace_matrixCLM]
  calc ∑ i, M i i ≤ ∑ _i : Fin d, A := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hM i i)
    _ = d * A := by simp

/-- The Euclidean norm of a vector is at most `d` times a bound on its coordinates. -/
theorem norm_toLp_le {v : Fin d → ℝ} {B : ℝ} (hv : ∀ i, |v i| ≤ B) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ≤ d * B := by
  have : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) = ∑ i, v i • EuclideanSpace.single i 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖v i • (EuclideanSpace.single i (1 : ℝ))‖ ≤ ∑ _i : Fin d, B :=
        Finset.sum_le_sum fun i _ => by simpa [norm_smul] using hv i
    _ = d * B := by simp

/-- **Weak maximum principle** (Evans §6.4.1 Theorem 1(i), Gilbarg and Trudinger Theorem 3.1). Let
`U` be a bounded open nonempty set, `L` a non-divergence-form
operator with symmetric uniformly elliptic coefficients, bounded transport coefficients and no
zeroth-order term, and `u` a function `C²` on `U` and continuous on its closure with `L u ≤ 0`
on `U`. Then the maximum of `u` over the closure is attained on the boundary. -/
theorem weak_maximum_principle (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsub : ∀ x ∈ U, nondivOp a b (fun _ => 0) u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_maximum_principle hU hUb hUne hA he hb' hu huc fun x hx => by
    rw [← nondivOp_eq_of_contDiffOn hU hu hx]
    exact hsub x hx

/-- **Weak minimum principle for supersolutions** (Evans §6.4.1 Theorem 1(ii)). A
supersolution attains its minimum over the closure on the boundary. -/
theorem weak_minimum_principle (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsup : ∀ x ∈ U, 0 ≤ nondivOp a b (fun _ => 0) u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_minimum_principle hU hUb hUne hA he hb' hu huc fun x hx => by
    rw [← nondivOp_eq_of_contDiffOn hU hu hx]
    exact hsup x hx

/-- **Weak maximum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(i), Gilbarg and Trudinger Corollary 3.2). With `c ≥ 0`, a
subsolution is bounded on the closure by the maximum of its positive part over the boundary. -/
theorem weak_maximum_principle_of_nonneg (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsub : ∀ x ∈ U, nondivOp a b c u x ≤ 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0 := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_maximum_principle_of_nonneg hU hUb hUne hA he hb' hc hu huc
    fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx]
      exact hsub x hx

/-- **Weak minimum principle with nonnegative zeroth-order coefficient** (Evans §6.4.1
Theorem 2(ii)). With `c ≥ 0`, a supersolution is bounded below on the closure by the minimum
of its negative part over the boundary. -/
theorem weak_minimum_principle_of_nonneg (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsup : ∀ x ∈ U, 0 ≤ nondivOp a b c u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, min (u y) 0 ≤ u x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.weak_minimum_principle_of_nonneg hU hUb hUne hA he hb' hc hu huc
    fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx]
      exact hsup x hx

/-- **Strict maximum principle** (first step of the proof of Gilbarg and Trudinger Theorem 3.1). A
strict subsolution, meaning
`L u < 0` at a point, has no local maximum at that point whenever `c u ≥ 0` there: in
particular when `c = 0`, when `c ≥ 0` and the maximum is nonnegative, and when the maximum is
zero. -/
theorem not_isLocalMax_of_nondivOp_neg {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hsymm : ∀ i j, a x₀ i j = a x₀ j i)
    (hpsd : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, a x₀ i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffAt ℝ 2 u x₀) (hcu : 0 ≤ c x₀ * u x₀)
    (hstrict : nondivOp a b c u x₀ < 0) : ¬ IsLocalMax u x₀ :=
  nondivOperator.not_isLocalMax_of_neg (A := fun y => matrixCLM (a y))
    (b := fun y => WithLp.toLp 2 (b y)) (c := c) (isSymmetric_matrixCLM hsymm)
    (fun ξ => by simpa [inner_matrixCLM] using hpsd (WithLp.ofLp ξ)) hu hcu
    (by rwa [nondivOp_eq hu] at hstrict)

/-- **Comparison principle** (Gilbarg and Trudinger Theorem 3.3). With
`c ≥ 0`, if `L u ≤ L v` on the set and `u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem comparison_principle (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOp a b c u x ≤ nondivOp a b c v x)
    (hbd : ∀ x ∈ frontier U, u x ≤ v x) : ∀ x ∈ closure U, u x ≤ v x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.comparison_principle hU hUb hUne hA he hb' hc hu hv huc hvc
    (fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx, ← nondivOp_eq_of_contDiffOn hU hv hx]
      exact hL x hx) hbd

/-- **Bound by the boundary values** (Gilbarg and Trudinger Corollary 3.2, second clause). With
`c ≥ 0`, a solution of `L u = 0` on a bounded open set is bounded in absolute value on the
closure by the maximum of `|u|` over the boundary. -/
theorem abs_le_of_nondivOp_eq_zero (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hsol : ∀ x ∈ U, nondivOp a b c u x = 0) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, |u x| ≤ |u y| := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.abs_le_of_eq_zero hU hUb hUne hA he hb' hc hu huc fun x hx => by
    rw [← nondivOp_eq_of_contDiffOn hU hu hx]
    exact hsol x hx

/-- **Uniqueness for the Dirichlet problem** (Gilbarg and Trudinger Theorem 3.3). With `c ≥ 0`, two
functions with the same image under `L` on the set and the same boundary values agree on the
closure. -/
theorem dirichlet_unique (hd : 0 < d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B : ℝ} (hθ : 0 < θ) (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hL : ∀ x ∈ U, nondivOp a b c u x = nondivOp a b c v x)
    (hbd : ∀ x ∈ frontier U, u x = v x) : ∀ x ∈ closure U, u x = v x := by
  obtain ⟨hA, e, he, hb'⟩ := euclid_data hd hθ hsymm hell hb
  exact nondivOperator.dirichlet_unique hU hUb hUne hA he hb' hc hu hv huc hvc
    (fun x hx => by
      rw [← nondivOp_eq_of_contDiffOn hU hu hx, ← nondivOp_eq_of_contDiffOn hU hv hx]
      exact hL x hx) hbd

end EllipticPdes.Classical
end


open MeasureTheory Filter Topology

namespace PINNConvergence.AetherEnergy

open PINNConvergence

noncomputable section

open scoped Classical

private theorem truncation (ε : ℝ) (hp : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ t, |t| < ε → φ t = 0) ∧
    (∀ t, 0 ≤ deriv φ t ∧ |φ t| ≤ |t| ∧ φ t ^ 2 ≤ t^2 * deriv φ t ∧ 0 ≤ t*φ t) ∧
    ∀ t, 2*ε < |t| → deriv φ t = 1 := by

  as_aux_lemma =>
    let z (t : ℝ) := (t^2 - ε^2)/ε^2
    let S := Real.smoothTransition
    have ds : ContDiff ℝ 1 S := Real.smoothTransition.contDiff
    let φ (t : ℝ) := t * S (z t)
    have dz (t : ℝ) : HasDerivAt z (2*t/ε^2) t := by
      simpa [z] using (((hasDerivAt_pow 2 t).sub_const (ε^2)).div_const (ε^2))
    have df (t : ℝ) : deriv φ t = S (z t) + t * (deriv S (z t) * (2*t/ε^2)) := by
      simpa [φ,Pi.mul_def,Function.comp_def,mul_comm,add_comm,mul_left_comm,mul_assoc] using
        ((hasDerivAt_id t).mul (((ds.differentiable (by decide) _).hasDerivAt).comp t (dz t))).deriv
    refine ⟨φ, contDiff_id.mul (ds.comp (by dsimp [z]; fun_prop)), ?_, ?_, ?_⟩
    · intro t ht
      have sq := (sq_lt_sq₀ (abs_nonneg t) hp.le).2 ht
      have hz : z t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simpa using sub_nonpos.mpr sq.le) (sq_nonneg _)
      simp [φ,S,Real.smoothTransition.zero_of_nonpos hz]
    · intro t
      have hm : 0 ≤ deriv S (z t) := Real.smoothTransition.monotone.deriv_nonneg
      have hn := Real.smoothTransition.nonneg (z t)
      have ho := Real.smoothTransition.le_one (z t)
      change 0 ≤ S (z t) at hn
      change S (z t) ≤ 1 at ho
      have hD : S (z t) ≤ deriv φ t := by
        rw [df]
        apply le_add_of_nonneg_right
        rw [show t * (deriv S (z t) * (2*t/ε^2)) = 2*(t^2*deriv S (z t))/ε^2 by ring]
        positivity
      refine ⟨hn.trans hD, ?_, ?_, ?_⟩
      · simpa [φ,abs_mul,abs_of_nonneg hn] using mul_le_mul_of_nonneg_left ho (abs_nonneg t)
      · rw [show φ t ^ 2 = t^2 * (S (z t))^2 by simp [φ,mul_pow]]
        exact mul_le_mul_of_nonneg_left ((show S (z t)^2 ≤ S (z t) by nlinarith only [mul_nonneg hn (sub_nonneg.mpr ho)]).trans hD) (sq_nonneg _)
      · simpa [φ,← mul_assoc,← sq] using mul_nonneg (sq_nonneg t) hn
    · intro t ht
      have near : φ =ᶠ[𝓝 t] id := by
        filter_upwards [(continuous_abs.continuousAt (x := t)).eventually (lt_mem_nhds ht)] with y hy
        have hh := (sq_lt_sq₀ (by positivity : 0 ≤ 2*ε) (abs_nonneg y)).2 hy
        rw [sq_abs] at hh
        have hz : 1 ≤ z y := (le_div_iff₀ (sq_pos_of_pos hp)).2 (by nlinarith [sq_nonneg ε])
        simp [φ,S,Real.smoothTransition.one_of_one_le hz]
      simpa using near.deriv_eq


private theorem nodal {d : ℕ} {U : Set (Rd d)} (hU : IsBoundedDomain U) (w : Rd d → ℝ) (hw : ContDiffOn ℝ 1 w U) :
    ∀ᵐ x ∂volume, x ∈ U → w x = 0 → fderiv ℝ w x = 0 := by

  as_aux_lemma =>
    have reg (x : U) := (hw.contDiffAt (hU.2.1.mem_nhds x.2)).exists_lipschitzOnWith
    choose C V hv hlip using reg
    obtain ⟨J,hJ,coverJ⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover'
      (fun x hx => interior (V ⟨x,hx⟩)) (fun x hx => interior_mem_nhds.mpr (hv ⟨x,hx⟩))
    letI := hJ.toEncodable
    let A := fun x => |w x|
    have loc (j : J) : ∀ᵐ x ∂volume, x ∈ interior (V j.val) → DifferentiableAt ℝ A x := by
      have lip : LipschitzOnWith (1*C j.val) A (interior (V j.val)) :=
        lipschitzWith_one_norm.comp_lipschitzOnWith ((hlip j.val).mono interior_subset)
      filter_upwards [lip.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hi
      exact (hx hi).differentiableAt (isOpen_interior.mem_nhds hi)
    filter_upwards [ae_all_iff.mpr loc] with x hall hx hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (coverJ hx)
    obtain ⟨hj',hin⟩ := Set.mem_iUnion.mp hj
    have da := hall ⟨j,hj'⟩ hin
    have dw := (hw.contDiffAt (hU.2.1.mem_nhds hx)).differentiableAt (by decide)
    have ha : IsLocalMin A x := Eventually.of_forall (fun y => by simpa [A,hz] using abs_nonneg (w y))
    have hb : IsLocalMin (fun y => A y-w y) x :=
      Eventually.of_forall (fun y => by simpa [A,hz] using sub_nonneg.mpr (le_abs_self (w y)))
    have hdif := hb.fderiv_eq_zero
    rw [fderiv_fun_sub da dw,ha.fderiv_eq_zero,zero_sub,neg_eq_zero] at hdif
    exact hdif


private theorem gradNorm {d : ℕ} (w : Rd d → ℝ) (x : Rd d) :
    ‖fderiv ℝ w x‖^2 = ∑ i, pd i w x ^ 2 := by

  let z := (InnerProductSpace.toDual ℝ (Rd d)).symm (fderiv ℝ w x)
  have hz : ‖z‖ = ‖fderiv ℝ w x‖ := (InnerProductSpace.toDual ℝ (Rd d)).symm.norm_map _
  rw [← hz,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have eq := InnerProductSpace.toDual_symm_apply (y := fderiv ℝ w x) (x := EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right] at eq
  simpa only [z,pd,RCLike.conj_to_real,one_mul] using eq


private theorem young (k₀ r t p q D : ℝ) (hlam : 0 < k₀) (hr : 0 ≤ r)
    (hp : p^2 ≤ t^2*r) :
    p*D*q ≤ k₀/2*r*q^2 + D^2/(2*k₀)*t^2 := by

  as_aux_lemma =>
    have hs := sq_nonneg (Real.sqrt r * k₀ * |q| - |D| * |t|)
    have hrt : |p| ≤ |t| * Real.sqrt r := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
      simpa [mul_pow,Real.sq_sqrt hr] using hp
    have h1 := mul_le_mul_of_nonneg_right hrt (mul_nonneg (abs_nonneg D) (abs_nonneg q))
    have h2 : p*D*q ≤ |t| * Real.sqrt r*(|D| * |q|) := (le_abs_self _).trans (by simpa only [abs_mul,mul_assoc] using h1)
    rw [sub_sq] at hs
    simp only [mul_pow,sq_abs,Real.sq_sqrt hr] at hs
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*k₀ by positivity)).mp
    calc
      2*k₀*(p*D*q) ≤ 2*k₀*(|t| * Real.sqrt r*(|D| * |q|)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by
        rw [mul_add,← mul_assoc (2*k₀) (D^2/(2*k₀)),show 2*k₀*(D^2/(2*k₀)) = D^2 by field_simp]
        linarith only [hs]


private theorem localizedFlux {d : ℕ} {U : Set (Rd d)} (hU : IsBoundedDomain U) (w F : Rd d → ℝ) (φ : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hw : ContinuousOn w (closure U)) (hw0 : Set.EqOn w 0 (frontier U))
    (hφ : ∀ t, |t| < ε → φ t = 0)
    (hprod : ContDiffOn ℝ 1 (fun x => φ (w x) * F x) U) (i : Fin d) :
    IntegrableOn (pd i (fun x => φ (w x) * F x)) U ∧
    ∫ x in U, pd i (fun x => φ (w x) * F x) x = 0 := by

  as_aux_lemma =>
    classical
    let V := fun x => φ (w x) * F x
    let G := U.indicator V
    let K := closure U ∩ (fun x => |w x|) ⁻¹' Set.Ici ε
    have kc : IsCompact K := hw.abs.upperSemicontinuousOn.isCompact_inter_preimage_Ici hU.1.isCompact_closure ε
    have ku : K ⊆ U := by
      intro x hx
      by_contra outside
      have hf : x ∈ frontier U := ⟨hx.1, fun hi => outside (interior_subset hi)⟩
      have hh : ε ≤ |w x| := hx.2
      rw [hw0 hf] at hh
      simpa using (not_le_of_gt hε) (by simpa using hh)
    have supp : tsupport G ⊆ K := by
      apply closure_minimal _ kc.isClosed
      intro x hx
      by_cases inside : x ∈ U
      · refine ⟨subset_closure inside,?_⟩
        change ε ≤ |w x|
        by_contra! small
        exact hx (by simp [G,V,inside,hφ _ small])
      · exact False.elim (hx (by simp [G,inside]))
    have localEq x (hx : x ∈ U) : G =ᶠ[𝓝 x] V := by
      filter_upwards [hU.2.1.mem_nhds hx] with y hy
      simp [G,hy]
    have smooth : ContDiff ℝ 1 G := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : x ∈ U
      · exact (hprod.contDiffAt (hU.2.1.mem_nhds hx)).congr_of_eventuallyEq (localEq x hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (ku (supp ht))))
    have compactG : HasCompactSupport G := kc.of_isClosed_subset (isClosed_tsupport _) supp
    let v₁ := EuclideanSpace.single i (1 : ℝ)
    have it : Integrable (fun x => fderiv ℝ G x v₁) :=
      ((smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (compactG.fderiv_apply ℝ v₁)
    have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : Rd d => (1 : ℝ)) (g := G) (v := v₁)
      (by simp) (by simpa using it) (by simpa using smooth.continuous.integrable_of_hasCompactSupport compactG)
      (fun _ _ => differentiableAt_const _) (fun _ _ => smooth.differentiable (by decide) _)
    have ideq : U.indicator (pd i V) = fun x => fderiv ℝ G x v₁ := by
      funext x
      by_cases hx : x ∈ U
      · simpa [hx,pd,v₁] using congrArg (fun l : Rd d →L[ℝ] ℝ => l v₁) (localEq x hx).fderiv_eq.symm
      · simp [hx,fderiv_of_notMem_tsupport ℝ (fun ht => hx (ku (supp ht)))]
    constructor
    · apply (integrable_indicator_iff hU.2.1.measurableSet).mp
      rwa [ideq]
    · change ∫ x in U, pd i V x = 0
      rw [← integral_indicator hU.2.1.measurableSet,ideq]
      simpa using ib


private theorem fluxPdProduct {d : ℕ} (i : Fin d) (p q : Rd d → ℝ) (x : Rd d)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    pd i (fun y => p y*q y) x = p x * pd i q x + q x * pd i p x := by

  simp [pd, fderiv_fun_mul hp hq]


private theorem cutoffEnergy {d : ℕ} {U : Set (Rd d)} (hU : IsBoundedDomain U)
    {a : Fin d → Fin d → Rd d → ℝ} {b c : Fin d → Rd d → ℝ} {e : Rd d → ℝ}
    {lam0 : ℝ} (hθ : 0 < lam0)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam0 * ∑ i, ξ i^2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U) (hb : ∀ i, ContDiffOn ℝ 1 (b i) U)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0) (C₁ : Fin d → ℝ)
    (coef : ∀ x ∈ U, ∀ i, |b i x + c i x| ≤ C₁ i)
    (w : Rd d → ℝ) (hw : ContDiffOn ℝ 2 w U)
    (hwc : ContinuousOn w (closure U)) (hw0 : Set.EqOn w 0 (frontier U))
    (δ : ℝ) (hwδ : ∀ x ∈ U, |w x| ≤ δ)
    (hrδ : ∀ x ∈ U, |ellipticOp a b c e w x| ≤ δ)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ Z : Rd d → ℝ, IntegrableOn Z U ∧ (∫ x in U, Z x) = 0 ∧
      ∀ x ∈ U, (if 2*ε < |w x| then lam0/2*‖fderiv ℝ w x‖^2 else 0) ≤
        Z x + (1+(∑ i, C₁ i ^ 2 / (2*lam0)))*δ^2 := by

  as_aux_lemma =>
    classical
    let C₂ := ∑ i, C₁ i ^ 2 / (2*lam0)
    obtain ⟨φ,hφ,h0,hbound,hfar⟩ := truncation ε hp
    let F (i : Fin d) := fun x => ∑ j, a i j x * pd j w x
    have diffp (j : Fin d) : ContDiffOn ℝ 1 (pd j w) U :=
      (hw.fderiv_of_isOpen hU.2.1 (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffOn_const
    have diffF (i : Fin d) : ContDiffOn ℝ 1 (F i) U :=
      ContDiffOn.sum (fun j _ => ((ha i j).mul (diffp j)))
    let G (i : Fin d) := fun x => φ (w x)*F i x
    let Z := fun x => ∑ i, pd i (G i) x
    have iz (i : Fin d) := localizedFlux hU w (F i) φ ε hp hwc hw0 h0
      ((hφ.comp_contDiffOn (hw.of_le (by norm_num))).mul (diffF i)) i
    refine ⟨Z,integrable_finsetSum _ (fun i _ => (iz i).1),?_,?_⟩
    · change (∫ x in U, ∑ i, pd i (G i) x) = 0
      rw [integral_finsetSum _ (fun i _ => (iz i).1)]
      exact Finset.sum_eq_zero fun i _ => (iz i).2
    intro x hx
    have nh := hU.2.1.mem_nhds hx
    have dw := (hw.contDiffAt nh).differentiableAt (by norm_num)
    let r := deriv φ (w x)
    let p := φ (w x)
    let q := fun i => pd i w x
    let Bc := fun i => b i x + c i x
    have ⟨hr,hab,hp2,hsign⟩ := hbound (w x)
    have eqφ (i : Fin d) : pd i (fun y => φ (w y)) x = r*q i := by
      have chain := ((hφ.differentiable (by decide) _).hasDerivAt.comp_hasFDerivAt x dw.hasFDerivAt).fderiv
      change fderiv ℝ (φ ∘ w) x (EuclideanSpace.single i 1) = _
      rw [chain]
      rfl
    have prodEq (i : Fin d) : pd i (G i) x = p * pd i (F i) x + r * (F i x*q i) := by
      unfold G
      rw [fluxPdProduct i (fun y => φ (w y)) (F i) x ((hφ.differentiable (by decide) _).comp x dw)
        (((diffF i).contDiffAt nh).differentiableAt (by decide)),eqφ]
      dsimp only [p]
      ring
    have zEq : Z x = p * (∑ i, pd i (F i) x) + r * (∑ i, F i x*q i) := by
      simp only [Z,prodEq,Finset.sum_add_distrib,Finset.mul_sum]
    have fluxAdd (i : Fin d) : pd i (fun y => F i y + b i y * w y) x =
        pd i (F i) x + b i x*q i + w x*pd i (b i) x := by
      have db := ((hb i).contDiffAt nh).differentiableAt (by decide)
      have df := ((diffF i).contDiffAt nh).differentiableAt (by decide)
      have eq := fderiv_fun_add df (db.mul dw)
      change fderiv ℝ _ x _ = _
      erw [eq,ContinuousLinearMap.add_apply]
      change pd i (F i) x + pd i (fun y => b i y*w y) x = _
      rw [fluxPdProduct _ _ _ _ db dw]
      dsimp [q]
      ring
    have opEq : ellipticOp a b c e w x = (∑ i, pd i (F i) x) +
        (∑ i, Bc i*q i) + ctilde b e x*w x := by
      change (∑ i, pd i (fun y => F i y + b i y*w y) x) + _ + _ = _
      simp only [fluxAdd,Finset.sum_add_distrib,Bc,add_mul,ctilde,Finset.sum_mul,Finset.mul_sum]
      simp_rw [mul_comm (w x)]
      ring
    have principal : lam0 * ∑ i, q i ^2 ≤ ∑ i, F i x*q i := by
      simpa only [F,q,Finset.sum_mul,mul_right_comm] using hell x hx q
    have mixed (i : Fin d) : p*(Bc i*q i) ≤ lam0/2*r*(q i)^2 + C₁ i^2/(2*lam0)*δ^2 := by
      have bd := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (coef x hx i))).2 (coef x hx i)
      have wu := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hwδ x hx))).2 (hwδ x hx)
      apply (le_of_eq (mul_assoc p (Bc i) (q i)).symm).trans
      apply (young lam0 r (w x) p (q i) (Bc i) hθ hr hp2).trans
      apply add_le_add le_rfl
      apply mul_le_mul _ (by simpa using wu) (sq_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right (by simpa [Bc] using bd) (by positivity)
    have mix := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mixed i)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at mix
    have force : -(δ^2) ≤ p*ellipticOp a b c e w x := by
      apply (neg_le_of_abs_le ?_)
      rw [abs_mul,sq]
      exact mul_le_mul (hab.trans (hwδ x hx)) (hrδ x hx) (abs_nonneg _) ((abs_nonneg _).trans (hwδ x hx))
    have reaction := mul_nonpos_of_nonpos_of_nonneg (hct x hx) hsign
    have ell := mul_le_mul_of_nonneg_left principal hr
    change _ ≤ Z x + (1+(∑ i, C₁ i ^ 2 / (2*lam0)))*δ^2
    have est : lam0/2*r*(∑ i, q i^2) ≤ Z x + (1+C₂)*δ^2 := by
      rw [zEq]
      rw [opEq] at force
      dsimp only [C₂]
      change ctilde b e x * (w x*p) ≤ 0 at reaction
      linarith only [ell,mix,force,reaction]
    rw [gradNorm]
    by_cases far : 2*ε < |w x|
    · rw [if_pos far]
      change lam0 / 2 * (∑ i, q i^2) ≤ Z x + (1+C₂)*δ^2
      have rd : r = 1 := hfar _ far
      rwa [rd,mul_one] at est
    · rw [if_neg far]
      exact (mul_nonneg (mul_nonneg (by positivity) hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans est


private theorem integrateEnergy {d : ℕ} {U : Set (Rd d)} (hU : IsBoundedDomain U)
    {lam0 : ℝ} (hθ : 0 < lam0) (C₂ : ℝ) (w : Rd d → ℝ) (hw : ContDiffOn ℝ 2 w U)

    (δ : ℝ) (hwδ : ∀ x ∈ U, |w x| ≤ δ)
    (cut : ∀ ε : ℝ, 0 < ε → ∃ Z : Rd d → ℝ, IntegrableOn Z U ∧ (∫ x in U, Z x) = 0 ∧
      ∀ x ∈ U, (if 2*ε < |w x| then lam0/2*‖fderiv ℝ w x‖^2 else 0) ≤ Z x + (1+C₂)*δ^2) :
    ∫⁻ x in U, ‖fderiv ℝ w x‖ₑ^2 + ‖w x‖ₑ^2 ≤ ENNReal.ofReal (((2/lam0*(1+C₂)+1)*volume.real U)*δ^2) := by

  as_aux_lemma =>
    classical
    let coeff := (2/lam0*(1+C₂)+1)*volume.real U
    let eps := fun n : ℕ => 1/((n:ℝ)+1)
    have hp (n) : 0 < eps n := by dsimp [eps]; positivity
    choose Z hi hz hb using fun n => cut (eps n) (hp n)
    let T := fun n x => 2/lam0 * (Z n x + (1+C₂)*δ^2) + δ^2
    haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.1.measure_lt_top (μ := volume)⟩
    have it (n) : IntegrableOn (T n) U := (((hi n).add (integrable_const _)).const_mul _).add (integrable_const _)
    have pos (n x) (hx : x ∈ U) : 0 ≤ T n x := by
      have hh := hb n x hx
      split_ifs at hh
      · exact add_nonneg (mul_nonneg (by positivity) ((mul_nonneg (by positivity) (sq_nonneg _)).trans hh)) (sq_nonneg _)
      · exact add_nonneg (mul_nonneg (by positivity) hh) (sq_nonneg _)
    have total (n) : ∫⁻ x in U, ENNReal.ofReal (T n x) = ENNReal.ofReal (coeff * δ^2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (it n) ((ae_restrict_mem hU.2.1.measurableSet).mono (fun x hx => pos n x hx))]
      congr 1
      dsimp only [T]
      erw [integral_add (((hi n).add (integrable_const ((1+C₂)*δ^2))).const_mul (2/lam0)) (integrable_const (δ^2)),
        integral_const_mul,integral_add (hi n) (integrable_const ((1+C₂)*δ^2)),hz n]
      simp [coeff,Measure.real,smul_eq_mul]
      <;> ring
    apply (lintegral_mono_ae ?_).trans ((lintegral_liminf_le' (u := atTop)
      (fun n => (it n).aemeasurable.ennreal_ofReal)).trans ?_)
    · filter_upwards [ae_restrict_mem hU.2.1.measurableSet,
        ae_restrict_of_ae (μ := volume) (nodal hU w (hw.of_le (by norm_num)))] with x hx hzero
      have heps : Tendsto (fun n => 2*eps n) atTop (𝓝 0) := by
        simpa [eps] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      by_cases z : w x = 0
      · exact Eventually.of_forall fun n => by simp [z,hzero hx z,← ofReal_norm]
      · filter_upwards [heps.eventually (gt_mem_nhds (abs_pos.mpr z))] with n hn
        have hh := hb n x hx
        rw [if_pos hn] at hh
        have grad := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2/lam0 by positivity)
        have val := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hwδ x hx))).2 (hwδ x hx)
        have inv : 2/lam0*(lam0/2) = 1 := by field_simp
        rw [←mul_assoc,inv,one_mul] at grad
        have bound := ENNReal.ofReal_le_ofReal (add_le_add grad val)
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _) _,ENNReal.ofReal_pow (abs_nonneg _) _,ofReal_norm,← Real.enorm_eq_ofReal_abs] at bound
        exact bound
    · simp_rw [total]
      simp [coeff]

theorem energyEstimate {d : ℕ} {U : Set (Rd d)} (hU : IsBoundedDomain U)
    {a : Fin d → Fin d → Rd d → ℝ} {b c : Fin d → Rd d → ℝ} {e : Rd d → ℝ}
    {lam0 : ℝ} (hθ : 0 < lam0)
    (hell : ∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam0 * ∑ i, ξ i^2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U) (hb : ∀ i, ContDiffOn ℝ 1 (b i) U)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0) (C₁ : Fin d → ℝ)
    (coef : ∀ x ∈ U, ∀ i, |b i x + c i x| ≤ C₁ i)
    (w : Rd d → ℝ) (hw : ContDiffOn ℝ 2 w U)
    (hwc : ContinuousOn w (closure U)) (hw0 : Set.EqOn w 0 (frontier U))
    (δ : ℝ) (hwδ : ∀ x ∈ U, |w x| ≤ δ)
    (hrδ : ∀ x ∈ U, |ellipticOp a b c e w x| ≤ δ)
    : ∫⁻ x in U, ‖fderiv ℝ w x‖ₑ^2 + ‖w x‖ₑ^2 ≤
      ENNReal.ofReal (((2/lam0*(1+(∑ i, C₁ i^2/(2*lam0)))+1)*volume.real U)*δ^2) := by
  classical
  exact integrateEnergy hU hθ _ w hw δ hwδ (cutoffEnergy hU hθ hell ha hb hct C₁ coef w hw hwc hw0 δ hwδ hrδ)

end

end PINNConvergence.AetherEnergy


namespace PINNConvergence.AetherEnergy
open MeasureTheory Filter Topology
open PINNConvergence
variable {Smp : Type*} [MeasurableSpace Smp]
theorem residual {d : ℕ} (hd : 2 ≤ d) (U Gam : Set (Rd d))
  (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ) (hA1 : DataDistAssumption U Gam μr μb cr Cr cb Cb)
  (α : ℝ) (k : ℕ) (Lop Bop : (Rd d → ℝ) → Rd d → ℝ) (f g : Rd d → ℝ)
  (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
  (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
  (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
  (P : Measure Smp) [IsProbabilityMeasure P]
  (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
  (hX : IsIIDSampling P μr μb mb XR XB)
  (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (H : ℕ → Smp → Set (Rd d → ℝ))
  (hA2 : NetClassAssumption σ k α U Gam Lop Bop f g lr lb mb XR XB H)
  (h : ℕ → Smp → Rd d → ℝ)
  (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ H m ω ∧ ∀ h' ∈ H m ω,
    holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) ≤
      holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) h') :
  ∀ᵐ ω ∂P, TendstoUniformlyOn (fun m => Lop (h m ω)) f atTop U := by
  clear * - hd hA1 hl hmb hrate hR hX hσ hA2 hmin
  as_aux_lemma =>
    classical
    have cmp (ω : Smp) : ∃ R B : ENNReal, R < ⊤ ∧ B < ⊤ ∧ ∀ m : ℕ, 1 ≤ m →
        holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) ≤
        ENNReal.ofReal (lrR m)*R^2 + ENNReal.ofReal (lbR m)*B^2 := by
      obtain ⟨us,hm,hr,hb⟩ := hA2.2.2.2.2.2 ω
      refine ⟨_,_,hr,hb,?_⟩
      intro m hp
      apply ((hmin m hp ω).2 _ (hm m hp).1).trans
      simp only [holderRegLoss,(hm m hp).2,ENNReal.ofReal_zero,zero_add]
      apply add_le_add <;> apply mul_le_mul_right <;> apply pow_le_pow_left' <;>
        exact le_iSup_of_le m (le_iSup_of_le hp le_rfl)
    have ds : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have dt : 0 < (d : ℝ) - 1 := by
      have : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    let p := -α / (d : ℝ)
    let q := (d : ℝ) / ((d : ℝ)-1)
    have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA2.1.le) ds.le
    have hqp : q*p = -α/((d : ℝ)-1) := by dsimp [p,q]; field_simp <;> ring
    have compare (x y K : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x ≤ K*y) :
        y^p ≤ (K^p)⁻¹*x^p := by
      have hK : 0<K := pos_of_mul_pos_left (hx.trans_le hxy) hy.le
      have hh := Real.rpow_le_rpow_of_nonpos hx hxy hp
      rw [Real.mul_rpow hK.le hy.le] at hh
      rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hK p),mul_comm]
      exact hh
    obtain ⟨K₁,H₁⟩ := hrate
    have rates (m : ℕ) (hm : 1 ≤ m) :
        (mb m : ℝ)^(-α/((d:ℝ)-1)) ≤ (K₁^p)⁻¹*(m:ℝ)^p := by
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmb m)
      have hbq := Real.rpow_pos_of_pos hb' q
      simpa only [← Real.rpow_mul hb'.le,hqp] using
        (compare _ _ _ hm' hbq (H₁ m hm))
    obtain ⟨_,_,_,_,_,_,_,hcr,hCr,hcb,hCb,partR,partB,_,_⟩ := id hA1
    let A := 3 * lr * Real.sqrt d ^ (2*α) * cr ^ (-(2*α)/(d:ℝ))
    let B := 3 * lb * Real.sqrt d ^ (2*α) * cb ^ (-(2*α)/((d:ℝ)-1))
    have Ap : 0 < A := by dsimp [A]; have := hl.1; positivity
    have Bp : 0 < B := by dsimp [B]; have := hl.2; positivity
    obtain ⟨low, K, upper⟩ := hR
    have weight (a b x y C D u v : ℝ) (ha : 0<a) (hb : 0<b) (hx : 0<x)
        (hy : 0<y) (hc : 0<C) (hxy : y ≤ D*x) (hu : a/C*x ≤ u)
        (hv : v ≤ K * max (a/C*x) (b/C*y)) :
        0<u ∧ v ≤ |K| * max 1 (b*D/a) * u := by
      have hu' : 0 < a/C*x := by positivity
      have hmax : 0 ≤ max (a/C*x) (b/C*y) := hu'.le.trans (le_max_left _ _)
      have hT : 0 ≤ max 1 (b*D/a) := zero_le_one.trans (le_max_left _ _)
      refine ⟨hu'.trans_le hu, hv.trans ?_⟩
      calc
        K * _ ≤ |K| * max (a/C*x) (b/C*y) := mul_le_mul_of_nonneg_right (le_abs_self _) hmax
        _ ≤ |K| * (max 1 (b*D/a) * (a/C*x)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply max_le
          · exact le_mul_of_one_le_left hu'.le (le_max_left _ _)
          · calc
              b/C*y ≤ b/C*(D*x) := mul_le_mul_of_nonneg_left hxy (by positivity)
              _ = b*D/a*(a/C*x) := by field_simp <;> ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hu'.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg _) hT)
    let DR := |K| * max 1 (B*(K₁^p)⁻¹/A)
    have weights (m : ℕ) (hm : 1 ≤ m) :
        (0 < lrR m ∧ lbR m ≤ DR * lrR m) ∧ 0 < lbR m := by
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
      have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmb m)
      have hc : 0 < constCm d cr Cr cb Cb m (mb m) := by dsimp [constCm]; positivity
      have lo := low m hm
      have hi := upper m hm
      refine ⟨weight A B _ _ _ _ _ _ Ap Bp (Real.rpow_pos_of_pos hm' _) (Real.rpow_pos_of_pos hb' _)
        hc (rates m hm) lo.1 ((le_max_right _ _).trans hi), ?_⟩
      exact lt_of_lt_of_le (show 0 < B / constCm d cr Cr cb Cb m (mb m) * (mb m:ℝ)^(-α/((d:ℝ)-1)) by positivity) lo.2
    have cancel (a b D : ℝ) (ha : 0<a) (hb : b ≤ D*a) (X R B : ENNReal)
        (hh : ENNReal.ofReal a * X ≤ ENNReal.ofReal a * R + ENNReal.ofReal b * B) :
        X ≤ R + ENNReal.ofReal D * B := by
      apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal a) (by positivity) ENNReal.ofReal_ne_top).mp
      apply hh.trans
      rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul ha.le]
      exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_comm D a ▸ hb)) _)
    have seminorms (ω : Smp) : ∃ SR : ENNReal, SR < ⊤ ∧ ∀ m, 1 ≤ m →
        holderConst α U (Lop (h m ω))^2 ≤ SR := by
      obtain ⟨R,B,hr,hb,hcmp⟩ := cmp ω
      refine ⟨R^2+ENNReal.ofReal DR*B^2,by finiteness,?_⟩
      intro m hm
      obtain ⟨⟨hrp,hbr⟩,_⟩ := weights m hm
      apply cancel _ _ _ hrp hbr
      exact ((le_add_self).trans (le_self_add)).trans (hcmp m hm)
    have dataHolder {S : Set (Rd d)} {v : Rd d → ℝ} (hv : IsHolderCk 0 α S v) :
        holderConst α S v < ⊤ := by
      simpa only [holderConst, ← dist_eq_norm, dist_iteratedFDerivWithin_zero] using hv.2.2
    have h_cube_dist (ε : ℝ) (hε_pos : 0<ε) : ∀ (z₀ x y : Rd d), x ∈ cube z₀ ε → y ∈ cube z₀ ε →
        dist x y ≤ Real.sqrt d * ε := by
      intro z₀ x y hx hy
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have h_coord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
        intro i
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        have hxi : |x i - z₀ i| ≤ ε / 2 := hx i
        have hyi : |y i - z₀ i| ≤ ε / 2 := hy i
        have h_abs : |x i - y i| ≤ ε := by
          calc |x i - y i| = |(x i - z₀ i) - (y i - z₀ i)| := by rw [sub_sub_sub_cancel_right]
            _ ≤ |x i - z₀ i| + |y i - z₀ i| := abs_sub _ _
            _ ≤ ε / 2 + ε / 2 := add_le_add hxi hyi
            _ = ε := add_halves ε
        exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
        _ ≤ Real.sqrt (∑ _i : Fin d, ε ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h_coord i)
        _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = Real.sqrt d * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (ε ^ 2)
        _ = Real.sqrt d * ε := by rw [Real.sqrt_sq hε_pos.le]
    have osc (S : Set (Rd d)) (v : Rd d → ℝ) (hv : holderConst α S v < ⊤)
        (x y : Rd d) (hx : x ∈ S) (hy : y ∈ S) (r : ℝ) (hr : ‖x-y‖ ≤ r) :
        |v x-v y| ≤ (holderConst α S v).toReal * r ^ α := by
      by_cases he : x = y
      · subst y
        simp only [sub_self, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ((norm_nonneg _).trans hr) _)
      have hq : ENNReal.ofReal (‖v x-v y‖ / ‖x-y‖ ^ α) ≤ holderConst α S v :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl))))
      have hh := (ENNReal.toReal_mono hv.ne hq)
      rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), Real.norm_eq_abs] at hh
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp hh).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hr hA2.1.le) ENNReal.toReal_nonneg)
    have modulus (S : Set (Rd d)) (c : ℝ) (s : ℕ) (hs : s ≠ 0)
        (v : ℕ → Rd d → ℝ) (w : Rd d → ℝ) (hw : holderConst α S w < ⊤)
        (T : ENNReal) (hT : T < ⊤) (hv : ∀ m, 1 ≤ m → holderConst α S (v m)^2 ≤ T) :
        ∀ ε > 0, ∃ r > 0, c*r^s ≤ 1 ∧ ∀ᶠ m in atTop,
          ∀ z x y, x ∈ S → y ∈ S → x ∈ cube z r → y ∈ cube z r →
          |(v m x-w x)-(v m y-w y)| ≤ ε/2 := by
      clear * - hs hw hT hv hA2 osc h_cube_dist
      as_aux_lemma =>
        intro ε he
        let L := Real.sqrt T.toReal + (holderConst α S w).toReal
        have hc0 : ContinuousAt (fun r : ℝ => c*r^s) 0 := by fun_prop
        have hL0 : ContinuousAt (fun r : ℝ => L * (Real.sqrt d*r)^α) 0 :=
          continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).rpow_const (.inr hA2.1.le))
        have e1 : ∀ᶠ r in 𝓝[>] (0:ℝ), c*r^s < 1 :=
          ((hc0.eventually (gt_mem_nhds (by simp [hs]))).filter_mono nhdsWithin_le_nhds)
        have e2 : ∀ᶠ r in 𝓝[>] (0:ℝ), L*(Real.sqrt d*r)^α < ε/2 :=
          ((hL0.eventually (gt_mem_nhds (by simp [Real.zero_rpow hA2.1.ne']; positivity))).filter_mono nhdsWithin_le_nhds)
        have ep : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
        obtain ⟨r,hr,h1,h2⟩ := (ep.and (e1.and e2)).exists
        refine ⟨r,hr,h1.le,?_⟩
        filter_upwards [eventually_ge_atTop 1] with m hm z x y hx hy hxr hyr
        have hV : holderConst α S (v m) ≠ ⊤ := by
          intro ht
          have hh := (hv m hm).trans_lt hT
          simp [ht] at hh
        have hvs := ENNReal.toReal_mono hT.ne (hv m hm)
        rw [ENNReal.toReal_pow] at hvs
        have hbound := Real.le_sqrt_of_sq_le hvs
        have hdxy := h_cube_dist r hr z x y hxr hyr
        rw [dist_eq_norm] at hdxy
        have h1' := osc S (v m) hV.lt_top x y hx hy _ hdxy
        have h2' := osc S w hw x y hx hy _ hdxy
        have h3 := abs_sub (v m x-v m y) (w x-w y)
        rw [show (v m x-w x)-(v m y-w y) = (v m x-v m y)-(w x-w y) by ring]
        apply h3.trans
        apply (add_le_add h1' h2').trans
        rw [←add_mul]
        apply le_trans _ h2.le
        exact mul_le_mul_of_nonneg_right (add_le_add hbound le_rfl) (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr.le) _)
    have pr := hA1.2.2.2.1
    have pb := hA1.2.2.2.2.1
    letI : IsProbabilityMeasure μr := pr
    letI : IsProbabilityMeasure μb := pb
    have frequency (D : Set (Rd d)) (hmD : MeasurableSet D) (hD : 0 < μr.real D) :
        ∀ᵐ ω ∂P, ∀ᶠ (m : ℕ) in atTop, (m:ℝ) * (μr.real D / 2) ≤
          ∑ i, D.indicator (fun _ => (1:ℝ)) (XR m ω i) := by
      clear * - hmD hD hX pr pb
      as_aux_lemma =>
        classical
        letI : IsProbabilityMeasure μr := pr
        letI : IsProbabilityMeasure μb := pb
        let a := μr.real D
        let V := D.indicator (fun _ => (1:ℝ))
        let F := fun y => a - V y
        have vm : Measurable V := measurable_const.indicator hmD
        have fm : Measurable F := measurable_const.sub vm
        have vI : Integrable V μr := (integrable_const _).indicator hmD
        have mean : ∫ y, V y ∂μr = a := by simp [V,integral_indicator hmD,a]
        have ha1 : a ≤ 1 := by simpa [a] using measureReal_mono (μ := μr) (Set.subset_univ D)
        have mg : ProbabilityTheory.HasSubgaussianMGF F 1 μr := by
          have hmg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
            (a := (-1:ℝ)) (b := 1) fm.aemeasurable (Eventually.of_forall fun y => by
              by_cases hy : y ∈ D <;> simp [F,V,hy,Set.mem_Icc] <;> constructor <;> linarith only [hD,ha1])
            (by dsimp [F]; rw [integral_sub (integrable_const _) vI,mean]; simp)
          convert hmg using 1 <;> norm_num
        let Bad (m : ℕ) := {xs : Fin m → Rd d | (m:ℝ)*a/2 ≤ ∑ i, F (xs i)}
        have badM (m) : MeasurableSet (Bad m) := measurableSet_le measurable_const
          (Finset.measurable_fun_sum _ (fun i _ => fm.comp (measurable_pi_apply i)))
        have bnd (m : ℕ) (hm : 1 ≤ m) :
            P ((XR m) ⁻¹' Bad m) ≤ ENNReal.ofReal (Real.exp ((m:ℝ)*(-a^2/8))) := by
          have hm' : (0:ℝ) < m := by exact_mod_cast hm
          let Q := Measure.pi (fun _ : Fin m => μr)
          have indep := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => μr)
            (X := fun _ => F) (fun _ => fm.aemeasurable)
          have subG (i : Fin m) : ProbabilityTheory.HasSubgaussianMGF (fun x : Fin m → Rd d => F (x i)) 1 Q := by
            have mp := measurePreserving_eval (fun _ : Fin m => μr) i
            exact ProbabilityTheory.HasSubgaussianMGF.of_map (Y := Function.eval i) (X := F) mp.measurable.aemeasurable (mp.map_eq.symm ▸ mg)
          have hb := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun indep (s := Finset.univ)
            (fun i _ => subG i) (show 0 ≤ (m:ℝ)*a/2 by positivity)
          have ex : -((m:ℝ)*a/2)^2 / (2*(m:ℝ)) = (m:ℝ)*(-a^2/8) := by field_simp; ring
          have hb' : Q.real (Bad m) ≤ Real.exp ((m:ℝ)*(-a^2/8)) := by
            simpa [Bad,Q,ex] using hb
          obtain ⟨hj,hmap⟩ := hX m hm
          have eq : P.map (XR m) = Q := by
            simpa [Q,Function.comp_def,hmap] using (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hj).symm
          rw [← Measure.map_apply_of_aemeasurable hj.fst (badM _),eq,← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hb'
        let E := fun m => if 1 ≤ m then (XR m) ⁻¹' Bad m else ∅
        have eb (m : ℕ) : P (E m) ≤ ENNReal.ofReal (Real.exp ((m:ℝ)*(-a^2/8))) := by
          by_cases hm : 1 ≤ m
          · simpa [E,hm] using bnd m hm
          · simp [E,hm]
        have sm := Real.summable_exp_nat_mul_iff.mpr (show -a^2/8 < 0 by exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hD)) (by norm_num))
        filter_upwards [MeasureTheory.ae_eventually_notMem ((ENNReal.tsum_le_tsum eb).trans_lt sm.tsum_ofReal_lt_top).ne] with ω hω
        filter_upwards [hω,eventually_ge_atTop 1] with m hm hm1
        have hh : (∑ i, (a - V (XR m ω i))) < (m:ℝ)*a/2 := by
          simpa [E,hm1,Bad,F,not_le] using hm
        rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
        change (m:ℝ)*(a/2) ≤ ∑ i, V (XR m ω i)
        linarith only [hh]
    have allpart (r : ℚ) : ∀ᵐ ω ∂P, ∀ (hr : 0 < (r:ℝ)) (hc : cr*(r:ℝ)^d ≤ 1),
        ∃ (n : ℕ) (S : Fin n → Set (Rd d)) (z : Fin n → Rd d),
          (⋃ i, S i) = U ∧ (∀ i, S i ⊆ cube (z i) r) ∧
          ∀ᶠ (m : ℕ) in atTop, ∀ i, (m:ℝ)*(cr*(r:ℝ)^d/2) ≤
            ∑ j, (S i).indicator (fun _ => (1:ℝ)) (XR m ω j) := by
      by_cases hr : 0 < (r:ℝ)
      · by_cases hc : cr*(r:ℝ)^d ≤ 1
        · obtain ⟨n,S,z,meas,_,hu,cell⟩ := partR r hr hc
          have mass (i) : cr*(r:ℝ)^d ≤ μr.real (S i) := by
            simpa [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ cr*(r:ℝ)^d)] using
              ENNReal.toReal_mono (measure_ne_top μr _) (cell i).2.2
          have each (i) := frequency (S i) (meas i) ((show 0 < cr*(r:ℝ)^d by positivity).trans_le (mass i))
          filter_upwards [ae_all_iff.mpr each] with ω hω _ _
          refine ⟨n,S,z,hu,fun i => (cell i).2.1,?_⟩
          filter_upwards [Filter.eventually_all.mpr hω] with m hm i
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mass i) (by norm_num)) (Nat.cast_nonneg _)).trans (hm i)
        · exact Eventually.of_forall fun _ _ h => (hc h).elim
      · exact Eventually.of_forall fun _ h => (hr h).elim
    let C₀ := 3*(Cr/cr*Real.sqrt d^d)
    have cp : 0 < C₀ := by dsimp [C₀]; positivity
    let J := max A (B*(K₁^p)⁻¹)
    have wbound (m : ℕ) (hm : 1 ≤ m) : max (lrR m) (lbR m) ≤
        (|K| * J/C₀)*(m:ℝ)^p := by
      as_aux_lemma =>
        let C := constCm d cr Cr cb Cb m (mb m)
        have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
        have mc : C₀ ≤ C := by
          dsimp [C₀,C,constCm]
          gcongr
          apply le_trans _ (le_max_left _ _)
          exact le_mul_of_one_le_right (by positivity) (by simpa using Real.sqrt_le_sqrt hm')
        have Cp := cp.trans_le mc
        let X := (m:ℝ)^p
        let Y := (mb m:ℝ)^(-α/((d:ℝ)-1))
        have hx : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have ry : Y ≤ (K₁^p)⁻¹*X := rates m hm
        have up := upper m hm
        change max _ _ ≤ K*max (A/C*X) (B/C*Y) at up
        have jm : A ≤ J := le_max_left _ _
        have cm : C*max (lrR m) (lbR m) ≤ |K| * J*X := by
          have hi := up.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
            ((by positivity : 0 ≤ A/C*X).trans (le_max_left _ _)))
          apply (mul_le_mul_of_nonneg_left hi Cp.le).trans
          rw [mul_left_comm,mul_max_of_nonneg _ _ Cp.le,←mul_assoc,←mul_assoc C,
            mul_div_cancel₀ A Cp.ne',mul_div_cancel₀ B Cp.ne',mul_assoc (abs K) J X]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply max_le (mul_le_mul_of_nonneg_right jm hx)
          exact (mul_le_mul_of_nonneg_left ry Bp.le).trans
            (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
        rw [div_mul_eq_mul_div,le_div_iff₀ cp,mul_comm]
        exact (mul_le_mul_of_nonneg_right mc ((weights m hm).1.1.le.trans (le_max_left _ _))).trans cm
    have Xlim : Tendsto (fun m : ℕ => (m:ℝ)^p) atTop (𝓝 0) := by
      simpa [p,neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop (div_pos hA2.1 ds)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ae_all_iff.mpr allpart] with ω parts
    obtain ⟨SR,hSR,hsemi⟩ := seminorms ω
    obtain ⟨R,B₀,hrf,hbf,hcmp⟩ := cmp ω
    let Δ (m : ℕ) (x : Rd d) := Lop (h m ω) x - f x
    let emp (m : ℕ) := lr/(m:ℝ) * ∑ j, Δ m (XR m ω j)^2
    have bound (m : ℕ) (hm : 1 ≤ m) : emp m ≤ ((|K| * J/C₀)*(R.toReal^2+B₀.toReal^2))*(m:ℝ)^p := by
      as_aux_lemma =>
        have po := (weights m hm)
        have emp0 : 0 ≤ emp m := mul_nonneg (div_nonneg hl.1.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have lo : emp m ≤ pinnLossEmp Lop Bop f g lr lb (XR m ω) (XB m ω) (h m ω) :=
          le_add_of_nonneg_right (mul_nonneg (div_nonneg hl.2.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have le := ((ENNReal.ofReal_le_ofReal lo).trans
          (show ENNReal.ofReal (pinnLossEmp Lop Bop f g lr lb (XR m ω) (XB m ω) (h m ω)) ≤
            holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) from le_self_add.trans le_self_add)).trans (hcmp m hm)
        have num := ENNReal.toReal_mono (by finiteness) le
        rw [ENNReal.toReal_ofReal emp0, ENNReal.toReal_add (by finiteness) (by finiteness)] at num
        simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal po.1.1.le,ENNReal.toReal_ofReal po.2.le] at num
        have wb := wbound m hm
        exact num.trans ((add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans wb) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans wb) (sq_nonneg _))).trans_eq (by ring))
    have modl := modulus U cr d (by omega) (fun m => Lop (h m ω)) f (dataHolder hA2.2.2.1) SR hSR hsemi
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    obtain ⟨r,hr,hc,ho⟩ := modl ε he
    obtain ⟨s,hsp,hsr⟩ := exists_rat_btwn hr
    have lepow := pow_le_pow_left₀ hsp.le hsr.le d
    obtain ⟨n,S,z,hu,sub,cnt⟩ := parts s hsp ((mul_le_mul_of_nonneg_left lepow hcr.le).trans hc)
    let v := cr*(s:ℝ)^d/2
    let t := (ε/2)^2
    have vt : 0 < lr*v*t := by dsimp [v,t]; have := hl.1; positivity
    have bl := Xlim.const_mul ((|K| * J/C₀)*(R.toReal^2+B₀.toReal^2))
    rw [mul_zero] at bl
    filter_upwards [cnt,ho,eventually_ge_atTop 1,bl.eventually (gt_mem_nhds vt)] with m hc' hos hm hb x hx
    by_contra! bad
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hu ▸ hx)
    have subU : S i ⊆ U := hu ▸ Set.subset_iUnion S i
    have cubeR y (hy : y ∈ S i) : y ∈ cube (z i) r := fun j => ((sub i hy) j).trans (by linarith only [hsr])
    have lower (j : Fin m) : (S i).indicator (fun _ => (1:ℝ)) (XR m ω j) * t ≤ Δ m (XR m ω j)^2 := by
      by_cases hy : XR m ω j ∈ S i
      · have near := hos (z i) x _ hx (subU hy) (cubeR x hi) (cubeR _ hy)
        have large : ε ≤ |Δ m x| := by simpa [Δ,Real.dist_eq,abs_sub_comm] using bad
        have tri := abs_sub_le (Δ m x) (Δ m (XR m ω j)) 0
        simp only [sub_zero] at tri
        change |Δ m x-Δ m (XR m ω j)| ≤ ε/2 at near
        have yy : ε/2 ≤ |Δ m (XR m ω j)| := by linarith only [large,near,tri]
        simpa [hy,t] using (sq_le_sq₀ (half_pos he).le (abs_nonneg _)).2 yy
      · simp [hy,sq_nonneg]
    have big : (m:ℝ)*v*t ≤ ∑ j, Δ m (XR m ω j)^2 := (mul_le_mul_of_nonneg_right (hc' i) (show 0 ≤ t from sq_nonneg _)).trans
      (by rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun j _ => lower j))
    have small := (bound m hm).trans_lt hb
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have mass := mul_le_mul_of_nonneg_left big (div_nonneg hl.1.le hm'.le)
    change lr/m*((m:ℝ)*v*t) ≤ emp m at mass
    have eq : lr/m*((m:ℝ)*v*t) = lr*v*t := by field_simp
    exact (not_le_of_gt small) (eq ▸ mass)

end PINNConvergence.AetherEnergy
end

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d : ℕ} (hd : 2 ≤ d) (U : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ)
    (hA1 : DataDistAssumption U (frontier U) μr μb cr Cr cb Cb)
    (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ) (e f g : Rd d → ℝ)
    (lam0 Lam v : ℝ) (hA3 : EllipticAssumption α U a b c e f g lam0 Lam v)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0)
    (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
    {Smp : Type*} [MeasurableSpace Smp] (P : Measure Smp) [IsProbabilityMeasure P]
    (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
    (hX : IsIIDSampling P μr μb mb XR XB)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (H : ℕ → Smp → Set (Rd d → ℝ))
    (hA2 : NetClassAssumption σ 2 α U (frontier U) (ellipticOp a b c e) id f g lr lb mb XR XB H)
    (h : ℕ → Smp → Rd d → ℝ)
    (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ H m ω ∧ ∀ h' ∈ H m ω,
      holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) (h m ω) ≤
        holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) h')
    (hbc : ∀ m : ℕ, 1 ≤ m → ∀ ω, ∀ x ∈ frontier U, h m ω x = g x) :
    ∀ u, IsClassicalSol U a b c e f g u →
      ∀ᵐ ω ∂P, Tendsto (fun m => h1DistSq U (h m ω) u) atTop (𝓝 0) := by
  classical
  have regularity (m : ℕ) (hm : 1 ≤ m) (ω : Smp) :
      ContDiffOn ℝ 2 (h m ω) U ∧ ContinuousOn (h m ω) (closure U) ∧
      IsHolderCk 0 α U (ellipticOp a b c e (h m ω)) ∧
      IsHolderCk 0 α (frontier U) (h m ω) := by
    obtain ⟨_,hu,hc,hr,hb⟩ := hA2.2.2.2.2.1 m ω _ (hmin m hm ω).1
    exact ⟨hu.1,hc.1.continuousOn,hr,hb⟩
  classical
  have defects := PINNConvergence.AetherEnergy.residual hd U (frontier U) μr μb cr Cr cb Cb hA1 α 2 (ellipticOp a b c e) id f g lr lb hl mb hmb hrate lrR lbR hR P XR XB hX σ hσ H hA2 h hmin
  have hU := hA1.1.1
  have pd_prod (i : Fin d) (p q : Rd d → ℝ) (x : Rd d)
      (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
      pd i (fun y => p y*q y) x = p x * pd i q x + q x * pd i p x := by
    simp [pd, fderiv_fun_mul hp hq]
  have pd_sum {n : ℕ} (i : Fin d) (p : Fin n → Rd d → ℝ) (x : Rd d)
      (hp : ∀ j, DifferentiableAt ℝ (p j) x) :
      pd i (fun y => ∑ j, p j y) x = ∑ j, pd i (p j) x := by
    simp [pd,fderiv_fun_sum (fun j _ => hp j)]
  have flux (i : Fin d) (a : Fin d → Rd d → ℝ) (b u : Rd d → ℝ) (x : Rd d)
      (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hb : DifferentiableAt ℝ b x)
      (hu : DifferentiableAt ℝ u x) (hh : ∀ j, DifferentiableAt ℝ (pd j u) x) :
      pd i (fun y => ∑ j, a j y * pd j u y + b y * u y) x =
        (∑ j, (a j x * pd i (pd j u) x + pd j u x * pd i (a j) x)) +
        (b x * pd i u x + u x * pd i b x) := by
    as_aux_lemma =>
      have h j := (ha j).mul (hh j)
      have sumdiff := DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ => h j)
      change fderiv ℝ _ x _ = _
      erw [fderiv_fun_add sumdiff (hb.mul hu),ContinuousLinearMap.add_apply]
      change pd i (fun y => ∑ j, a j y * pd j u y) x + pd i (fun y => b y*u y) x = _
      erw [pd_sum _ (fun j y => a j y * pd j u y) _ h,pd_prod _ _ _ _ hb hu]
      simp_rw [pd_prod _ _ _ _ (ha _) (hh _)]
  have expansion (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e u : Rd d → ℝ) (x : Rd d) (hx : x ∈ U)
      (hs : ∀ y ∈ U, ∀ i j, a i j y = a j i y)
      (ha : ∀ i j, DifferentiableAt ℝ (a i j) x)
      (hb : ∀ i, DifferentiableAt ℝ (b i) x) (hu : DifferentiableAt ℝ u x)
      (hh : ∀ j, DifferentiableAt ℝ (pd j u) x) :
      ellipticOp a b c e u x =
        (∑ i, ∑ j, a i j x * pd i (pd j u) x) +
        (∑ i, btilde a b c i x * pd i u x) + ctilde b e x * u x := by
    as_aux_lemma =>
      have symm i j : pd i (a i j) x = pd i (a j i) x := by
        have eqn : a i j =ᶠ[𝓝 x] a j i :=
          Filter.mem_of_superset (hU.2.1.mem_nhds hx) (fun y hy => hs y hy i j)
        exact congrArg (fun L : Rd d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) eqn.fderiv_eq
      have swap : (∑ i, ∑ j, pd j u x * pd i (a i j) x) =
          ∑ j, (∑ i, pd i (a j i) x) * pd j u x := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [symm i j, mul_comm]
      unfold ellipticOp btilde ctilde
      simp_rw [flux _ _ _ _ _ (ha _) (hb _) hu hh]
      simp only [Finset.sum_add_distrib, add_mul]
      rw [swap, Finset.sum_mul (s := Finset.univ) (f := fun i => pd i (b i) x)]
      simp_rw [mul_comm (u x)]
      ring
  have normalForm (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e f g u : Rd d → ℝ) (Lam : ℝ) (H : EllipticAssumption α U a b c e f g lam0 Lam v)
      (hu : ContDiffOn ℝ 2 u U) (x : Rd d) (hx : x ∈ U) :
      ellipticOp a b c e u x =
        (∑ i, ∑ j, a i j x * pd i (pd j u) x) +
        (∑ i, btilde a b c i x * pd i u x) + ctilde b e x * u x := by
    as_aux_lemma =>
      obtain ⟨_, _, _, _, hs, _, _, ha, hb, _⟩ := H
      have nh := hU.2.1.mem_nhds hx
      have hu' := hu.contDiffAt nh
      apply expansion a b c e u x hx hs
      · exact fun i j => (((ha i j).1).contDiffAt nh).differentiableAt (by norm_num)
      · exact fun i => (((hb i).1).contDiffAt nh).differentiableAt (by norm_num)
      · exact hu'.differentiableAt (by norm_num)
      · intro j
        have hd' : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu'.fderiv_right (by norm_num)
        exact (hd'.clm_apply (g := fun _ => EuclideanSpace.single j 1) contDiffAt_const).differentiableAt (by norm_num)
  have normBound (j : ℕ) (v₀ : Rd d → ℝ) (x : Rd d) (hx : x ∈ U)
      (hv₀ : supNorm U (iteratedFDerivWithin ℝ j v₀ U) < ⊤) :
      ‖iteratedFDerivWithin ℝ j v₀ U x‖ ≤ (supNorm U (iteratedFDerivWithin ℝ j v₀ U)).toReal := by
    have ht : ‖iteratedFDerivWithin ℝ j v₀ U x‖ₑ ≤ supNorm U (iteratedFDerivWithin ℝ j v₀ U) :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    simpa using ENNReal.toReal_mono hv₀.ne ht
  obtain ⟨_,_,hθ,hell,hsym,hc₀,_,ha₀,hb₀,_⟩ := id hA3
  let N (j : ℕ) (w : Rd d → ℝ) := (supNorm U (iteratedFDerivWithin ℝ j w U)).toReal
  let D (i : Fin d) := (∑ j, N 1 (a i j)) + N 0 (b i) + N 0 (c i)
  have drift (x : Rd d) (hx : x ∈ U) (i : Fin d) : |-(btilde a b c i x)| ≤ ∑ i, D i := by
    as_aux_lemma =>
      have bnd j : |pd j (a i j) x| ≤ N 1 (a i j) := by
        have ht := normBound 1 (a i j) x hx ((ha₀ i j).2.1 1 le_rfl)
        rw [iteratedFDerivWithin_of_isOpen _ hU.2.1 hx,norm_iteratedFDeriv_one] at ht
        have hn := (fderiv ℝ (a i j) x).le_opNorm (EuclideanSpace.single j (1 : ℝ))
        simp only [EuclideanSpace.norm_single,norm_one,mul_one] at hn
        exact hn.trans ht
      have hb' := normBound 0 (b i) x hx ((hb₀ i).2.1 0 (by decide))
      have hc' := normBound 0 (c i) x hx ((hc₀ i).2.1 0 le_rfl)
      rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hb' hc'
      rw [abs_neg]
      have hnD (j : Fin d) : 0 ≤ D j := add_nonneg (add_nonneg
        (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      refine le_trans ?_ (Finset.single_le_sum (f := D) (fun j _ => hnD j) (Finset.mem_univ i))
      unfold btilde D
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
        ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => bnd j)) hb')) hc')
  let A' := fun x i j => a i j x
  let B' := fun x i => -(btilde a b c i x)
  let C' := fun x => -(ctilde b e x)
  let A := fun x => EllipticPdes.Classical.matrixCLM (A' x)
  let B := fun x => (WithLp.toLp 2 (B' x) : Rd d)
  let L := EllipticPdes.Classical.nondivOperator A B C'
  have link (s : Rd d → ℝ) (hs : ContDiffOn ℝ 2 s U) (x) (hx : x ∈ U) :
      L s x = -ellipticOp a b c e s x := by
    change EllipticPdes.Classical.nondivOperator _ _ _ _ _ = _
    rw [← EllipticPdes.Classical.nondivOp_eq_of_contDiffOn (a := A') (b := B') hU.2.1 hs hx,
      normalForm α a b c e f g s Lam hA3 hs x hx]
    change -(∑ i, ∑ j, a i j x * pd i (pd j s) x) + (∑ i, -btilde a b c i x * pd i s x) +
      -ctilde b e x*s x = _
    simp only [neg_mul,Finset.sum_neg_distrib]
    ring
  let T := max (∑ i, D i) 0
  have coord x hx i : |B' x i| ≤ T := (drift x hx i).trans (le_max_left _ _)
  obtain ⟨ha,dir,hdir,htransport⟩ := EllipticPdes.Classical.euclid_data (by omega : 0 < d) (a := A') hθ hsym hell coord
  let t := (T+1)/lam0
  have ht : 0 < t := div_pos (by have := le_max_right (∑ i, D i) 0; dsimp [T]; linarith) hθ
  let V := EllipticPdes.Classical.expInner t dir
  have vreg : ContDiff ℝ 2 V := EllipticPdes.Classical.contDiff_expInner _ _
  have compact := hU.1.isCompact_closure
  have ne := hU.2.2.nonempty.mono subset_closure
  obtain ⟨xm,hxm,hlo⟩ := compact.exists_isMinOn ne vreg.continuous.continuousOn
  obtain ⟨xM,hxM,hhi⟩ := compact.exists_isMaxOn ne vreg.continuous.continuousOn
  let M := V xM + 1
  let W := fun x => M - V x
  have wreg : ContDiff ℝ 2 W := contDiff_const.sub vreg
  have wlo (x) (hx : x ∈ closure U) : 1 ≤ W x := by
    have hh : V x ≤ V xM := hhi hx
    dsimp only [W,M]; linarith only [hh]
  have whi x : W x ≤ M := sub_le_self _ (EllipticPdes.Classical.expInner_pos _ _ _).le
  let k := t * V xm
  have hk : 0 < k := mul_pos ht (EllipticPdes.Classical.expInner_pos _ _ _)
  have wl x (hx : x ∈ U) : k ≤ L W x := by
    change _ ≤ EllipticPdes.Classical.nondivOperator A B C' (fun y => M - V y) x
    rw [EllipticPdes.Classical.nondivOperator_sub A B C' (contDiffAt_const (c := M)) vreg.contDiffAt,
      EllipticPdes.Classical.nondivOperator_const, EllipticPdes.Classical.nondivOperator_expInner]
    have h1 : lam0 ≤ @inner ℝ _ _ dir (A x dir) := by simpa [real_inner_comm,A] using ha.le_inner_self hx hdir
    have h2 : @inner ℝ _ _ dir (B x) ≤ T := by simpa [real_inner_comm,B] using htransport x hx
    have htθ : t * lam0 = T+1 := div_mul_cancel₀ _ hθ.ne'
    have hn : -(t^2 * @inner ℝ _ _ dir (A x dir)) + t * @inner ℝ _ _ dir (B x) ≤ -t := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg t),mul_le_mul_of_nonneg_left h2 ht.le,
        congrArg (fun z : ℝ => t*z) htθ]
    have hv : V xm ≤ V x := hlo (subset_closure hx)
    have hc : 0 ≤ C' x := neg_nonneg.mpr (hct x hx)
    have hw := wlo x (subset_closure hx)
    change _ ≤ C' x*M - (_ + C' x)*V x
    dsimp only [k]
    dsimp only [W] at hw
    nlinarith only [mul_le_mul_of_nonneg_right hn (EllipticPdes.Classical.expInner_pos t dir x).le,
      mul_le_mul_of_nonneg_left hv ht.le,mul_nonneg hc (show 0 ≤ M - V x by linarith only [hw])]
  have upper (s z : Rd d → ℝ) (hs : ContDiffOn ℝ 2 s U) (hz : ContDiffOn ℝ 2 z U)
      (sc : ContinuousOn s (closure U)) (zc : ContinuousOn z (closure U))
      (δ : ℝ) (hp : 0 ≤ δ) (hi : ∀ x ∈ U, L s x - L z x ≤ δ*k)
      (hb : ∀ x ∈ frontier U, s x - z x ≤ δ) (x) (hx : x ∈ closure U) :
      s x - z x ≤ δ*M := by
    let q := fun y => z y + δ*W y
    have hq : ContDiffOn ℝ 2 q U := hz.add (contDiffOn_const.mul wreg.contDiffOn)
    have qc : ContinuousOn q (closure U) := zc.add (continuousOn_const.mul wreg.continuous.continuousOn)
    have hcmp := EllipticPdes.Classical.comparison_principle (by omega : 0 < d) hU.2.1 hU.1 hU.2.2.nonempty
      (a := A') (b := B') (c := C') hθ hsym hell coord (fun y hy => neg_nonneg.mpr (hct y hy))
      hs hq sc qc (fun y hy => by
        rw [EllipticPdes.Classical.nondivOp_eq_of_contDiffOn hU.2.1 hs hy,EllipticPdes.Classical.nondivOp_eq_of_contDiffOn hU.2.1 hq hy]
        change L s y ≤ EllipticPdes.Classical.nondivOperator A B C' (fun j => z j + δ*W j) y
        rw [EllipticPdes.Classical.nondivOperator_add_smul A B C' (hz.contDiffAt (hU.2.1.mem_nhds hy)) wreg.contDiffAt]
        change L s y ≤ L z y + δ*L W y
        linarith only [hi y hy,mul_le_mul_of_nonneg_left (wl y hy) hp])
      (fun y hy => by
        change s y ≤ z y + δ*W y
        linarith only [hb y hy,mul_le_mul_of_nonneg_left (wlo y (frontier_subset_closure hy)) hp]) x hx
    change s x ≤ z x + δ*W x at hcmp
    linarith only [hcmp,mul_le_mul_of_nonneg_left (whi x) hp]
  intro u hu
  have trace_zero (m : ℕ) (hm : 1 ≤ m) (ω : Smp) :
      Set.EqOn (h m ω - u) 0 (frontier U) := by
    intro x hx
    simp [Pi.sub_apply,hbc m hm ω x hx,hu.2.2.2 x hx]
  let C₁ (i : Fin d) := N 0 (b i) + N 0 (c i)
  let C₂ := ∑ i, C₁ i ^ 2 / (2*lam0)
  have coef (x) (hx : x ∈ U) (i) : |b i x+c i x| ≤ C₁ i := by
    apply (abs_add_le ..).trans
    apply add_le_add
    · simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using
        normBound 0 (b i) x hx ((hb₀ i).2.1 0 (by decide))
    · simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using
        normBound 0 (c i) x hx ((hc₀ i).2.1 0 (by decide))
  let coeff := (2/lam0*(1+C₂)+1)*volume.real U
  filter_upwards [defects] with ω hω
  have values : TendstoUniformlyOn (fun m => h m ω) u atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have hM : 0 < M := add_pos (EllipticPdes.Classical.expInner_pos _ _ _) zero_lt_one
    let δ := ε/(2*M)
    have hp : 0 < δ := div_pos he (by positivity)
    have eq : δ*M = ε/2 := by dsimp [δ]; field_simp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hω (δ*k) (mul_pos hp hk),
      eventually_ge_atTop 1] with m hm hm1 x hx
    have reg := regularity m hm1 ω
    have ri y (hy : y ∈ U) : |L (h m ω) y - L u y| < δ*k := by
      rw [link _ reg.1 y hy,link _ hu.1 y hy,hu.2.2.1 y hy]
      rw [sub_neg_eq_add,add_comm,←sub_eq_add_neg]
      exact hm y hy
    have rb y (hy : y ∈ frontier U) : |h m ω y - u y| < δ := by
      simpa [hu.2.2.2 y hy,hbc m hm1 ω y hy] using hp
    have p := upper _ _ reg.1 hu.1 reg.2.1 hu.2.1 δ hp.le (fun y hy => (abs_le.mp (ri y hy).le).2)
      (fun y hy => (abs_le.mp (rb y hy).le).2) x (subset_closure hx)
    have q := upper _ _ hu.1 reg.1 hu.2.1 reg.2.1 δ hp.le (fun y hy => by linarith only [(abs_le.mp (ri y hy).le).1])
      (fun y hy => by linarith only [(abs_le.mp (rb y hy).le).1]) x (subset_closure hx)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [he,eq,p,q]
  have vanish : Tendsto (fun t : ℝ => ENNReal.ofReal (coeff*t^2)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.comp (show Continuous (fun t : ℝ => coeff*t^2) by fun_prop)).tendsto 0
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact False.elim ((not_lt_of_ge bot_le) hz)
  intro z hz
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hsmall⟩ := (positive.and
    ((vanish.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 ∧ ENNReal.ofReal (coeff*t^2) < z).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp values δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hω δ hδ,eventually_ge_atTop 1] with m hv hr hm
  have reg := regularity m hm ω
  let w := h m ω - u
  have hw : ContDiffOn ℝ 2 w U := reg.1.sub hu.1
  have val x (hx : x ∈ U) : |w x| ≤ δ := by simpa [w,Real.dist_eq,abs_sub_comm] using (hv x hx).le
  apply (PINNConvergence.AetherEnergy.energyEstimate hU hθ hell (fun i j => (ha₀ i j).1) (fun i => (hb₀ i).1) hct C₁ coef
    w hw (reg.2.1.sub hu.2.1) (trace_zero m hm ω) δ val ?_).trans_lt hsmall
  intro x hx
  have eq : w = fun y => h m ω y + (-1)*u y := by ext y; simp [w,sub_eq_add_neg]
  have lin := EllipticPdes.Classical.nondivOperator_add_smul A B C'
    (reg.1.contDiffAt (hU.2.1.mem_nhds hx)) (hu.1.contDiffAt (hU.2.1.mem_nhds hx)) (-1)
  have leq : L w x = L (h m ω) x + (-1)*L u x := by rw [eq]; exact lin
  rw [link w hw x hx,link _ reg.1 x hx,link u hu.1 x hx,hu.2.2.1 x hx] at leq
  have heq : ellipticOp a b c e w x = ellipticOp a b c e (h m ω) x - f x := by linarith only [leq]
  simpa [heq,Real.dist_eq,abs_sub_comm] using (hr x hx).le

end PINNConvergence
