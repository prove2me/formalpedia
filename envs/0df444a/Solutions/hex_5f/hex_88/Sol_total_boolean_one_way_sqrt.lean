-- Prove2me | solution 1 for total_boolean_one_way_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Abhishek Anand
-- created : 2026-12-03T02:32:09.339505+00:00
-- url     : https://prove2.me/submissions/98f7ca95-2841-486d-9820-4d4cfda8d298

import Theorems.hex_ca.hex_b1.Thm_one_way_pure_level_product_moment
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.SymmDiff
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option maxHeartbeats 1800000
/-
This is a subset of Rares Buhai's SumOfSquares library.
Copyright 2026 Rares Buhai. Licensed under Apache 2.0. See LICENSE.
https://github.com/raresbuhai/sos-lean/tree/5a99d854396fd0c28fbf8af0346983e46400f655

We found the proof through Lean Pool. We used the original repository
at the commit above to minimize dependencies. The 26 source files
are the import closure of Toolkit/Product/Hypercontractivity.lean.
upstream.sha256 records the original bytes. compatibility.diff
records the proof script changes for Lean 4.33.1. The declarations'
mathematical statements are preserved. Verification rebuilds the
vendored modules and replays them along with the OneWay modules.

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
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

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

-/
section
/- OneWay.Communication -/

open Finset
namespace OneWay.Communication
noncomputable section
variable {A B I Ω : Type} [Fintype I] [Fintype Ω]

structure Strategy (A B : Type) (c : ℕ) where
  encode : A → Fin (2^c)
  decode : Fin (2^c) → B → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0

def Strategy.out {c} (s : Strategy A B c) (x : A) (y : B) : ℝ :=
  bit (s.decode (s.encode x) y)

structure Law (I : Type) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def mean (p : Law I) (v : I → ℝ) : ℝ := ∑ i, p.w i * v i

theorem mean_const (p : Law I) (r : ℝ) : mean p (fun _ => r) = r := by
  simp [mean, ← Finset.sum_mul, p.total]

theorem mean_mono (p : Law I) {v w : I → ℝ} (h : ∀ i, v i ≤ w i) :
    mean p v ≤ mean p w :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i))

theorem mean_sub (p : Law I) (v w : I → ℝ) :
    mean p (fun i => v i - w i) = mean p v - mean p w := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_swap (p : Law I) (r : Law Ω) (v : I → Ω → ℝ) :
    mean p (fun i => mean r (v i)) = mean r (fun j => mean p (fun i => v i j)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

structure Protocol (A B Ω : Type) [Fintype Ω] (c : ℕ) where
  coins : Law Ω
  run : Ω → Strategy A B c

def Protocol.accept {c} (P : Protocol A B Ω c) (x : A) (y : B) : ℝ :=
  mean P.coins (fun w => (P.run w).out x y)

def Protocol.correct {c} (P : Protocol A B Ω c) (f : A → B → Bool) (e : ℝ) : Prop :=
  ∀ x y, |P.accept x y - bit (f x y)| ≤ e

def gap (p : Law I) (x : I → A) (y z : I → B) (t : A → B → ℝ) :=
  mean p (fun i => t (x i) (y i) - t (x i) (z i))

theorem gap_mix {c} (P : Protocol A B Ω c) (p : Law I) (x : I → A) (y z : I → B) :
    gap p x y z P.accept = mean P.coins (fun w => gap p x y z (P.run w).out) := by
  unfold gap Protocol.accept
  simp_rw [← mean_sub]
  exact mean_swap _ _ _

theorem randomized_lower_bound {c} (f : A → B → Bool) (P : Protocol A B Ω c)
    (p : Law I) (x : I → A) (y z : I → B) (δ e : ℝ)
    (mix : ∀ s : Strategy A B c, gap p x y z s.out ≤ δ)
    (labels : δ + 2*e < gap p x y z (fun a b => bit (f a b))) :
    ¬ P.correct f e := by
  intro h
  have up : gap p x y z P.accept ≤ δ := by
    rw [gap_mix]
    exact (mean_mono P.coins (fun j => mix (P.run j))).trans_eq (mean_const _ _)
  have lo : gap p x y z (fun a b => bit (f a b)) - 2*e ≤ gap p x y z P.accept := by
    unfold gap
    rw [← mean_const p (2*e), ← mean_sub]
    apply mean_mono
    intro i
    have h1 := (abs_le.mp (h (x i) (y i))).1
    have h2 := (abs_le.mp (h (x i) (z i))).2
    dsimp
    linarith
  linarith

end
end OneWay.Communication

end
section
/- OneWay.Prune -/

open scoped BigOperators

namespace OneWay.Prune

variable {Ω ι K : Type*} [DecidableEq Ω] [DecidableEq ι]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mass (w : Ω → K) (A : Finset Ω) : K := ∑ x ∈ A, w x

omit [DecidableEq Ω] in
theorem mono (w : Ω → K) (hw : ∀ x, 0 ≤ w x)
    {A B : Finset Ω} (h : A ⊆ B) : mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem increment (w : Ω → K) (A B : Finset Ω) :
    mass w (A ∪ B) = mass w (A \ B) + mass w B := by
  unfold mass
  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]

theorem union_bound (v : Ω → K) (hv : ∀ x, 0 ≤ v x)
    (J : ι → Finset Ω) (D : Finset ι) :
    mass v (D.biUnion J) ≤ ∑ i ∈ D, mass v (J i) := by
  induction D using Finset.induction_on with
  | empty => simp [mass]
  | @insert i D hi ih =>
    rw [Finset.biUnion_insert, increment, Finset.sum_insert hi]
    exact add_le_add (mono v hv Finset.sdiff_subset) ih

end OneWay.Prune

end
section
/- OneWay.Identity -/

namespace OneWay.Identity

open Polynomial
open scoped BigOperators

abbrev Form (F : Type*) (d : ℕ) := Fin (d + 1) → F
abbrev Mat (F : Type*) := Fin 4 → F
abbrev Alice (F : Type*) (a : ℕ) := Form F (2 * a) × Form F a
abbrev Bob (F : Type*) (a : ℕ) := Mat F × Form F a × Form F (2 * a)

noncomputable section
variable {F : Type*} [Field F] {a d : ℕ}

def det (g : Mat F) : F := g 0 * g 3 - g 1 * g 2

def chart (h : Form F d) : Polynomial F :=
  ∑ i : Fin (d + 1), C (h i) * X ^ i.val

def atPair (h : Form F d) (u v : F) : F :=
  ∑ i : Fin (d + 1), h i * (u ^ (d - i.val) * v ^ i.val)

def row (x y : F) : Polynomial F := C x + C y * X

def moved (g : Mat F) (h : Form F d) : Polynomial F :=
  ∑ i : Fin (d + 1), C (h i) *
    (row (g 0) (g 1) ^ (d - i.val) * row (g 2) (g 3) ^ i.val)

def target (x : Alice F a) (g : Mat F) (l : Form F a) : Polynomial F :=
  chart x.1 + chart l * moved g x.2

def errorPoly (x : Alice F a) (y : Bob F a) : Polynomial F :=
  target x y.1 y.2.1 - chart y.2.2

def test (x : Alice F a) (y : Bob F a) : Bool := by
  classical
  exact decide (det y.1 ≠ 0 ∧ y.2.1 ≠ 0 ∧ errorPoly x y = 0)

theorem test_true (x : Alice F a) (y : Bob F a) :
    test x y = true ↔ det y.1 ≠ 0 ∧ y.2.1 ≠ 0 ∧ target x y.1 y.2.1 = chart y.2.2 := by
  classical
  simp [test, errorPoly, sub_eq_zero]

theorem chart_coeff (h : Form F d) (i : Fin (d + 1)) :
    (chart h).coeff i.val = h i := by
  classical
  simp only [chart, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
  simp

theorem chart_injective : Function.Injective (chart (F := F) (d := d)) := by
  intro f g h
  funext i
  rw [← chart_coeff f i, h, chart_coeff]

theorem chart_nonzero (h : Form F d) (hh : h ≠ 0) : chart h ≠ 0 := by
  intro hz
  apply hh
  funext i
  simp [← chart_coeff h i, hz]

theorem chart_eval (h : Form F d) (z : F) :
    (chart h).eval z = atPair h 1 z := by
  simp [chart, eval_finsetSum, atPair]

theorem moved_eval (g : Mat F) (h : Form F d) (z : F) :
    (moved g h).eval z = atPair h (g 0 + g 1 * z) (g 2 + g 3 * z) := by
  simp [moved, eval_finsetSum, row, atPair]

theorem chart_degree (h : Form F d) : (chart h).natDegree ≤ d := by
  unfold chart
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ i.isLt

private theorem row_degree (x y : F) : (row x y).natDegree ≤ 1 := by
  unfold row
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)

theorem moved_degree (g : Mat F) (h : Form F d) :
    (moved g h).natDegree ≤ d := by
  unfold moved
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  have h1 := natDegree_pow_le_of_le (d - i.val) (row_degree (g 0) (g 1))
  have h2 := natDegree_pow_le_of_le i.val (row_degree (g 2) (g 3))
  have hi := i.isLt
  omega

theorem target_degree (x : Alice F a) (g : Mat F) (l : Form F a) :
    (target x g l).natDegree ≤ 2 * a := by
  apply natDegree_add_le_of_degree_le (chart_degree x.1)
  apply natDegree_mul_le.trans
  exact (Nat.add_le_add (chart_degree l) (moved_degree g x.2)).trans_eq (two_mul a).symm

theorem error_degree (x : Alice F a) (y : Bob F a) :
    (errorPoly x y).natDegree ≤ 2 * a := by
  exact (natDegree_sub_le _ _).trans
    (max_le (target_degree x y.1 y.2.1) (chart_degree y.2.2))

def plant (x : Alice F a) (g : Mat F) (l : Form F a) : Form F (2 * a) :=
  fun i => (target x g l).coeff i.val

theorem chart_plant (x : Alice F a) (g : Mat F) (l : Form F a) :
    chart (plant x g l) = target x g l := by
  apply Polynomial.ext
  intro i
  by_cases hi : i < 2 * a + 1
  · exact chart_coeff (plant x g l) ⟨i, hi⟩
  · have hgt : 2 * a < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((chart_degree _).trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt ((target_degree _ _ _).trans_lt hgt)]

theorem test_plant_iff (x : Alice F a) (y : Bob F a) :
    test x y = true ↔ det y.1 ≠ 0 ∧ y.2.1 ≠ 0 ∧ plant x y.1 y.2.1 = y.2.2 := by
  rw [test_true, ← chart_plant, chart_injective.eq_iff]

def valid (g : Mat F) (l : Form F a) : Prop := det g ≠ 0 ∧ l ≠ 0

theorem test_iff (x : Alice F a) (g : Mat F) (l : Form F a) (z : Form F (2 * a)) :
    test x (g, l, z) = true ↔ valid g l ∧ z = plant x g l := by
  rw [test_plant_iff]
  exact ⟨fun ⟨hg, hl, hz⟩ => ⟨⟨hg, hl⟩, hz.symm⟩,
    fun ⟨⟨hg, hl⟩, hz⟩ => ⟨hg, hl, hz.symm⟩⟩

theorem exists_valid : ∃ (g : Mat F) (l : Form F a), valid g l := by
  refine ⟨fun i => if i.val = 0 ∨ i.val = 3 then 1 else 0, fun _ => 1, ?_, ?_⟩
  · simp [det]
  · intro h
    exact one_ne_zero (congrFun h ⟨0, Nat.zero_lt_succ a⟩)

def exceptional [Fintype F] (x : Alice F a) (y : Bob F a) : Finset F := by
  classical
  exact Finset.univ.filter (fun z =>
    (chart y.2.1).eval z = 0 ∨ (errorPoly x y).eval z = 0)

theorem exceptional_card [Fintype F] (x : Alice F a) (y : Bob F a)
    (hg : det y.1 ≠ 0) (hl : y.2.1 ≠ 0) (hno : test x y = false) :
    (exceptional x y).card ≤ 3 * a := by
  classical
  have he : errorPoly x y ≠ 0 := by
    intro h
    simp [test, hg, hl, h] at hno
  have hp : chart y.2.1 * errorPoly x y ≠ 0 := mul_ne_zero (chart_nonzero _ hl) he
  calc
    _ ≤ (chart y.2.1 * errorPoly x y).natDegree := by
      apply card_le_degree_of_subset_roots
      intro z hz
      apply (mem_roots hp).mpr
      change (chart y.2.1 * errorPoly x y).eval z = 0
      rw [eval_mul, mul_eq_zero]
      exact (Finset.mem_filter.mp (show z ∈ exceptional x y from hz)).2
    _ ≤ (chart y.2.1).natDegree + (errorPoly x y).natDegree := natDegree_mul_le
    _ ≤ 3 * a := by
      have h1 := chart_degree y.2.1
      have h2 := error_degree x y
      omega

end
end OneWay.Identity

end
section
/- OneWay.Rank -/

namespace OneWay.Hankel
open Finset
variable {F : Type*} [Field F]

def row (h : ℕ → F) {m : ℕ} (v : Fin m → F) (b : ℕ) : F :=
  ∑ i, v i * h (b + i.val)

abbrev Kernel (h : ℕ → F) (m t : ℕ) :=
  {v : Fin m → F // ∀ b < t, row h v b = 0}

variable (h : ℕ → F) {m t : ℕ}

private lemma row_submul (v w : Fin m → F) (c : F) (b : ℕ) :
    row h (fun i => v i - c * w i) b = row h v b - c * row h w b := by
  simp only [row, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

private lemma row_pad (v : Fin m → F) (b : ℕ) :
    row h (Fin.snoc v 0) b = row h v b := by
  unfold row
  rw [Fin.sum_univ_castSucc]
  simp

private lemma row_shift (v : Fin m → F) (b : ℕ) :
    row h (Fin.cons 0 v) b = row h v (b + 1) := by
  unfold row
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm, Nat.add_left_comm]

private def pad (v : Kernel h m (t+1)) : Kernel h (m+1) t :=
  ⟨Fin.snoc v.val 0, fun b hb => (row_pad h _ _).trans (v.2 b (by omega))⟩

private def shift (v : Kernel h m (t+1)) : Kernel h (m+1) t :=
  ⟨Fin.cons 0 v.val, fun b hb => (row_shift h _ _).trans (v.2 (b+1) (by omega))⟩

private def zeroK : Kernel h m t := ⟨0, fun b _ => by simp [row]⟩

private def submul (v w : Kernel h m t) (c : F) : Kernel h m t :=
  ⟨fun i => v.val i - c*w.val i, fun b hb => by
    rw [row_submul, v.2 b hb, w.2 b hb, mul_zero, sub_zero]⟩

theorem boundary (hmt : m ≤ t) (v w : Kernel h (m+1) t) :
    v.val (Fin.last m) * row h w.val t = w.val (Fin.last m) * row h v.val t := by
  have key (x y : Kernel h (m+1) t) :
      (∑ i, x.val i * row h y.val (t-m+i.val)) =
        x.val (Fin.last m) * row h y.val t := by
    rw [Fin.sum_univ_castSucc]
    have e (i : Fin m) : row h y.val (t-m+i.castSucc.val) = 0 :=
      y.2 _ (by have := i.isLt; simp only [Fin.val_castSucc]; omega)
    simp only [e, mul_zero, sum_const_zero, zero_add, Fin.val_last, Nat.sub_add_cancel hmt]
  rw [← key v w, ← key w v]
  simp only [row, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.add_right_comm (t - m), mul_left_comm]

private lemma pad_iff (v : Kernel h (m+1) t) :
    (∃ u : Kernel h m (t+1), pad h u = v) ↔
    v.val (Fin.last m) = 0 ∧ row h v.val t = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨by simp [pad], (row_pad h _ _).trans (u.2 t (by omega))⟩
  · rintro ⟨hv, hw⟩
    have he : Fin.snoc (Fin.init v.val) 0 = v.val := by
      simpa only [hv] using Fin.snoc_init_self v.val
    have hrow (b : ℕ) (hb : b < t+1) : row h (Fin.init v.val) b = 0 := by
      rw [← row_pad, he]
      by_cases hbt : b = t
      · simpa [hbt] using hw
      · exact v.2 b (by omega)
    exact ⟨⟨Fin.init v.val, hrow⟩, Subtype.ext he⟩

private lemma all_zero_of_pad
    (hp : ∀ v : Kernel h (m+1) t, ∃ u, pad h u = v) :
    ∀ v : Kernel h (m+1) t, v.val = 0 := by
  have aux (n : ℕ) : ∀ (i : Fin (m+1)), m ≤ n + i.val →
      ∀ v : Kernel h (m+1) t, v.val i = 0 := by
    induction n with
    | zero =>
      intro i hi v
      have eq : i = Fin.last m := Fin.ext (by simp; omega)
      rw [eq]
      exact ((pad_iff h v).1 (hp v)).1
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · intro _ v
        exact ((pad_iff h v).1 (hp v)).1
      · intro j hj v
        obtain ⟨u, rfl⟩ := hp v
        have hs := ih j.succ (by simp at hj ⊢; omega) (shift h u)
        simpa [pad, shift] using hs
  intro v
  funext i
  exact aux m i (by omega) v

private lemma remove_boundary (hmt : m ≤ t)
    (w : Kernel h (m+1) t) (hw : ¬∃ u, pad h u = w)
    (v : Kernel h (m+1) t) :
    ∃! c : F, ∃ u, pad h u = submul h v w c := by
  have test (c : F) :
      (∃ u, pad h u = submul h v w c) ↔
      v.val (Fin.last m) = c*w.val (Fin.last m) ∧ row h v.val t = c * row h w.val t := by
    rw [pad_iff]
    simp only [submul, row_submul, sub_eq_zero]
  have col := boundary h hmt v w
  by_cases hb : w.val (Fin.last m) = 0
  · have hy : row h w.val t ≠ 0 := fun hy => hw ((pad_iff h w).2 ⟨hb, hy⟩)
    have hx : v.val (Fin.last m) = 0 := by
      rw [hb, zero_mul] at col
      exact (mul_eq_zero.mp col).resolve_right hy
    refine ⟨row h v.val t / row h w.val t, (test _).2 ?_, ?_⟩
    · exact ⟨by rw [hx, hb, mul_zero], (div_mul_cancel₀ _ hy).symm⟩
    · intro c hc
      exact (eq_div_iff hy).2 ((test c).1 hc).2.symm
  · refine ⟨v.val (Fin.last m) / w.val (Fin.last m), (test _).2 ?_, ?_⟩
    · refine ⟨(div_mul_cancel₀ _ hb).symm, ?_⟩
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hb).2
      rw [mul_comm, col]
    · intro c hc
      exact (eq_div_iff hb).2 ((test c).1 hc).1.symm

private lemma pad_inj : Function.Injective (@pad F _ h m t) := by
  intro v w he
  apply Subtype.ext
  funext i
  simpa [pad] using congrArg (fun x : Kernel h (m+1) t => x.val i.castSucc) he

private lemma extend_kernel (hmt : m ≤ t) (hn : ∃ v : Kernel h (m+1) t, v.val ≠ 0) :
    Nonempty (F × Kernel h m (t+1) ≃ Kernel h (m+1) t) := by
  classical
  obtain ⟨v, hv⟩ := hn
  obtain ⟨w, hw⟩ : ∃ w : Kernel h (m+1) t, ¬∃ u, pad h u = w := by
    by_contra! hp
    exact hv (all_zero_of_pad h hp v)
  let f (x : F × Kernel h m (t+1)) := submul h (pad h x.2) w (-x.1)
  have remove (x : F × Kernel h m (t+1)) : pad h x.2 = submul h (f x) w x.1 := by
    apply Subtype.ext
    funext i
    simp [f, submul]
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y he
    have rx := remove x
    rw [he] at rx
    have e := (remove_boundary h hmt w hw (f y)).unique ⟨_,rx⟩ ⟨_, remove y⟩
    rw [e, ← remove y] at rx
    exact Prod.ext e (pad_inj h rx)
  · intro x
    obtain ⟨c, ⟨u,hu⟩, _⟩ := remove_boundary h hmt w hw x
    refine ⟨(c,u), ?_⟩
    unfold f
    dsimp only
    rw [hu]
    apply Subtype.ext
    funext i
    simp [submul]

section Counting
variable [Fintype F]
open Classical in

noncomputable def count (m t : ℕ) := Fintype.card (Kernel h m t)

private lemma count_one : count h m t = 1 ↔ ∀ v : Kernel h m t, v.val = 0 := by
  classical
  rw [count, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨x, hx⟩ v
    exact congrArg Subtype.val ((hx v).trans (hx (zeroK h)).symm)
  · intro hx
    exact ⟨zeroK h, fun v => Subtype.ext (hx v)⟩

theorem count_step (hmt : m ≤ t) (hne : count h (m+1) t ≠ 1) :
    count h (m+1) t = Fintype.card F * count h m (t+1) := by
  classical
  have hn : ∃ v : Kernel h (m+1) t, v.val ≠ 0 := by
    by_contra! hz
    exact hne ((count_one h).2 hz)
  obtain ⟨e⟩ := extend_kernel h hmt hn
  unfold count
  rw [← Fintype.card_congr e, Fintype.card_prod]

private lemma count_one_prev (hz : count h (m+1) t = 1) :
    count h m (t+1) = 1 := by
  apply (count_one h).2
  intro u
  have ha := (count_one h).1 hz (pad h u)
  funext i
  simpa [pad] using congrFun ha i.castSucc

theorem count_formula (m : ℕ) : ∀ t : ℕ, m ≤ t+1 →
    ∃ r ≤ m, ∀ j ≤ m, count h j (m+t-j) = (Fintype.card F)^(j-r) := by
  induction m with
  | zero =>
    intro t _
    refine ⟨0, by omega, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst j
    simp only [Nat.sub_self, pow_zero]
    exact (count_one h).2 (fun _ => funext (fun i => Fin.elim0 i))
  | succ m ih =>
    intro t hmt
    obtain ⟨r, hr, hj⟩ := ih (t+1) (by omega)
    have prev : count h m (t+1) = (Fintype.card F)^(m-r) := by
      simpa using hj m (by omega)
    by_cases hz : count h (m+1) t = 1
    · have he : m = r := by
        by_contra hh
        have lt := Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) (show 0 < m-r by omega)
        rw [pow_zero, ← prev, count_one_prev h hz] at lt
        omega
      subst r
      refine ⟨m+1, by omega, fun j hle => ?_⟩
      rw [Nat.sub_eq_zero_of_le hle, pow_zero]
      by_cases eq : j = m+1
      · subst j
        simpa using hz
      · have hle' : j ≤ m := by omega
        rw [show m+1+t-j=m+(t+1)-j by omega, hj j hle', Nat.sub_eq_zero_of_le hle', pow_zero]
    · refine ⟨r, by omega, fun j hle => ?_⟩
      by_cases eq : j = m+1
      · subst j
        rw [show m+1+t-(m+1)=t by omega, count_step h (by omega) hz, prev,
          show m+1-r=(m-r)+1 by omega, pow_succ, Nat.mul_comm]
      · rw [show m+1+t-j=m+(t+1)-j by omega]
        exact hj j (by omega)

theorem minimal_support {r : ℕ} (hr : r < m) (hmt : m ≤ t)
    (hrank : count h m t = Fintype.card F ^ (m-r)) :
    (∀ j ≤ r, ∀ v : Kernel h j (m+t-j), v.val = 0) ∧
    ∃ w : Kernel h (r+1) (m+t-(r+1)), w.val ≠ 0 ∧
      ∀ v : Kernel h (r+1) (m+t-(r+1)), ∃ c : F, v.val = fun i => c*w.val i := by
  classical
  obtain ⟨s, hs, hs'⟩ := count_formula h m t (by omega)
  have e : m-r = m-s := by
    have ee : Fintype.card F ^ (m-r) = Fintype.card F ^ (m-s) := by
      simpa [hrank] using hs' m (by omega)
    rcases lt_trichotomy (m-r) (m-s) with hlt | eq | hgt
    · exact False.elim ((Nat.pow_lt_pow_right Fintype.one_lt_card hlt).ne ee)
    · exact eq
    · exact False.elim ((Nat.pow_lt_pow_right Fintype.one_lt_card hgt).ne ee.symm)
  have he : s = r := by omega
  subst s
  have hz (j : ℕ) (hj : j ≤ r) : ∀ v : Kernel h j (m+t-j), v.val = 0 := by
    apply (count_one h).1
    rw [hs' j (by omega), Nat.sub_eq_zero_of_le hj, pow_zero]
  refine ⟨hz, ?_⟩
  let l := m+t-(r+1)
  have nz : count h (r+1) l ≠ 1 := by
    rw [show l = m+t-(r+1) from rfl, hs' (r+1) (by omega),
      show r+1-r=1 by omega, pow_one]
    exact Fintype.one_lt_card.ne'
  obtain ⟨w,hw⟩ : ∃ w : Kernel h (r+1) l, w.val ≠ 0 := by
    by_contra! hnon
    exact nz ((count_one h).2 hnon)
  have null (u : Kernel h r (l+1)) : (pad h u).val = 0 := by
    have hz' : ∀ v : Kernel h r (l+1), v.val = 0 := by
      rw [show l+1=m+t-r by dsimp [l]; omega]
      exact hz r (by omega)
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [pad]
    · intro j
      simp [pad, hz' u]
  refine ⟨w, hw, fun v => ?_⟩
  have hn : ¬∃ u, pad h u = w := by
    rintro ⟨u, rfl⟩
    exact hw (null u)
  obtain ⟨c,⟨u,hu⟩,_⟩ := remove_boundary h (by dsimp [l]; omega) w hn v
  refine ⟨c, funext fun i => ?_⟩
  have hx := congrFun (null u) i
  rw [hu] at hx
  exact sub_eq_zero.mp hx

end Counting
end OneWay.Hankel

namespace OneWay.Hankel
open Finset Classical
variable {F : Type*} [Field F] (h : ℕ → F) {m t : ℕ}

private def pairing (v : Fin m → F) (w : Fin t → F) : F :=
  ∑ i, w i * row h v i.val

private lemma pairing_symm (v : Fin m → F) (w : Fin t → F) :
    pairing h v w = pairing h w v := by
  unfold pairing row
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm, mul_left_comm]

variable [Fintype F]

private noncomputable def weight (x : F) : ℤ :=
  (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)

private lemma weight_sum (v : Fin m → F) :
    (∑ w : Fin t → F, weight (pairing h v w)) =
      if (∀ b < t, row h v b = 0) then (↑(Fintype.card F ^ t) : ℤ) else 0 := by
  classical
  split_ifs with hv
  · have hp (w : Fin t → F) : pairing h v w = 0 := by
      unfold pairing
      apply sum_eq_zero
      intro i _
      rw [hv i.val i.isLt, mul_zero]
    simp [weight, hp]
  · push Not at hv
    obtain ⟨b, hb, hne⟩ := hv
    let i : Fin t := ⟨b,hb⟩
    let delta (j : Fin t) := if j = i then (row h v b)⁻¹ else 0
    have hd : pairing h v delta = 1 := by
      simp [pairing, delta, i, hne]
    have he (w : Fin t → F) : pairing h v (w + delta) = pairing h v w + 1 := by
      rw [← hd]
      simp only [pairing, Pi.add_apply, add_mul, sum_add_distrib]
    unfold weight
    rw [sum_sub_distrib]
    apply sub_eq_zero.mpr
    apply Fintype.sum_bijective (fun w : Fin t → F => w + delta)
      ⟨(fun _ _ eq => add_right_cancel eq), fun w => ⟨w - delta, sub_add_cancel _ _⟩⟩
    intro w
    simp [he]

private lemma weight_total :
    (∑ v : Fin m → F, ∑ w : Fin t → F, weight (pairing h v w)) =
      (count h m t * Fintype.card F ^ t : ℕ) := by
  classical
  simp only [weight_sum, count, Kernel, Fintype.card_subtype, Nat.cast_mul]
  rw [← sum_filter]
  simp

theorem count_transpose :
    count h m t * Fintype.card F ^ t = count h t m * Fintype.card F ^ m := by
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [← weight_total, ← weight_total, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pairing_symm]

def imageValue (v : Fin t → F) : Fin m → F := fun i => row h v i.val

noncomputable def fiberCount (t : ℕ) (y : Fin m → F) : ℕ :=
  Fintype.card {v : Fin t → F // imageValue h v = y}

private lemma fiber_at (v : Fin t → F) :
    fiberCount h t (imageValue h (m := m) v) = count h t m := by
  classical
  let E := {w : Fin t → F // imageValue h w = imageValue h (m := m) v}
  let e : E ≃ Kernel h t m :=
    { toFun := fun w => ⟨w.val - v, by
        intro b hb
        have eq := congrFun w.2 (⟨b,hb⟩ : Fin m)
        change row h w.val b = row h v b at eq
        simp only [row, Pi.sub_apply, sub_mul, sum_sub_distrib]
        exact sub_eq_zero.mpr eq⟩
      invFun := fun u => ⟨u.val + v, by
        funext i
        change row h (u.val + v) i.val = row h v i.val
        simp only [row, Pi.add_apply, add_mul, sum_add_distrib]
        exact add_eq_right.mpr (u.2 i.val i.isLt)⟩
      left_inv := fun w => Subtype.ext (sub_add_cancel w.val v)
      right_inv := fun w => Subtype.ext (add_sub_cancel_right w.val v) }
  exact Fintype.card_congr e

theorem multiplier_density {r : ℕ} (hr : r ≤ m)
    (hrank : count h m t = Fintype.card F ^ (m-r)) (v : Fin t → F) :
    Fintype.card F ^ r * fiberCount h t (imageValue h (m := m) v) =
      Fintype.card F ^ t := by
  rw [fiber_at]
  have he := count_transpose h (m := m) (t := t)
  rw [hrank] at he
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card F ^ (m-r) from Nat.pow_pos Fintype.card_pos)
  calc
    _ = count h t m * (Fintype.card F ^ r * Fintype.card F ^ (m-r)) := by ac_rfl
    _ = count h t m * Fintype.card F ^ m := by rw [← pow_add, show r+(m-r)=m by omega]
    _ = _ := by rw [← he, mul_comm]

theorem multiplier_rank (hmt : m ≤ t) :
    ∃ r ≤ m,
      (∀ v : Fin t → F, Fintype.card F ^ r * fiberCount h t
        (imageValue h (m := m) v) = Fintype.card F ^ t) ∧
      (r < m →
        (∀ j ≤ r, ∀ v : Kernel h j (m+t-j), v.val = 0) ∧
        ∃ w : Kernel h (r+1) (m+t-(r+1)), w.val ≠ 0 ∧
          ∀ v : Kernel h (r+1) (m+t-(r+1)), ∃ c : F, v.val = fun i => c*w.val i) := by
  obtain ⟨r, hr, hcount⟩ := count_formula h m t (by omega)
  have hc : count h m t = Fintype.card F ^ (m-r) := by simpa using hcount m (by omega)
  exact ⟨r, hr, multiplier_density h hr hc, fun hr' => minimal_support h hr' hmt hc⟩

end OneWay.Hankel

namespace OneWay.Hankel
open Finset

theorem image_support {F : Type*} [Field F] (h : ℕ → F) {m t r : ℕ}
    (hr : r < m) (w : Kernel h (r+1) (m+t-(r+1))) (L : Fin t → F) :
    ∀ b < m-r, row (row h L) w.val b = 0 := by
  intro b hb
  have eq : row (row h L) w.val b = ∑ j, L j * row h w.val (b+j.val) := by
    simp only [row, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [Nat.add_right_comm b, mul_left_comm]
  rw [eq]
  apply sum_eq_zero
  intro j _
  rw [w.2 (b+j.val) (by have := j.isLt; omega), mul_zero]

end OneWay.Hankel

end
section
/- OneWay.Moment -/

namespace OneWay.Moment
open scoped BigOperators

variable {R Ω A I : Type*} [Field R]
variable [Fintype Ω] [Fintype I]

variable [LinearOrder R] [IsStrictOrderedRing R]

end OneWay.Moment

namespace OneWay.Moment
open scoped BigOperators
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {O I W : Type*} [DecidableEq I]

variable [Fintype O] [Fintype I] [Fintype W] [DecidableEq O] [DecidableEq W]

end OneWay.Moment
namespace OneWay.Moment
open scoped BigOperators
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {O I W : Type*} [DecidableEq I]
variable [Fintype O] [Fintype I] [Fintype W] [DecidableEq O] [DecidableEq W]

end OneWay.Moment

end
section
/- OneWay.Experiment -/

open Finset
namespace OneWay.Communication
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]

def push (p : Law I) (u : I → V) (v : V) : ℝ := by
  classical exact ∑ i, if u i = v then p.w i else 0

lemma push_mean (p : Law I) (u : I → V) (f : V → ℝ) :
    ∑ v, push p u v * f v = mean p (fun i => f (u i)) := by
  classical
  unfold push mean
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

def tv (p : Law I) (u v : I → V) : ℝ :=
  (∑ y, |push p u y - push p v y|) / 2

theorem tv_test (p : Law I) (u v : I → V) (f : V → Bool) :
    mean p (fun i => bit (f (u i)) - bit (f (v i))) ≤ tv p u v := by
  let d := fun y => push p u y - push p v y
  have h0 : ∑ y, d y = 0 := by
    have a := push_mean p u (fun _ => 1)
    have b := push_mean p v (fun _ => 1)
    simp only [mul_one, mean_const] at a b
    simp [d, Finset.sum_sub_distrib, a, b]
  have he : mean p (fun i => bit (f (u i)) - bit (f (v i))) =
      ∑ y, d y * bit (f y) := by
    rw [mean_sub]
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    rw [push_mean p u (fun y => bit (f y)), push_mean p v (fun y => bit (f y))]
  have h : ∀ y, 2*(d y * bit (f y)) ≤ |d y| + d y := by
    intro y
    have := neg_le_abs (d y)
    have := le_abs_self (d y)
    cases f y <;> simp [bit] <;> linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h0, add_zero] at hs
  rw [he]
  change _ ≤ (∑ y, |d y|) / 2
  linarith

variable (A : Type) [Fintype A] [Nonempty A]
def uniform : Law A where
  w _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hn]

variable {A} {S Z B Ω : Type} [Fintype S] [Nonempty S]
  [Fintype Z] [Nonempty Z] [Fintype Ω]

def planted {c} (enc : A → Fin (2^c)) (out : A → S → Z) (i : A × S × Z) :=
  (enc i.1, i.2.1, out i.1 i.2.1)
def independent {c} (enc : A → Fin (2^c)) (i : A × S × Z) :=
  (enc i.1, i.2.1, i.2.2)

def leakage {c} (enc : A → Fin (2^c)) (out : A → S → Z) : ℝ :=
  tv (uniform (A × S × Z)) (planted enc out) (independent enc)

theorem null_accept (f : A → B → Bool) (bob : S → Z → B) (out : A → S → Z)
    (spec : ∀ x s z, f x (bob s z) = true ↔ z = out x s) :
    mean (uniform (A × S × Z)) (fun i => bit (f i.1 (bob i.2.1 i.2.2))) =
      (Fintype.card Z : ℝ)⁻¹ := by
  classical
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, uniform, Fintype.sum_prod_type, bit, spec, mul_ite]
  field_simp

theorem graph_lower {c} (f : A → B → Bool) (bob : S → Z → B) (out : A → S → Z)
    (spec : ∀ x s z, f x (bob s z) = true ↔ z = out x s)
    (P : Protocol A B Ω c) (δ e : ℝ)
    (hm : ∀ enc : A → Fin (2^c), leakage enc out ≤ δ)
    (he : δ + 2*e < 1 - (Fintype.card Z : ℝ)⁻¹) :
    ¬ P.correct f e := by
  let p := uniform (A × S × Z)
  let x := fun i : A × S × Z => i.1
  let y := fun i : A × S × Z => bob i.2.1 (out i.1 i.2.1)
  let z := fun i : A × S × Z => bob i.2.1 i.2.2
  apply randomized_lower_bound f P p x y z δ e
  · intro s
    exact (tv_test p (planted s.encode out) (independent s.encode)
      (fun v => s.decode v.1 (bob v.2.1 v.2.2))).trans (hm s.encode)
  · unfold gap
    rw [mean_sub]
    simp only [p, x, y, z]
    rw [null_accept f bob out spec]
    simp only [bit, spec, ↓reduceIte, mean_const]
    exact he
end
end OneWay.Communication

end
section
/- OneWay.Peeling -/

namespace OneWay.Peeling
open Finset
noncomputable section
variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S]

structure Prefixes (X S : Type) [Fintype X] where
  fiber : S → Finset X
  cost : S → ℕ
  root : S
  total : fiber root = univ
  zero : cost root = 0
  inhabited : ∀ s, (fiber s).Nonempty

variable (D : Prefixes X S)
def density (A : Finset X) (s : S) : ℝ :=
  ((A ∩ D.fiber s).card : ℝ) / (D.fiber s).card

omit [Fintype S] in
lemma den_le_one (A : Finset X) (s : S) : density D A s ≤ 1 := by
  apply (div_le_one (by exact_mod_cast (D.inhabited s).card_pos)).mpr
  exact_mod_cast card_le_card (inter_subset_right (s₁ := A) (s₂ := D.fiber s))

def Regular (C : ℕ) (A : Finset X) (s : S) : Prop :=
  A.Nonempty ∧ A ⊆ D.fiber s ∧ D.cost s ≤ C ∧
  1/(2:ℝ)^C ≤ density D A s ∧
  ∀ t j, D.fiber t ⊆ D.fiber s → D.cost t = D.cost s + j →
    density D A t ≤ 2^j * density D A s

theorem extract (C : ℕ) (A : Finset X) (big : 1/(2:ℝ)^C ≤ density D A D.root) :
    ∃ s, Regular D C (A ∩ D.fiber s) s := by
  classical
  let v := fun s => density D A s / 2^D.cost s
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image univ v ⟨D.root,mem_univ _⟩
  have hr : 1/(2:ℝ)^C ≤ density D A s / 2^D.cost s := by
    have hh := hs D.root (mem_univ _)
    simp only [v,D.zero,pow_zero,div_one] at hh
    exact big.trans hh
  have pos (n : ℕ) : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
  have hC := (div_le_div_iff₀ (pos C) (pos (D.cost s))).mp hr
  rw [one_mul] at hC
  have hpow : (2:ℝ)^D.cost s ≤ 2^C :=
    hC.trans (by simpa using mul_le_mul_of_nonneg_right (den_le_one D A s) (pos C).le)
  have hcost : D.cost s ≤ C := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hpow
  have hd : 1 / (2:ℝ)^C ≤ density D A s := by
    apply (div_le_iff₀ (pos _)).mpr
    exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hC
  have ne : (A ∩ D.fiber s).Nonempty := by
    by_contra! he
    have hx := lt_of_lt_of_le (one_div_pos.mpr (pos C)) hd
    simp [density, he] at hx
  have restrict (t : S) (h : D.fiber t ⊆ D.fiber s) :
      density D (A ∩ D.fiber s) t = density D A t := by
    simp [density,inter_assoc,inter_eq_right.mpr h]
  refine ⟨s, ne,inter_subset_right, hcost, ?_, ?_⟩
  · rwa [restrict s (Subset.rfl)]
  · intro t j h hc
    rw [restrict t h, restrict s (Subset.rfl)]
    have hh := (div_le_div_iff₀ (pos _) (pos _)).mp (hs t (mem_univ _))
    rw [hc,pow_add] at hh
    apply (mul_le_mul_iff_left₀ (pos (D.cost s))).mp
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh

inductive Decomposes (C : ℕ) : Finset X → Prop
  | small {A} (h : density D A D.root < 1/(2:ℝ)^C) : Decomposes C A
  | peel {A} (s : S) (h : Regular D C (A ∩ D.fiber s) s)
      (rest : Decomposes C (A \ D.fiber s)) : Decomposes C A

theorem decompose (C : ℕ) (A : Finset X) : Decomposes D C A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases h : density D A D.root < 1/(2:ℝ)^C
    · exact .small h
    obtain ⟨s,hs⟩ := extract D C A (le_of_not_gt h)
    apply Decomposes.peel s hs
    apply ih
    obtain ⟨x,hx⟩ := hs.1
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sdiff_subset, ?_⟩
    intro he
    have hm : x ∈ A \ D.fiber s := he.symm ▸ (mem_inter.mp hx).1
    exact (mem_sdiff.mp hm).2 (mem_inter.mp hx).2
end
end OneWay.Peeling

end
section
/- OneWay.Sampling -/

namespace OneWay.Sampling
open Finset Communication
noncomputable section
variable {I J T G X : Type} [Fintype I] [Fintype T] [Fintype G] [Fintype X]

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0
lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  classical
  by_cases hp : P
  · simp [flag, hp, h hp]
  · simp [flag, hp]; split <;> norm_num

lemma mean_add {A : Type} [Fintype A] (r : Law A) (u v : A → ℝ) :
    mean r (fun x => u x + v x) = mean r u + mean r v := by
  simp [mean, mul_add, Finset.sum_add_distrib]

structure Sample (I T G : Type) [Fintype T] [Fintype G] where
  seed : Law G
  law : Law T
  draw : T → I → G
  single : ∀ i (u : G → ℝ), mean law (fun t => u (draw t i)) = mean seed u
  pair : ∀ i j, j ≠ i → ∀ u : G → G → ℝ,
    mean law (fun t => u (draw t i) (draw t j)) = mean seed (fun g => mean seed (u g))

variable (s : Sample I T G)

end
end OneWay.Sampling

end
section
/- OneWay.Family -/

namespace OneWay.Family

def m (k : ℕ) := Nat.clog 2 (k*k)
def q (k : ℕ) := 2 ^ m k

theorem m_pos (k : ℕ) (hk : 16 ≤ k) : 0 < m k := by
  have ht := Nat.mul_le_mul hk hk
  apply Nat.clog_pos (by decide)
  omega

theorem q_bounds (k : ℕ) (hk : 16 ≤ k) : k*k ≤ q k ∧ q k < 2*(k*k) := by
  refine ⟨Nat.le_pow_clog (by decide) (k*k), ?_⟩
  have hm := m_pos k hk
  have hlt : 2 ^ (m k - 1) < k*k := Nat.pow_lt_of_lt_clog (by
    change m k - 1 < m k
    omega)
  unfold q
  calc
    2 ^ m k = 2 ^ (m k - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
    _ = 2 ^ (m k - 1) * 2 := pow_succ _ _
    _ < 2*(k*k) := by omega

abbrev F (k : ℕ) := GaloisField 2 (m k)
noncomputable instance (k : ℕ) : Fintype (F k) := Fintype.ofFinite _

theorem card_eq (k : ℕ) (hk : 16 ≤ k) : Fintype.card (F k) = 2 ^ m k := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (m k) (m_pos k hk).ne'

theorem large (k : ℕ) (hk : 16 ≤ k) : 12*(k-1)+4 ≤ Fintype.card (F k) := by
  rw [card_eq k hk]
  change 12*(k-1)+4 ≤ q k
  have ht := Nat.mul_le_mul_right k hk
  have h := (q_bounds k hk).1
  omega

theorem card_alice (k : ℕ) (hk : 16 ≤ k) :
    Fintype.card (Identity.Alice (F k) (k-1)) = 2^((3*k-1)*m k) := by
  simp only [Identity.Alice, Identity.Form, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, card_eq k hk, ← pow_add, ← pow_mul]
  rw [Nat.mul_comm (3*k-1), ← Nat.mul_add]
  congr 2
  omega

theorem card_bob (k : ℕ) (hk : 16 ≤ k) :
    Fintype.card (Identity.Bob (F k) (k-1)) = 2^((3*k+3)*m k) := by
  simp only [Identity.Bob, Identity.Mat, Identity.Form, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, card_eq k hk, ← pow_add, ← pow_mul]
  rw [Nat.mul_comm (3*k+3), ← Nat.mul_add, ← Nat.mul_add]
  congr 2
  omega

end OneWay.Family

end
section
/- OneWay.Phase -/

namespace OneWay.Phase
open OneWay.Identity
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {a d : ℕ}

structure Sign (F : Type*) [Field F] where
  value : F → ℚ
  zero : value 0 = 1
  add : ∀ x y, value (x + y) = value x * value y
  square : ∀ x, value x ^ 2 = 1
  nontrivial : ∃ x, value x = -1

theorem atPair_scale (m : Form F d) (u v w : F) :
    atPair m (u*v) (u*w) = u^d * atPair m v w := by
  unfold atPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : u^(d-i.val) * u^i.val = u^d := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  rw [mul_pow, mul_pow, ← h]
  ring

def linear (g : Mat F) (p : F × F) : F × F :=
  (g 0 * p.1 + g 1 * p.2, g 2 * p.1 + g 3 * p.2)

abbrev Label (F : Type*) := (F × F) × F

variable [Fintype F]

theorem exists_sign [CharP F 2] : Nonempty (Sign F) := by
  classical
  have dbl (x : F) : x+x=0 := by
    have h : (2:F)=0 := CharP.cast_eq_zero F 2
    rw [← two_mul, h, zero_mul]
  let good (S : Finset F) := 0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) ∧ ∃ x, x ∉ S
  let all := (Finset.univ : Finset F).powerset.filter good
  have mem (S : Finset F) : S ∈ all ↔ good S := by simp [all]
  have h0 : ({0} : Finset F) ∈ all := by
    apply (mem _).mpr
    refine ⟨by simp, by simp, 1, by simp⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image all Finset.card ⟨_,h0⟩
  obtain ⟨hs0,ha,w,hw⟩ := (mem S).mp hS
  have both (x y z : F) : (x+z)+(y+z) = x+y := by
    rw [add_add_add_comm, dbl, add_zero]
  have hout (x y : F) (hx : x ∉ S) (hy : y ∉ S) : x+y ∈ S := by
    by_contra! hbad
    let T := Finset.univ.filter (fun z => z ∈ S ∨ z+y ∈ S)
    have ht (z : F) : z ∈ T ↔ z ∈ S ∨ z+y ∈ S := by simp [T]
    have hs : S ⊆ T := fun z hz => (ht z).mpr (Or.inl hz)
    have hyt : y ∈ T := (ht y).mpr (Or.inr (by rw [dbl]; exact hs0))
    have hstrict : S ⊂ T :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun h => hy (h.symm ▸ hyt)⟩
    apply (not_lt_of_ge (hmax T ?_)) (Finset.card_lt_card hstrict)
    apply (mem T).mpr
    refine ⟨hs hs0, ?_, x, fun h => (ht x).mp h |>.elim hx hbad⟩
    intro u hu v hv
    apply (ht _).mpr
    rcases (ht u).mp hu with hu | hu <;> rcases (ht v).mp hv with hv | hv
    · exact Or.inl (ha _ hu _ hv)
    · exact Or.inr (by rw [add_assoc]; exact ha _ hu _ hv)
    · exact Or.inr (by rw [add_right_comm]; exact ha _ hu _ hv)
    · exact Or.inl (by rw [← both u v y]; exact ha _ hu _ hv)
  have hm (x y : F) (hx : x ∈ S) (hy : y ∉ S) : x+y ∉ S := by
    intro h
    have h' := ha _ hx _ h
    rw [← add_assoc, dbl, zero_add] at h'
    exact hy h'
  let f (x : F) : ℚ := if x ∈ S then 1 else -1
  refine ⟨⟨f, by simp [f, hs0], ?_, ?_, w, by simp [f,hw]⟩⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [f, hx, hy, ha _ hx _ hy]
    · simp [f, hx, hy, hm _ _ hx hy]
    · have he : x+y ∉ S := by rw [add_comm]; exact hm _ _ hy hx
      simp [f, hx, hy, he]
    · simp [f, hx, hy, hout _ _ hx hy]
  · intro x
    by_cases h : x ∈ S <;> norm_num [f,h]

end
end OneWay.Phase

end
section
/- OneWay.Residue -/

namespace OneWay.Residue
open OneWay.Identity Polynomial
open scoped BigOperators

noncomputable section
variable {F : Type*} [Field F] {d n : ℕ}

abbrev Moduli (F : Type*) [Field F] (n : ℕ) := Fin n → Polynomial F

def finiteCost (M : Moduli F n) : ℕ := ∑ i, (M i).natDegree

abbrev Prefixes (M : Moduli F n) (b : ℕ) :=
  ((i : Fin n) → Fin (M i).natDegree → F) × (Fin b → F)

abbrev Free (M : Moduli F n) (b d : ℕ) :=
  Fin (d+1 - (finiteCost M+b)) → F

def read (M : Moduli F n) (b : ℕ) (x : Form F d) : Prefixes M b :=
  (fun i j => (chart x %ₘ M i).coeff j.val,
   fun j => (chart x).coeff (d-j.val))

def middle (M : Moduli F n) (b : ℕ) (x : Form F d) : Free M b d :=
  fun j => (chart x).coeff (finiteCost M+j.val)

def split (M : Moduli F n) (b : ℕ) (x : Form F d) : Prefixes M b × Free M b d :=
  (read M b x, middle M b x)

private theorem equal_mod (p q D : Polynomial F) (hD : D.Monic)
    (h : ∀ j : Fin D.natDegree, (p %ₘ D).coeff j.val = (q %ₘ D).coeff j.val) :
    D ∣ p-q := by
  apply (modByMonic_eq_zero_iff_dvd hD).mp
  rw [sub_modByMonic, sub_eq_zero]
  apply Polynomial.ext
  intro i
  by_cases hi : i < D.natDegree
  · exact h ⟨i,hi⟩
  · have hz (f : Polynomial F) : (f %ₘ D).coeff i = 0 := by
      apply (degree_lt_iff_coeff_zero _ D.natDegree).mp _ i (Nat.le_of_not_gt hi)
      rw [← degree_eq_natDegree hD.ne_zero]
      exact degree_modByMonic_lt f hD
    rw [hz, hz]

theorem injective (M : Moduli F n) (b : ℕ)
    (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    (ht : finiteCost M+b ≤ d+1) :
    Function.Injective (split (d := d) M b) := by
  classical
  intro x y h
  have hp : read M b x = read M b y := congrArg Prod.fst h
  have hmid : middle M b x = middle M b y := congrArg Prod.snd h
  let D := ∏ i, M i
  have hD : D.Monic := monic_prod_of_monic _ _ (fun i _ => hm i)
  have hd : D.natDegree = finiteCost M :=
    natDegree_prod_of_monic _ _ (fun i _ => hm i)
  have hdiv : D ∣ chart x - chart y := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact hc i j hij
    · intro i _
      apply equal_mod _ _ _ (hm i)
      intro j
      exact congrFun (congrFun (congrArg Prod.fst hp) i) j
  have hsmall : (chart x - chart y).degree < D.degree := by
    rw [degree_eq_natDegree hD.ne_zero, hd, degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub, sub_eq_zero]
    by_cases hjd : d < j
    · rw [coeff_eq_zero_of_natDegree_lt ((chart_degree x).trans_lt hjd),
          coeff_eq_zero_of_natDegree_lt ((chart_degree y).trans_lt hjd)]
    by_cases hjb : d-j < b
    · have hh := congrFun (congrArg Prod.snd hp) ⟨d-j,hjb⟩
      have he : d-(d-j) = j := by omega
      simpa only [read, he] using hh
    · have hja : j-finiteCost M < d+1-(finiteCost M+b) := by omega
      have hh := congrFun hmid ⟨j-finiteCost M,hja⟩
      have he : finiteCost M + (j-finiteCost M) = j := by omega
      simpa only [middle, he] using hh
  apply chart_injective
  apply sub_eq_zero.mp
  by_contra hn
  exact (not_lt_of_ge (degree_le_of_dvd hdiv hn)) hsmall

variable [Fintype F]

end
end OneWay.Residue

end
section
/- OneWay.Reassembly -/

namespace OneWay.Reassembly
open Finset Communication
noncomputable section
variable {B V : Type} [Fintype B] [Fintype V]

end
end OneWay.Reassembly

end
section
/- OneWay.Target -/

namespace OneWay.Target
open Identity Communication
noncomputable section
variable (F : Type) [Field F] [Fintype F] (a : ℕ)

abbrev Seed := {v : Mat F × Form F a // valid v.1 v.2}

instance : Fintype (Seed F a) := by classical unfold Seed; infer_instance
instance : Nonempty (Seed F a) := by
  obtain ⟨g,l,h⟩ := exists_valid (F := F) (a := a)
  exact ⟨⟨(g,l), h⟩⟩

def output (x : Alice F a) (s : Seed F a) := plant x s.val.1 s.val.2

def inputBob (s : Seed F a) (z : Form F (2*a)) : Bob F a := (s.val.1, s.val.2, z)

def SmallLeakage (c : ℕ) : Prop :=
  ∀ enc : Alice F a → Fin (2^c), leakage enc (output F a) ≤ 1/6

theorem lower_of_small_leakage {c : ℕ} (hq : 8 ≤ Fintype.card F)
    (h : SmallLeakage F a c) {Ω : Type} [Fintype Ω]
    (P : Protocol (Alice F a) (Bob F a) Ω c) :
    ¬ P.correct test (1/3) := by
  have hc : Fintype.card F ≤ Fintype.card (Form F (2*a)) := by
    apply Fintype.card_le_of_injective (fun t : F => (fun _ : Fin (2*a+1) => t))
    intro t u he
    exact congrFun he 0
  have hz : (8:ℝ) ≤ Fintype.card (Form F (2*a)) := by exact_mod_cast hq.trans hc
  have hi : (Fintype.card (Form F (2*a)) : ℝ)⁻¹ ≤ (8:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hz
  apply graph_lower test (inputBob F a) (output F a) _ P (1/6) (1/3) h
  · linarith
  · intro x s z
    simp only [inputBob, output, test_iff, s.property, true_and]

end
end OneWay.Target

end
section
/- OneWay.Comparison -/

open Finset
namespace OneWay.Sampling
open Communication
noncomputable section
variable {I J T G X : Type} [Fintype I] [Fintype T] [Fintype G] [Fintype X]
variable (s : Sample I T G)

variable (realTest fakeTest : G → J → X → Prop) (touch : G → J → G → Prop)

end
end OneWay.Sampling

end
section
/- OneWay.IID -/

namespace OneWay.Sampling
open Finset Communication
noncomputable section
variable {I G : Type} [DecidableEq I] [Fintype I] [Fintype G] [Nonempty G]

private def exchange (i : I) : ((I → G) × G) ≃ ((I → G) × G) :=
  Function.Involutive.toPerm (fun t => (Function.update t.1 i t.2, t.1 i)) (by
    intro t
    rcases t with ⟨f,g⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i <;> simp [h]
    · simp)

theorem replace_coordinate (i : I) (u : (I → G) → ℝ) :
    mean (uniform (I → G)) u =
      mean (uniform (I → G))
        (fun t => mean (uniform G) (fun g => u (Function.update t i g))) := by
  let f : ((I → G) × G) → ℝ := fun p =>
    (uniform (I → G)).w p.1 * ((uniform G).w p.2 * u p.1)
  have h := (exchange (G := G) i).sum_comp f
  simp only [Fintype.sum_prod_type] at h
  change (∑ t : I → G, ∑ g : G, (uniform (I → G)).w t *
    ((uniform G).w g * u (Function.update t i g))) =
    ∑ t : I → G, ∑ g : G, (uniform (I → G)).w t * ((uniform G).w g * u t) at h
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Law.total, one_mul] at h
  exact h.symm

end
end OneWay.Sampling

end
section
/- OneWay.Mixing -/

namespace OneWay.Mixing
open Finset Classical OneWay.Identity
noncomputable section
variable {F : Type*} [Field F] {d e : ℕ}

open OneWay.Phase (Sign)

def dot (h v : Form F d) := ∑ i, h i * v i

def character (χ : Sign F) (h v : Form F d) := χ.value (dot h v)

private lemma dot_comm (h v : Form F d) : dot h v = dot v h := by
  simp only [dot, mul_comm]

private lemma char_add (χ : Sign F) (h v w : Form F d) :
    character χ h (v+w) = character χ h v * character χ h w := by
  simp only [character, dot, Pi.add_apply, mul_add, sum_add_distrib, χ.add]

private lemma char_sub (χ : Sign F) (h v w : Form F d) :
    character χ h (v-w) = character χ h v * character χ h w := by
  have hw : character χ h w ^ 2 = 1 := χ.square _
  calc
    _ = character χ h (v-w) * (character χ h w)^2 := by rw [hw, mul_one]
    _ = (character χ h (v-w) * character χ h w) * character χ h w := by ring
    _ = _ := by rw [← char_add, sub_add_cancel]

private lemma char_comm (χ : Sign F) (h v : Form F d) :
    character χ h v = character χ v h := by rw [character, character, dot_comm]

private lemma char_zero (χ : Sign F) (h : Form F d) :
    character χ h 0 = 1 := by simp [character, dot, χ.zero]

def index (i : Fin (d+1)) (j : Fin (e+1)) : Fin (d+e+1) :=
  ⟨i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

def product (L : Form F e) (B : Form F d) : Form F (d+e) :=
  fun b => ∑ i, ∑ j, if b = index i j then B i * L j else 0

def extend (h : Form F d) (n : ℕ) : F := if hn : n < d+1 then h ⟨n, hn⟩ else 0

def dual (h : Form F (d+e)) (L : Form F e) : Form F d :=
  Hankel.imageValue (extend h) L

theorem product_chart (L : Form F e) (B : Form F d) :
    chart (product L B) = chart B * chart L := by
  unfold chart product
  simp only [map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (index i j) (by intros x _ hx; simp [hx]) (by simp)]
  simp only [if_true, map_mul, index, pow_add]
  ring

theorem dot_dual (h : Form F (d+e)) (L : Form F e) (B : Form F d) :
    dot h (product L B) = dot (dual h L) B := by
  simp only [dot, product, dual, Hankel.imageValue, Hankel.row, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hh : i.val+j.val < d+e+1 := (index i j).isLt
  rw [sum_eq_single (index i j) (by intros x _ hx; simp [hx]) (by simp)]
  simp only [if_true, extend, dif_pos hh, index]
  ac_rfl

variable [Fintype F]

def size (F : Type*) [Fintype F] (d : ℕ) : ℚ := Fintype.card (Form F d)

private lemma size_ne (d : ℕ) : size F d ≠ 0 := by
  unfold size
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem orthogonal (χ : Sign F) (v w : Form F d) :
    (∑ h, character χ h v * character χ h w) = if v=w then size F d else 0 := by
  simp_rw [← char_sub]
  by_cases hv : v = w
  · simp [hv, char_zero, size]
  rw [if_neg hv]
  obtain ⟨i,hi⟩ : ∃ i, (v-w) i ≠ 0 := by
    by_contra! hz
    exact hv (sub_eq_zero.mp (funext hz))
  obtain ⟨a,ha⟩ := χ.nontrivial
  let δ : Form F d := fun j => if j=i then a / (v-w) i else 0
  have hd : character χ δ (v-w) = -1 := by
    simp only [character, dot, δ, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      div_mul_cancel₀ _ hi, ha]
  have he := Equiv.sum_comp (Equiv.addRight δ) (fun h => character χ h (v-w))
  change (∑ h, character χ (h+δ) (v-w)) = _ at he
  have neg (h : Form F d) : character χ (h+δ) (v-w) = -character χ h (v-w) := by
    rw [char_comm, char_add, char_comm χ (v-w) δ, hd, mul_neg_one, char_comm]
  simp only [neg, sum_neg_distrib] at he
  linarith

def coeff (χ : Sign F) (f : Form F d → ℚ) (h : Form F d) :=
  (∑ z, f z * character χ h z) / size F d

private theorem parseval_raw (χ : Sign F) (f : Form F d → ℚ) :
    (∑ h, (∑ z, f z * character χ h z)^2) = (∑ z, (f z)^2) * size F d := by
  simp only [pow_two, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have inner (j : Form F d) :
      (∑ h, f i * character χ h i * (f j * character χ h j)) =
        f i * f j * (if i = j then size F d else 0) := by
    rw [← orthogonal χ, mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  simp_rw [inner]
  rw [sum_eq_single i (by intro j _ hn; simp [hn.symm]) (by simp)]
  simp

private lemma sum_div {ι : Type*} (s : Finset ι) (f : ι → ℚ) (a : ℚ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by simp [div_eq_mul_inv, sum_mul]

theorem parseval (χ : Sign F) (f : Form F d → ℚ) :
    (∑ h, (coeff χ f h)^2) = (∑ z, (f z)^2) / size F d := by
  simp only [coeff, div_pow, ← sum_div, parseval_raw]
  field_simp [size_ne]

def mean (f : Form F d → ℚ) := (∑ z, f z) / size F d

private lemma coeff_zero (χ : Sign F) (f : Form F d → ℚ) :
    coeff χ f 0 = mean f := by
  simp [coeff, mean, character, dot, χ.zero]

theorem variance (χ : Sign F) (f : Form F d → ℚ) :
    mean (fun z => (f z - mean f)^2) =
      ∑ h ∈ univ.erase 0, (coeff χ f h)^2 := by
  have he (h : Form F d) :
      coeff χ (fun z => f z - mean f) h =
      if h=0 then 0 else coeff χ f h := by
    have ho := orthogonal χ h 0
    simp only [char_zero, mul_one] at ho
    simp_rw [char_comm χ _ h] at ho
    unfold coeff
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, ho]
    by_cases hz : h = 0
    · subst h
      simp [mean, character, dot, χ.zero, size_ne]
    · simp [hz]
  change (∑ z, (f z - mean f)^2) / _ = _
  rw [← parseval χ (fun z => f z - mean f), ← sum_erase_add _ _ (mem_univ 0), he]
  simp only [if_true, zero_pow (by decide : 2 ≠ 0), add_zero]
  apply sum_congr rfl
  intro h hn
  rw [he, if_neg (mem_erase.mp hn).1]

def output (f : Form F (d+e) → Form F d → ℚ) (L : Form F e) (z : Form F (d+e)) :=
  mean (fun B => f (z - product L B) B)

def pairCoeff (χ : Sign F) (f : Form F (d+e) → Form F d → ℚ)
    (h : Form F (d+e)) (j : Form F d) :=
  (∑ B, ∑ A, f A B * (character χ h A * character χ j B)) /
    (size F d * size F (d+e))

theorem coeff_output (χ : Sign F) (f : Form F (d+e) → Form F d → ℚ)
    (L : Form F e) (h : Form F (d+e)) :
    coeff χ (output f L) h = pairCoeff χ f h (dual h L) := by
  unfold coeff output mean pairCoeff
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, div_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro B _
  symm
  apply Fintype.sum_equiv (Equiv.addRight (product L B))
  intro A
  change _ = f (A + product L B - product L B) B * character χ h (A + product L B)
  rw [add_sub_cancel_right, char_add]
  simp only [character, dot_dual]

theorem mean_output (χ : Sign F) (f : Form F (d+e) → Form F d → ℚ)
    (L : Form F e) :
    mean (output f L) = mean (fun B => mean (fun A => f A B)) := by
  rw [← coeff_zero χ, coeff_output]
  have hd : dual (d := d) (0 : Form F (d+e)) L = 0 := by
    funext i
    simp [dual, Hankel.imageValue, Hankel.row, extend]
  rw [hd]
  simp only [pairCoeff, mean, ← sum_div, div_div]
  simp [character, dot, χ.zero, mul_comm]

def rank (hde : d ≤ e) (h : Form F (d+e)) :=
  (Hankel.multiplier_rank (extend h) (Nat.succ_le_succ hde)).choose

theorem rank_support (hde : d ≤ e) (h : Form F (d+e))
    (hr : rank hde h < d+1) :
    ∃ w : Hankel.Kernel (extend h) (rank hde h + 1)
        (d+1 + (e+1) - (rank hde h + 1)), w.val ≠ 0 ∧
      ∀ (L : Form F e) b, b < d+1 - rank hde h →
        Hankel.row (Hankel.row (extend h) L) w.val b = 0 := by
  obtain ⟨w, hw, _⟩ :=
    ((Hankel.multiplier_rank (extend h) (Nat.succ_le_succ hde)).choose_spec.2.2 hr).2
  exact ⟨w, hw, fun L => Hankel.image_support (extend h) hr w L⟩

theorem average_dual (hde : d ≤ e) (h : Form F (d+e)) (u : Form F d → ℚ) :
    mean (fun L : Form F e => u (dual h L)) =
      (∑ j ∈ univ.image (dual h), u j) / (Fintype.card F : ℚ)^rank hde h := by
  let I := univ.image (dual (d := d) (e := e) h)
  have hm (L : Form F e) (_ : L ∈ univ) : dual h L ∈ I := mem_image.mpr ⟨L, mem_univ _,rfl⟩
  unfold mean
  rw [← sum_fiberwise_of_maps_to hm, sum_div, sum_div]
  apply sum_congr rfl
  intro j hj
  obtain ⟨v, _, hv⟩ := mem_image.mp hj
  have ec := (Hankel.multiplier_rank (extend h) (Nat.succ_le_succ hde)).choose_spec.2.1 v
  change Fintype.card F ^ rank hde h * Hankel.fiberCount (extend h) (e+1) (dual h v) =
    Fintype.card F ^ (e+1) at ec
  rw [hv] at ec
  let J := univ.filter (fun L : Form F e => dual h L = j)
  have hcount : Hankel.fiberCount (extend h) (e+1) j = J.card := by
    simp only [Hankel.fiberCount, Fintype.card_subtype, J, dual]
    congr 1
  rw [hcount] at ec
  have hc : (Fintype.card F : ℚ)^rank hde h * J.card = size F e := by
    simp only [size, Form, Fintype.card_fun, Fintype.card_fin, ← Nat.cast_pow, ← Nat.cast_mul, ec]
  change (∑ L ∈ J, u (dual h L)) / size F e = _
  have eq : (∑ L ∈ J, u (dual h L)) = J.card * u j := by
    calc
      _ = ∑ _ ∈ J, u j := sum_congr rfl (fun L hL => congrArg u (mem_filter.mp hL).2)
      _ = _ := by simp
  rw [eq]
  have hn : (Fintype.card F : ℚ)^rank hde h ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  apply (div_eq_div_iff (size_ne e) hn).2
  rw [← hc]
  ring

theorem mixing (χ : Sign F) (hde : d ≤ e) (f : Form F (d+e) → Form F d → ℚ) :
    mean (fun L : Form F e => mean (fun z =>
      (output f L z - mean (fun B => mean (fun A => f A B)))^2)) =
    ∑ h ∈ univ.erase 0, (∑ j ∈ univ.image (dual h), (pairCoeff χ f h j)^2) /
      (Fintype.card F : ℚ)^rank hde h := by
  have hv (L : Form F e) : mean (fun z =>
      (output f L z - mean (fun B => mean (fun A => f A B)))^2) =
      ∑ h ∈ univ.erase 0, (pairCoeff χ f h (dual h L))^2 := by
    rw [← mean_output χ f L, variance χ]
    simp only [coeff_output]
  simp_rw [hv]
  unfold mean
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro h _
  exact average_dual hde h (fun j => (pairCoeff χ f h j)^2)

end
end OneWay.Mixing

namespace OneWay.Mixing
open Finset Classical OneWay.Identity
noncomputable section
variable {F : Type*} [Field F] {d e : ℕ}

theorem recurrence_product (h : ℕ → F) (D : Form F e) (A : Form F d)
    (hd : ∀ b < d+1, Hankel.row h D b = 0) :
    Hankel.row h (product D A) 0 = 0 := by
  let v : Form F (d+e) := fun i => h i.val
  have eq : dual v D = 0 := by
    funext i
    change Hankel.row (extend v) D i.val = 0
    rw [← hd i.val i.isLt]
    unfold Hankel.row
    apply sum_congr rfl
    intro j _
    have hj : i.val + j.val < d + e + 1 := (index i j).isLt
    simp only [extend, dif_pos hj, v]
  have es : Hankel.row h (product D A) 0 = dot v (product D A) := by
    simp only [Hankel.row, Nat.zero_add, dot, v, mul_comm]
  rw [es, dot_dual, eq]
  simp [dot]

variable [Fintype F]

theorem rank_pos (hde : d ≤ e) (h : Form F (d+e)) (hn : h ≠ 0) : 0 < rank hde h := by
  by_contra! hn'
  have hz : rank hde h = 0 := by omega
  have hp := rank_support hde h (by omega)
  rw [hz] at hp
  obtain ⟨w, hw, _⟩ := hp
  have h0 : w.val (0 : Fin 1) ≠ 0 := by
    intro he
    apply hw
    funext i
    have ei : i = (0 : Fin 1) := Fin.ext (by simp)
    simpa [ei] using he
  apply hn
  funext i
  have hv := w.2 i.val (by have := i.isLt; omega)
  change (∑ j : Fin 1, w.val j * extend h (i.val + j.val)) = 0 at hv
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, extend, dif_pos i.isLt] at hv
  exact (mul_eq_zero.mp hv).resolve_left h0

theorem common_divisor (hde : d ≤ e) (h : Form F (d+e))
    (hr : rank hde h ≤ d) :
    ∃ D : Form F (rank hde h), D ≠ 0 ∧
      (∀ A : Form F (d+e-rank hde h), Hankel.row (extend h) (product D A) 0 = 0) ∧
      (∀ (L : Form F e) (B : Form F (d-rank hde h)),
        Hankel.row (Hankel.row (extend h) L) (product D B) 0 = 0) := by
  obtain ⟨w, hw, hh⟩ := rank_support hde h (by omega)
  refine ⟨w.val, hw, ?_, ?_⟩
  · intro A
    exact recurrence_product _ _ _ (fun b hb => w.2 b (by omega))
  · intro L B
    exact recurrence_product _ _ _ (fun b hb => hh L b (by omega))

end
end OneWay.Mixing

namespace OneWay.Mixing
open Finset Classical OneWay.Identity OneWay.Phase
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {d e : ℕ}

theorem parseval_pair (χ : Sign F) (f : Form F (d+e) → Form F d → ℚ) :
    (∑ h, ∑ j, (pairCoeff χ f h j)^2) = mean (fun B => mean (fun A => (f A B)^2)) := by
  have iter (h : Form F (d+e)) (j : Form F d) :
      pairCoeff χ f h j = coeff χ (fun B => coeff χ (fun A => f A B) h) j := by
    unfold pairCoeff coeff
    simp only [div_mul_eq_mul_div, sum_mul, mul_assoc, ← sum_div, div_div]
    rw [mul_comm (size F d)]
  simp_rw [iter, parseval]
  rw [← sum_div, sum_comm]
  simp_rw [parseval]
  rfl

theorem high_rank_bound (χ : Sign F) (hde : d ≤ e) (f : Form F (d+e) → Form F d → ℚ)
    (C : ℕ) (S : Finset (Form F (d+e))) (hS : ∀ h ∈ S, C ≤ rank hde h) :
    (∑ h ∈ S, (∑ j ∈ univ.image (dual h), (pairCoeff χ f h j)^2) /
      (Fintype.card F : ℚ)^rank hde h) ≤
      mean (fun B => mean (fun A => (f A B)^2)) / (Fintype.card F : ℚ)^C := by
  have hq : 1 ≤ (Fintype.card F : ℚ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hc : 0 < (Fintype.card F : ℚ)^C := pow_pos (lt_of_lt_of_le zero_lt_one hq) _
  have nonneg (h : Form F (d+e)) (T : Finset (Form F d)) :
      0 ≤ ∑ j ∈ T, (pairCoeff χ f h j)^2 := sum_nonneg (fun j _ => sq_nonneg _)
  rw [← parseval_pair χ, sum_div]
  calc
    _ ≤ ∑ h ∈ S, (∑ j, (pairCoeff χ f h j)^2) / (Fintype.card F : ℚ)^C := by
      apply sum_le_sum
      intro h hh
      refine (div_le_div_of_nonneg_left (nonneg h _) hc
        (pow_le_pow_right₀ hq (hS h hh))).trans ?_
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)) hc.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun h _ _ => div_nonneg (nonneg h univ) hc.le)

end
end OneWay.Mixing

end
section
/- OneWay.Quantum -/

namespace OneWay.Quantum
open Identity Phase Finset
noncomputable section

abbrev Vec (K : Type*) := K → ℝ

variable {K H : Type*} [Fintype K] [Fintype H]

def normSq (v : Vec K) : ℝ := ∑ i, (v i)^2

def born (ok : K → Bool) (v : Vec K) : ℝ :=
  ∑ i, if ok i then (v i)^2 else 0

def combine (a b : ℝ) (u v : Vec K) : Vec K := fun i => a*u i + b*v i

structure Gate (K : Type*) [Fintype K] where
  run : Vec K → Vec K
  linear : ∀ a b u v, run (combine a b u v) = combine a b (run u) (run v)
  preserves : ∀ v, normSq (run v) = normSq v

structure Protocol (A B K : Type*) [Fintype K] where
  send : A → Vec K
  normed : ∀ x, normSq (send x) = 1
  decode : B → Gate K
  accept : B → K → Bool

def probability {A B : Type*} (p : Protocol A B K) (x : A) (y : B) : ℝ :=
  born (p.accept y) ((p.decode y).run (p.send x))

def Gate.id : Gate K := ⟨fun v => v, fun _ _ _ _ => rfl, fun _ => rfl⟩
def Gate.after (U V : Gate K) : Gate K where
  run s := U.run (V.run s)
  linear a b u v := by rw [V.linear, U.linear]
  preserves s := by rw [U.preserves, V.preserves]

private theorem Gate.scale (U : Gate K) (c : ℝ) (v : Vec K) :
    U.run (fun i => c*v i) = fun i => c*U.run v i := by
  have h := U.linear c 0 v v
  unfold combine at h
  simpa only [zero_mul, add_zero] using h

def tensor (v : Vec K) (w : Vec H) : Vec (K × H) := fun i => v i.1 * w i.2

theorem norm_tensor (v : Vec K) (w : Vec H) :
    normSq (tensor v w) = normSq v * normSq w := by
  simp only [normSq, Fintype.sum_prod_type, tensor, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

def Gate.first (U : Gate K) : Gate (K × H) where
  run v i := U.run (fun j => v (j,i.2)) i.1
  linear a b v w := by
    funext i
    exact congrFun (U.linear a b (fun j => v (j,i.2)) (fun j => w (j,i.2))) i.1
  preserves v := by
    simp only [normSq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => U.preserves (fun j => v (j,i)))

def Gate.second (U : Gate H) : Gate (K × H) where
  run v i := U.run (fun j => v (i.1,j)) i.2
  linear a b v w := by
    funext i
    exact congrFun (U.linear a b (fun j => v (i.1,j)) (fun j => w (i.1,j))) i.2
  preserves v := by
    simp only [normSq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => U.preserves (fun j => v (i,j)))

def Gate.parallel (U : Gate K) (V : Gate H) : Gate (K × H) :=
  U.first.after V.second

theorem run_parallel (U : Gate K) (V : Gate H) (u : Vec K) (v : Vec H) :
    (U.parallel V).run (tensor u v) = tensor (U.run u) (V.run v) := by
  funext i
  change U.run (fun j => V.run (fun l => u j * v l) i.2) i.1 = U.run u i.1 * V.run v i.2
  simp only [V.scale]
  simp_rw [mul_comm _ (V.run v i.2)]
  rw [U.scale]

theorem born_parallel (o : K → Bool) (p : H → Bool) (u : Vec K) (v : Vec H) :
    born (fun i : K × H => o i.1 && p i.2) (tensor u v) = born o u * born p v := by
  simp only [born, tensor, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases o i <;> cases p j <;> simp [mul_pow]

def Protocol.parallel {A B : Type*} (p : Protocol A B K) (r : Protocol A B H) :
    Protocol A B (K × H) where
  send x := tensor (p.send x) (r.send x)
  normed x := by rw [norm_tensor, p.normed, r.normed, one_mul]
  decode y := (p.decode y).parallel (r.decode y)
  accept y i := p.accept y i.1 && r.accept y i.2

theorem probability_parallel {A B : Type*} (p : Protocol A B K) (r : Protocol A B H)
    (x : A) (y : B) :
    probability (p.parallel r) x y = probability p x y * probability r x y := by
  simp only [probability, Protocol.parallel, run_parallel, born_parallel]

def hadamard (h : ℝ) (hh : h^2 = 1/2) : Gate (Bool × K) where
  run v i := h * (if i.1 then v (false,i.2) - v (true,i.2)
                          else v (false,i.2) + v (true,i.2))
  linear a b u v := by
    funext i
    rcases i with ⟨b',i⟩
    cases b' <;> simp [combine] <;> ring
  preserves v := by
    simp only [normSq, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, ← Finset.sum_add_distrib, mul_pow, hh]
    apply Finset.sum_congr rfl
    intro i _
    ring

def alignGate (phase : K → ℝ) (σ : K → K)
    (hs : ∀ i, phase i ^ 2 = 1) (hσ : Function.Bijective σ) : Gate (Bool × K) where
  run v i := if i.1 then v (true,σ i.2) else phase i.2 * v (false,i.2)
  linear a b u v := by
    funext i
    rcases i with ⟨b',i⟩
    cases b' <;> simp [combine]; ring
  preserves v := by
    simp only [normSq, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, mul_pow, hs, one_mul]
    rw [hσ.sum_comp (fun i => v (true,i)^2)]

variable {F : Type} [Field F] [Fintype F] {a : ℕ}

abbrev Register (F : Type) := Bool × Label F

theorem born_complement (o : K → Bool) (v : Vec K) :
    born o v + born (fun i => !o i) v = normSq v := by
  simp only [born, normSq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : o i = true <;> simp [h]

end
end OneWay.Quantum
namespace OneWay.Quantum
open Finset
noncomputable section
variable {K : Type*} [Fintype K]

end
end OneWay.Quantum

end
section
/- OneWay.Regular -/

namespace OneWay.Regular
open Communication Peeling Finset
noncomputable section
variable {X S M : Type} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype S]
variable (D : Prefixes X S)

theorem class_bound (C : ℕ) (v : X → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (small : ∀ x, v x ≤ 1)
    (piece : ∀ A s, Peeling.Regular D C A s → ∑ x ∈ A, v x ≤ A.card * δ)
    (A : Finset X) :
    ∑ x ∈ A, v x ≤ A.card * δ + Fintype.card X / (2:ℝ)^C := by
  have dec := decompose D C A
  induction dec with
  | @small A h =>
    have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    simp only [density,D.total,inter_univ,card_univ] at h
    have H := (div_lt_iff₀ hX).mp h
    have hh : (A.card:ℝ) < Fintype.card X / (2:ℝ)^C := by
      simpa [div_eq_mul_inv,mul_comm] using H
    have hl := sum_le_sum (s := A) (fun x _ => small x)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hl
    have : 0 ≤ (A.card:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd
    linarith
  | @peel A s h rest ih =>
    have h1 := piece _ _ h
    have h2 : (∑ x ∈ A ∩ D.fiber s, v x) + ∑ x ∈ A \ D.fiber s, v x = ∑ x ∈ A, v x := by
      rw [← sum_union]
      · congr 1; ext; simp; tauto
      · simp [Finset.disjoint_left]; tauto
    have h3 : ((A ∩ D.fiber s).card:ℝ) + (A \ D.fiber s).card = A.card := by
      exact_mod_cast card_inter_add_card_sdiff A (D.fiber s)
    rw [← h2, ← h3, add_mul]
    linarith

theorem message_bound [Fintype M] (C : ℕ) (enc : X → M) (v : M → X → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) (small : ∀ m x, v m x ≤ 1)
    (piece : ∀ m A s, Peeling.Regular D C A s → ∑ x ∈ A, v m x ≤ A.card * δ) :
    mean (uniform X) (fun x => v (enc x) x) ≤ δ + Fintype.card M / (2:ℝ)^C := by
  classical
  let F := fun m => univ.filter (fun x => enc x = m)
  have partition (u : M → X → ℝ) :
      (∑ m, ∑ x ∈ F m, u m x) = ∑ x, u (enc x) x := by
    simp only [F, sum_filter]
    rw [sum_comm]
    simp
  have count : (∑ m, ((F m).card:ℝ)) = Fintype.card X := by
    simpa using partition (fun _ _ => 1)
  have h := sum_le_sum (s := univ) (fun m _ =>
    class_bound D C (v m) δ hd (small m) (piece m) (F m))
  rw [partition, sum_add_distrib, ← sum_mul, count] at h
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  simp only [mean,uniform,← mul_sum]
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  apply (inv_mul_le_iff₀ hx).mpr
  convert h using 1; ring

variable {G Z : Type} [Fintype G] [Nonempty G] [Fintype Z] [Nonempty Z]
def bias (out : X → G → Z) (t : G × Z → Bool) (x : X) : ℝ :=
  mean (uniform (G × Z)) (fun i => bit (t (i.1, out x i.1)) - bit (t i))

def RegularMix (C : ℕ) (out : X → G → Z) (δ : ℝ) : Prop :=
  ∀ A s, Peeling.Regular D C A s → ∀ t : G × Z → Bool,
    ∑ x ∈ A, bias out t x ≤ A.card * δ

lemma tv_attained {I V : Type} [Fintype I] [Fintype V] (p : Law I) (u v : I → V) :
    ∃ t : V → Bool, tv p u v = mean p (fun i => bit (t (u i)) - bit (t (v i))) := by
  classical
  let d := fun y => push p u y - push p v y
  let t := fun y => decide (0 ≤ d y)
  refine ⟨t,?_⟩
  have h0 : ∑ y, d y = 0 := by
    have a := push_mean p u (fun _ => 1)
    have b := push_mean p v (fun _ => 1)
    simp only [mul_one, mean_const] at a b
    simp [d, Finset.sum_sub_distrib, a, b]
  have he (y : V) : d y * bit (t y) = (|d y| + d y)/2 := by
    by_cases h : 0 ≤ d y
    · simp [t,bit,h,abs_of_nonneg h]
    · simp [t,bit,h,abs_of_neg (lt_of_not_ge h)]
  rw [mean_sub, ← push_mean p u (fun y => bit (t y)), ← push_mean p v (fun y => bit (t y)),
      ← sum_sub_distrib]
  simp only [← sub_mul]
  change _ = ∑ y, d y * bit (t y)
  simp only [he, ← sum_div, sum_add_distrib, h0, add_zero]
  rfl

lemma uniform_prod {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (u : A × B → ℝ) :
    mean (uniform (A × B)) u = mean (uniform A) (fun x => mean (uniform B) (fun y => u (x,y))) := by
  simp only [mean,uniform,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
    Finset.mul_sum]
  simp [mul_assoc,mul_left_comm]

theorem leakage_bound (C c : ℕ) (out : X → G → Z) (δ : ℝ) (hd : 0 ≤ δ)
    (hm : RegularMix D C out δ) (enc : X → Fin (2^c)) :
    leakage enc out ≤ δ + (2:ℝ)^c/(2:ℝ)^C := by
  obtain ⟨t,ht⟩ := tv_attained (uniform (X × G × Z)) (planted enc out) (independent enc)
  rw [leakage,ht,uniform_prod]
  let v := fun m => bias out (fun i => t (m,i))
  change mean (uniform X) (fun x => v (enc x) x) ≤ _
  have hv (m) (x) : v m x ≤ 1 := by
    unfold v bias
    rw [← mean_const (uniform (G × Z)) 1]
    apply mean_mono
    intro i
    unfold bit
    split <;> split <;> norm_num
  simpa using message_bound D C enc v δ hd hv (fun m A s h => hm A s h _)

end
end OneWay.Regular

end
section
/- OneWay.Orbit -/

namespace OneWay.Orbit
open Identity Phase Communication Sampling Finset Polynomial
noncomputable section
open scoped Classical
variable {F : Type} [Field F] {d : ℕ}

abbrev «GL» (F : Type) [Field F] := {g : Mat F // det g ≠ 0}

instance [Fintype F] : Fintype («GL» F) := by classical unfold «GL»; infer_instance
instance : Nonempty («GL» F) := ⟨⟨![1,0,0,1], by simp [det]⟩⟩

def Hit (A B : Form F d) (g : «GL» F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ moved g.val A = C c * chart B

lemma row_bound (a b : F) (k : ℕ) : ((row a b)^k).natDegree ≤ k := by
  have h : (row a b).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
  simpa using natDegree_pow_le_of_le k h

lemma row_top (a b : F) (k : ℕ) : ((row a b)^k).coeff k = b^k := by
  have h : (row a b).natDegree ≤ 1 := by simpa using row_bound a b 1
  simpa [row] using coeff_pow_of_natDegree_le (m := k) h

theorem moved_top (g : Mat F) (A : Form F d) :
    (moved g A).coeff d = atPair A (g 1) (g 3) := by
  unfold moved atPair
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  have h := coeff_mul_add_eq_of_natDegree_le
    (row_bound (g 0) (g 1) (d-i.val)) (row_bound (g 2) (g 3) i.val)
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt), row_top, row_top] at h
  rw [coeff_C_mul,h]

lemma chart_top (B : Form F d) : (chart B).coeff d = atPair B 0 1 := by
  have h := moved_top ![1,0,0,1] B
  simpa [moved,row,chart] using h

theorem evaluate (g : Mat F) (A B : Form F d) (c : F)
    (h : moved g A = C c * chart B) (x y : F) :
    atPair A (g 0*x+g 1*y) (g 2*x+g 3*y) = c*atPair B x y := by
  by_cases hx : x=0
  · have e := congrArg (fun p : Polynomial F => p.coeff d) h
    simp only [moved_top,coeff_C_mul,chart_top] at e
    have a := atPair_scale A y (g 1) (g 3)
    have b := atPair_scale B y 0 1
    rw [hx,mul_zero,mul_zero,zero_add,zero_add,mul_comm (g 1),mul_comm (g 3),a,e]
    simp only [mul_zero,mul_one] at b
    rw [b]; ring
  · have e := congrArg (fun p : Polynomial F => p.eval (y/x)) h
    simp only [moved_eval,eval_mul,eval_C,chart_eval] at e
    have aux (u v : F) : u*x+v*y = x*(u+v*(y/x)) := by field_simp
    have b := atPair_scale B x 1 (y/x)
    rw [mul_one,mul_div_cancel₀ _ hx] at b
    rw [aux,aux,atPair_scale,e,b]; ring

def shear (t r : F) (g : Mat F) : Mat F :=
  ![g 0 + r*t*(g 0+g 1*t),g 1 - r*(g 0+g 1*t),
    g 2 + r*t*(g 2+g 3*t),g 3 - r*(g 2+g 3*t)]

lemma shear_det (t r : F) (g : Mat F) : det (shear t r g) = det g := by
  simp [det,shear]; ring

lemma shear_inv (t r : F) (g : Mat F) : shear t (-r) (shear t r g) = g := by
  funext i
  fin_cases i <;> simp [shear] <;> ring

def perm (t r : F) : «GL» F ≃ «GL» F where
  toFun g := ⟨shear t r g.val,by rw [shear_det]; exact g.property⟩
  invFun g := ⟨shear t (-r) g.val,by rw [shear_det]; exact g.property⟩
  left_inv g := Subtype.ext (shear_inv t r g.val)
  right_inv g := Subtype.ext (by simpa using shear_inv t (-r) g.val)

variable [Fintype F]

lemma exists_direction (B : Form F d) (hne : B ≠ 0) (hd : d < Fintype.card F) :
    ∃ t : F, atPair B 1 t ≠ 0 := by
  by_contra! h
  have he : (univ : Finset F).card ≤ (chart B).natDegree := by
    apply card_le_degree_of_subset_roots
    intro z _
    exact (mem_roots (chart_nonzero B hne)).mpr (by simp [IsRoot,chart_eval,h])
  exact (not_le_of_gt hd) (he.trans (chart_degree B))

lemma count (A B : Form F d) (hd : 0 < d) (t : F) (ht : atPair B 1 t ≠ 0) (g : «GL» F) :
    (univ.filter fun r => Hit A B (perm t r g)).card ≤ d := by
  let a := atPair A (g.val 0+g.val 1*t) (g.val 2+g.val 3*t)
  let b := atPair A (g.val 1) (g.val 3)
  let h := moved ![0,1,1,t] B - C (b * atPair B 1 t / a)
  have hnon : h ≠ 0 := by
    intro he
    have := congrArg (fun p : Polynomial F => p.coeff d) he
    simp [h,moved_top,coeff_C,hd.ne',ht] at this
  have hdeg : h.natDegree ≤ d := (natDegree_sub_le _ _).trans
    (max_le (moved_degree _ _) (by simp))
  refine le_trans ?_ hdeg
  apply card_le_degree_of_subset_roots
  intro r hr
  obtain ⟨c,hc,he⟩ := (mem_filter.mp hr).2
  change moved (shear t r g.val) A = C c * chart B at he
  have ha : a = c * atPair B 1 t := by
    have h₁ := evaluate _ _ _ _ he 1 t
    simp [shear] at h₁
    unfold a
    rw [← h₁]
    congr 1 <;> ring
  have hb : b = c * atPair B r (1+t*r) := by
    have h₁ := evaluate _ _ _ _ he r (1+t*r)
    simp [shear] at h₁
    unfold b
    rw [← h₁]
    congr 1 <;> ring
  apply (mem_roots hnon).mpr
  change h.eval r = 0
  simp [h,moved_eval,ha,hb]
  field_simp; ring

lemma shifted (A B : Form F d) (hd : 0 < d) (t : F) (ht : atPair B 1 t ≠ 0) (g : «GL» F) :
    mean (uniform F) (fun r => flag (Hit A B (perm t r g))) ≤ (d:ℝ)/Fintype.card F := by
  simp only [mean,uniform,flag,← mul_sum,sum_boole]
  rw [inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count A B hd t ht g

theorem bound (A B : Form F d) (hd : 0 < d) (hB : B ≠ 0) :
    mean (uniform («GL» F)) (fun g => flag (Hit A B g)) ≤ (d:ℝ)/Fintype.card F := by
  by_cases large : Fintype.card F ≤ d
  · have h := mean_mono (uniform («GL» F)) (fun g => flag_le (Hit A B g))
    rw [mean_const] at h
    refine h.trans ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
    exact_mod_cast large
  obtain ⟨t,ht⟩ := exists_direction B hB (by omega)
  have h := mean_mono (uniform («GL» F)) (shifted A B hd t ht)
  rw [mean_const,mean_swap] at h
  have hh (r : F) : mean (uniform («GL» F)) (fun g => flag (Hit A B (perm t r g))) =
      mean (uniform («GL» F)) (fun g => flag (Hit A B g)) := by
    exact (perm t r).sum_comp (fun g => (uniform («GL» F)).w g * flag (Hit A B g))
  simpa only [hh,mean_const] using h

end
end OneWay.Orbit

end
section
/- OneWay.Resampling -/

namespace OneWay.Resampling
open Sampling Communication Moment Finset
noncomputable section
variable {I T G J : Type} [Fintype I] [Fintype T] [Fintype G] [Fintype J] [DecidableEq J]

end
end OneWay.Resampling

end
section
/- OneWay.Success -/

namespace OneWay.Success
open Communication Sampling Finset
noncomputable section
variable {G X : Type} [Fintype G] [Nonempty G] [Fintype X] {C : ℕ}

end
end OneWay.Success

end
section
/- OneWay.LowRank -/

namespace OneWay.LowRank
open Finset Classical OneWay.Identity OneWay.Phase OneWay.Mixing
noncomputable section

private lemma sum_div {ι : Type*} (s : Finset ι) (f : ι → ℚ) (a : ℚ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by simp [div_eq_mul_inv, sum_mul]

theorem increasing_geometric (x : ℚ) (hx : 2 ≤ x) (n : ℕ) :
    (∑ i ∈ range (n+1), x^i) ≤ 2*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have hy := mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith : 0 ≤ x) n)
    linarith

theorem decreasing_geometric (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (n : ℕ) :
    (∑ i ∈ range n, x^(i+1)) ≤ 2*x := by
  have aux : (∑ i ∈ range n, x^(i+1)) + 2*x^(n+1) ≤ 2*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ x (n+1)]
      have hy := mul_le_mul_of_nonneg_left hx' (pow_nonneg hx (n+1))
      linarith
  linarith [pow_nonneg hx (n+1)]

theorem sum_low {ι : Type*} (s : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ s, 0 < r i) (w : ι → ℚ) (q : ℚ) (N : ℕ) :
    (∑ i ∈ s.filter (fun i => r i ≤ N), w i / q^(r i)) =
      ∑ j ∈ range N, (∑ i ∈ s.filter (fun i => r i = j+1), w i) / q^(j+1) := by
  let t := s.filter (fun i => r i ≤ N)
  have hm (i) (hi : i ∈ t) : r i - 1 ∈ range N := by
    obtain ⟨his,hrN⟩ := mem_filter.mp hi
    have := hr i his
    exact mem_range.mpr (by omega)
  change (∑ i ∈ t, _) = _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j hj
  rw [sum_div]
  have eq : t.filter (fun i => r i - 1 = j) = s.filter (fun i => r i = j+1) := by
    ext i
    simp only [t, mem_filter]
    by_cases hi : i ∈ s
    · have := hr i hi
      have := mem_range.mp hj
      simp only [hi, true_and]
      omega
    · simp [hi]
  rw [eq]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem low_geometric {ι : Type*} (s : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ s, 0 < r i) (w : ι → ℚ) (q : ℚ) (hq : 0 < q)
    (N : ℕ) (A B : ℚ) (hB : 2 ≤ B^2) (hsmall : B^4/q ≤ 1/2)
    (hlevel : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      (∑ i ∈ s.filter (fun i => r i = j), w i) ≤ A^2 * ∑ u ∈ range (2*j+1), B^(2*u)) :
    (∑ i ∈ s.filter (fun i => r i ≤ N), w i / q^(r i)) ≤ 4*A^2*(B^4/q) := by
  have h4 : 0 ≤ B^4 := by rw [show B^4 = (B^2)^2 by ring]; exact sq_nonneg _
  have h2 : 0 ≤ 2*A^2 := mul_nonneg (by decide) (sq_nonneg _)
  rw [sum_low s r hr]
  calc
    _ ≤ ∑ j ∈ range N, (2*A^2) * (B^4/q)^(j+1) := by
      apply sum_le_sum
      intro j hj
      have he := hlevel (j+1) (by omega) (by have := mem_range.mp hj; omega)
      have hh := increasing_geometric (B^2) hB (2*(j+1))
      simp only [← pow_mul] at hh
      have h' := he.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg A))
      refine (div_le_div_of_nonneg_right h' (pow_nonneg hq.le _)).trans_eq ?_
      rw [div_pow, ← pow_mul, show 2*(2*(j+1))=4*(j+1) by omega]
      ring
    _ ≤ 4*A^2*(B^4/q) := by
      rw [← mul_sum]
      have hh := decreasing_geometric (B^4/q) (div_nonneg h4 hq.le) hsmall N
      exact (mul_le_mul_of_nonneg_left hh h2).trans_eq (by ring)

variable {F : Type*} [Field F] [Fintype F] {d e : ℕ}

private lemma size_pos : 0 < size F d := by
  unfold size
  exact Nat.cast_pos.mpr Fintype.card_pos

private lemma mean_le (u v : Form F d → ℚ) (hv : ∀ z, u z ≤ v z) :
    mean u ≤ mean v :=
  div_le_div_of_nonneg_right (sum_le_sum (fun z _ => hv z)) size_pos.le

private lemma mean_const (a : ℚ) : mean (fun _ : Form F d => a) = a := by
  unfold mean
  rw [sum_const, nsmul_eq_mul]
  change size F d * a / size F d = a
  exact mul_div_cancel_left₀ _ size_pos.ne'

theorem mean_square (w : Form F d → ℚ) :
    (mean w)^2 ≤ mean (fun z => (w z)^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq univ w (fun _ => (1 : ℚ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ, mul_one] at cs
  change (∑ z, w z)^2 ≤ (∑ z, (w z)^2) * size F d at cs
  unfold mean
  rw [div_pow]
  exact (div_le_div_of_nonneg_right cs (sq_nonneg _)).trans_eq (by field_simp [size_pos.ne'])

def tv (f : Form F (d+e) → Form F d → ℚ) : ℚ :=
  mean (fun L : Form F e => mean (fun z =>
    |output f L z - mean (fun B => mean (fun A => f A B))|)) / 2

def energy (χ : Sign F) (f : Form F (d+e) → Form F d → ℚ) (h : Form F (d+e)) :=
  ∑ j ∈ univ.image (dual h), (pairCoeff χ f h j)^2

def rankEnergy (χ : Sign F) (hde : d ≤ e) (f : Form F (d+e) → Form F d → ℚ) (r : ℕ) :=
  ∑ h ∈ (univ.erase 0).filter (fun h => rank hde h = r), energy χ f h

theorem mixing_tv_sq (χ : Sign F) (hde : d ≤ e) (f : Form F (d+e) → Form F d → ℚ)
    (N : ℕ) (M A B : ℚ) (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ M)
    (hB : 2 ≤ B^2) (hsmall : B^4/(Fintype.card F : ℚ) ≤ 1/2)
    (hlevel : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      rankEnergy χ hde f r ≤ A^2 * ∑ u ∈ range (2*r+1), B^(2*u)) :
    4 * (tv f)^2 ≤ 4*A^2*(B^4 / (Fintype.card F : ℚ)) + M^2 / (Fintype.card F : ℚ)^(N+1) := by
  let q : ℚ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let W (L : Form F e) (z : Form F (d+e)) := output f L z - mean (fun y => mean (fun x => f x y))
  have hc : 4 * (tv f)^2 ≤ mean (fun L => mean (fun z => (W L z)^2)) := by
    change 4 * (mean (fun L => mean (fun z => |W L z|)) / 2)^2 ≤ _
    rw [show ∀ t : ℚ, 4 * (t/2)^2 = t^2 by intro t; ring]
    refine (mean_square _).trans (mean_le _ _ ?_)
    intro L
    simpa only [sq_abs] using mean_square (fun z => |W L z|)
  have hm : mean (fun y => mean (fun x => (f x y)^2)) ≤ M^2 := by
    refine (mean_le _ (fun _ => M^2) ?_).trans_eq (mean_const _)
    intro y
    refine (mean_le _ (fun _ => M^2) ?_).trans_eq (mean_const _)
    intro x
    exact (sq_le_sq₀ (hf x y).1 ((hf x y).1.trans (hf x y).2)).2 (hf x y).2
  let s := (univ : Finset (Form F (d+e))).erase 0
  let p := fun h : Form F (d+e) => rank hde h ≤ N
  have hp (h) (hh : h ∈ s) : 0 < rank hde h := rank_pos hde h (mem_erase.mp hh).1
  have lo := low_geometric s (rank hde) hp (energy χ f) q hq N A B hB hsmall hlevel
  have hi := high_rank_bound χ hde f (N+1) (s.filter (fun h => ¬ p h))
    (fun h hh => Nat.succ_le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hh).2))
  refine hc.trans ?_
  unfold W
  rw [mixing χ hde]
  change (∑ h ∈ s, energy χ f h / q ^ rank hde h) ≤ _
  rw [← sum_filter_add_sum_filter_not s p]
  exact add_le_add lo (hi.trans (div_le_div_of_nonneg_right hm (pow_nonneg hq.le _)))

end
end OneWay.LowRank

namespace OneWay.LowRank
open Finset Classical OneWay.Identity OneWay.Phase OneWay.Mixing
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {d e : ℕ}

end
end OneWay.LowRank

end
section
/- OneWay.Bridge -/

namespace OneWay.Bridge
open Target Peeling Communication
open scoped Classical
noncomputable section

abbrev A (k : ℕ) := Identity.Alice (Family.F k) (k-1)
abbrev B (k : ℕ) := Identity.Bob (Family.F k) (k-1)

end
end OneWay.Bridge

end
section
/- OneWay.Deletion -/

namespace OneWay.Deletion
open Communication Sampling Resampling Moment Prune Finset
noncomputable section
variable {G J : Type} [Fintype G] [Nonempty G] [Fintype J] [DecidableEq J]

end
end OneWay.Deletion

end
section
/- OneWay.Partner -/

namespace OneWay.Partner
open Finset Communication Sampling Success Reassembly
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V]

variable {G : Type} [Fintype G] [Nonempty G]

end
end OneWay.Partner

end
section
/- OneWay.Energy -/

namespace OneWay.Energy
open Finset Classical OneWay.Identity OneWay.Phase OneWay.Mixing
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {d e : ℕ}

abbrev Pair (F : Type*) (d e : ℕ) := Σ _ : Form F (d+e), Form F d

def pairs (hde : d ≤ e) (r : ℕ) : Finset (Pair F d e) :=
  ((univ.erase 0).filter (fun h => rank hde h = r)).sigma (fun h => univ.image (dual h))

def wave (χ : Sign F) (p : Pair F d e) (x : Form F (d+e)) (y : Form F d) : ℚ :=
  character χ p.fst x * character χ p.snd y

private lemma separates (χ : Sign F) (x y : Form F d)
    (h : ∀ z, character χ x z = character χ y z) : x = y := by
  by_contra hn
  have symm (v w : Form F d) : character χ v w = character χ w v := by
    simp only [character, dot, mul_comm]
  have he (z : Form F d) : character χ z x = character χ z y :=
    (symm z x).trans ((h z).trans (symm y z))
  have hc := orthogonal χ x y
  simp only [he, if_neg hn, orthogonal, if_true] at hc
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : size F d ≠ 0) hc

theorem unique (χ : Sign F) (p q : Pair F d e) (a b : ℚ) (ha : a^2 = 1)
    (h : ∀ x y, a * wave χ p x y = b * wave χ q x y) : p = q := by
  have hzero : a = b := by simpa [wave, character, dot, χ.zero] using h 0 0
  subst b
  have hn : a ≠ 0 := by intro h'; simp [h'] at ha
  have hw (x y) := mul_left_cancel₀ hn (h x y)
  have hx := separates χ p.fst q.fst (fun z => by
    simpa [wave, character, dot, χ.zero] using hw z 0)
  have hy := separates χ p.snd q.snd (fun z => by
    simpa [wave, character, dot, χ.zero] using hw 0 z)
  exact Sigma.ext hx (heq_of_eq hy)

variable {Ω : Type*} [Fintype Ω]

def coefficient (f : Form F (d+e) → Form F d → ℚ) (A : ℚ)
    (ψ : Ω → Form F (d+e) → Form F d → ℚ) (i : Ω) : ℚ :=
  (∑ y, ∑ x, f x y / A * ψ i x y) / (size F d * size F (d+e))

def level (f : Form F (d+e) → Form F d → ℚ) (A : ℚ)
    (ψ : Ω → Form F (d+e) → Form F d → ℚ) (supportSize : Ω → ℕ) (u : ℕ) :=
  ∑ i ∈ univ.filter (fun i => supportSize i = u), (coefficient f A ψ i)^2

def Pullback (χ : Sign F) (hde : d ≤ e)
    (ψ : Ω → Form F (d+e) → Form F d → ℚ) (supportSize : Ω → ℕ) (r : ℕ) : Prop :=
  ∀ p ∈ pairs hde r, ∃ i a, supportSize i ≤ 2*r ∧ a^2 = 1 ∧
    ∀ x y, ψ i x y = a * wave χ p x y

omit [Fintype Ω] in
private lemma coefficient_sq (χ : Sign F) (p : Pair F d e)
    (f : Form F (d+e) → Form F d → ℚ) (A : ℚ) (hA : A ≠ 0)
    (ψ : Ω → Form F (d+e) → Form F d → ℚ) (i : Ω) (a : ℚ)
    (ha : a^2 = 1) (hw : ∀ x y, ψ i x y = a * wave χ p x y) :
    (pairCoeff χ f p.fst p.snd)^2 = A^2 * (coefficient f A ψ i)^2 := by
  have hex (x y) : f x y / A * ψ i x y = a / A * (f x y * wave χ p x y) := by
    rw [hw]; ring
  have eq : coefficient f A ψ i = a / A * pairCoeff χ f p.fst p.snd := by
    simp only [coefficient, hex, ← mul_sum, wave, pairCoeff, mul_div_assoc]
  rw [eq, mul_pow, div_pow, ha]
  field_simp

theorem rank_bound (χ : Sign F) (hde : d ≤ e)
    (f : Form F (d+e) → Form F d → ℚ) (A B : ℚ) (hA : A ≠ 0)
    (ψ : Ω → Form F (d+e) → Form F d → ℚ) (supportSize : Ω → ℕ)
    (r : ℕ) (pull : Pullback χ hde ψ supportSize r)
    (levels : ∀ u ≤ 2*r, level f A ψ supportSize u ≤ B^(2*u)) :
    LowRank.rankEnergy χ hde f r ≤ A^2 * ∑ u ∈ range (2*r+1), B^(2*u) := by
  let P := pairs (F := F) hde r
  have all : ∀ p : ↥P, ∃ i a, supportSize i ≤ 2*r ∧ a^2 = 1 ∧
      ∀ x y, ψ i x y = a * wave χ p.val x y := fun p => pull p.val p.property
  choose g a hs ha hw using all
  have hg : Function.Injective g := by
    intro p q he
    apply Subtype.ext
    exact unique χ _ _ _ _ (ha p) (fun x y => by rw [← hw, ← hw, he])
  let t := P.attach.image g
  let v := fun i => (coefficient f A ψ i)^2
  have hmap : ∀ i ∈ t, supportSize i ∈ range (2*r+1) := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (hs p))
  have hl : (∑ i ∈ t, v i) ≤ ∑ u ∈ range (2*r+1), B^(2*u) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_le_sum
    intro u hu
    refine le_trans ?_ (levels u (Nat.le_of_lt_succ (mem_range.mp hu)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ t))
      (fun _ _ _ => sq_nonneg _)
  have heq : LowRank.rankEnergy χ hde f r = A^2 * ∑ i ∈ t, v i := by
    unfold LowRank.rankEnergy LowRank.energy
    rw [sum_sigma']
    change (∑ p ∈ P, (pairCoeff χ f p.fst p.snd)^2) = _
    rw [← sum_attach P, show t = P.attach.image g from rfl, sum_image hg.injOn, mul_sum]
    exact sum_congr rfl (fun p _ => coefficient_sq χ p.val f A hA ψ (g p) (a p) (ha p) (hw p))
  rw [heq]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg A)

end
end OneWay.Energy

namespace OneWay.Energy
open Finset Classical OneWay.Identity OneWay.Phase OneWay.Mixing
noncomputable section
variable {F : Type*} [Field F] {d e : ℕ}

abbrev Space (F : Type*) (d e : ℕ) := Form F (d+e) × Form F d

def functional (p : Pair F d e) : Space F d e →ₗ[F] F where
  toFun w := dot p.fst w.1 + dot p.snd w.2
  map_add' x y := by
    simp [dot, mul_add, sum_add_distrib]; abel
  map_smul' a w := by
    simp [dot, mul_add, mul_sum, mul_left_comm]

def Multiple {r n : ℕ} (D : Form F r) (x : Form F n) : Prop :=
  ∃ A : Form F (n-r), HEq x (product D A)

private lemma row_heq (h : ℕ → F) {n m : ℕ} (hn : n = m)
    (v : Form F n) (w : Form F m) (hv : HEq v w) :
    Hankel.row h v 0 = Hankel.row h w 0 := by
  subst n
  rw [eq_of_heq hv]

private lemma as_row (p x : Form F d) : dot p x = Hankel.row (extend p) x 0 := by
  simp only [dot, Hankel.row, zero_add, extend]
  apply sum_congr rfl
  intro i _
  rw [dif_pos i.isLt, mul_comm]

private lemma as_row_dual (h : Form F (d+e)) (L : Form F e) (y : Form F d) :
    dot (dual h L) y = Hankel.row (Hankel.row (extend h) L) y 0 := by
  simp [dot, dual, Hankel.imageValue, Hankel.row, mul_comm]

theorem vanishes [Fintype F] (hde : d ≤ e) (r : ℕ) (hr : r ≤ d)
    (p : Pair F d e) (hp : p ∈ pairs hde r) :
    ∃ D : Form F r, D ≠ 0 ∧ ∀ w : Space F d e,
      Multiple D w.1 → Multiple D w.2 → functional p w = 0 := by
  obtain ⟨hh,hj⟩ := mem_sigma.mp hp
  have he := (mem_filter.mp hh).2
  obtain ⟨L,_,hL⟩ := mem_image.mp hj
  subst r
  obtain ⟨D,hn,hx,hy⟩ := common_divisor hde p.fst hr
  refine ⟨D,hn,?_⟩
  rintro w ⟨x,hxx⟩ ⟨y,hyy⟩
  change dot p.fst w.1 + dot p.snd w.2 = 0
  rw [as_row, ← hL, as_row_dual, row_heq _ (by omega) _ _ hxx,
    row_heq _ (by omega) _ _ hyy, hx, hy, add_zero]

variable {I S : Type*} [Fintype I]

def localWave (χ : Sign F) (L : I → Space F d e →ₗ[F] F) (offset : I → F)
    (ξ : I → F) (x : Form F (d+e)) (y : Form F d) : ℚ :=
  χ.value (∑ i, ξ i * (L i (x,y) + offset i))

end
end OneWay.Energy

namespace OneWay.Energy
open OneWay.Identity OneWay.Mixing Polynomial
noncomputable section
variable {F : Type*} [Field F] {n r : ℕ}

theorem chart_of_coeff (p : Polynomial F) (h : p.natDegree ≤ n) :
    chart (fun i : Fin (n+1) => p.coeff i.val) = p := by
  ext i
  by_cases hi : i < n+1
  · exact chart_coeff (fun j : Fin (n+1) => p.coeff j.val) ⟨i,hi⟩
  · have hg : n < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((chart_degree _).trans_lt hg),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt hg)]

private lemma chart_heq {m : ℕ} (hn : n = m) (x : Form F n) (y : Form F m)
    (h : chart x = chart y) : HEq x y := by
  subst m
  exact heq_of_eq (chart_injective h)

def ResidueZero (D : Form F r) (x : Form F n) :=
  chart D ∣ chart x ∧ ∀ j < r - (chart D).natDegree, (chart x).coeff (n-j) = 0

theorem multiple_of_residue (D : Form F r) (hD : D ≠ 0) (x : Form F n)
    (hr : r ≤ n) (zero : ResidueZero D x) : Multiple D x := by
  obtain ⟨⟨p,hp⟩,hi⟩ := zero
  have deg : p.natDegree ≤ n-r := by
    by_cases hz : p = 0
    · simp [hz]
    have hx := chart_degree x
    have hd := chart_degree D
    have hn : chart x ≠ 0 := hp.symm ▸ mul_ne_zero (chart_nonzero D hD) hz
    have he : (chart x).natDegree = (chart D).natDegree + p.natDegree := by
      rw [hp, natDegree_mul (chart_nonzero D hD) hz]
    by_contra! hbad
    have ht := hi (n - (chart x).natDegree) (by omega)
    rw [Nat.sub_sub_self hx, coeff_natDegree] at ht
    exact (leadingCoeff_ne_zero.mpr hn) ht
  let A : Form F (n-r) := fun i => p.coeff i.val
  refine ⟨A,chart_heq (by omega) _ _ ?_⟩
  rw [product_chart, show chart A = p from chart_of_coeff p deg, mul_comm, hp]

end
end OneWay.Energy

namespace OneWay.Energy
open OneWay.Identity Finset Classical Polynomial
noncomputable section
variable {F I S : Type*} [Field F] {d e : ℕ} (block : I → S)
    (L : I → Space F d e →ₗ[F] F)

end
end OneWay.Energy

end
section
/- OneWay.Main -/

namespace OneWay
open Bridge
noncomputable section

abbrev Bits (n : ℕ) := Fin (2^n)
abbrev AliceBits (k : ℕ) := Bits ((3*k-1)*Family.m k)
abbrev BobBits (k : ℕ) := Bits ((3*k+3)*Family.m k)

def readAlice (k : ℕ) (hk : 16 ≤ k) : AliceBits k ≃ A k :=
  (Fintype.equivFinOfCardEq (Family.card_alice k hk)).symm

def readBob (k : ℕ) (hk : 16 ≤ k) : BobBits k ≃ B k :=
  (Fintype.equivFinOfCardEq (Family.card_bob k hk)).symm

def problem (k : ℕ) (hk : 16 ≤ k) (x : AliceBits k) (y : BobBits k) : Bool :=
  Identity.test (readAlice k hk x) (readBob k hk y)

end
end OneWay

end
section
/- OneWay.Direct -/

namespace OneWay.Direct
open Finset Prune
noncomputable section
variable {X I B : Type} [DecidableEq X] [DecidableEq B]

variable {N : Type} [DecidableEq N]

end
end OneWay.Direct

end
section
/- OneWay.FiberTest -/

namespace OneWay.FiberTest
open Finset Identity Communication
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def U (v : X → ℝ) := (Fintype.card X : ℝ)⁻¹ * ∑ x, v x
lemma ue [Nonempty X] (v : X → ℝ) : U v = mean (uniform X) v := by
  simp only [U,mean,uniform,mul_sum]
lemma const [Nonempty X] (a : ℝ) : U (fun _ : X => a) = a := by rw [ue,mean_const]
lemma add (a b : X → ℝ) : U (fun x => a x+b x) = U a + U b := by
  simp only [U,sum_add_distrib,mul_add]
lemma sub (a b : X → ℝ) : U (fun x => a x-b x) = U a - U b := by
  simp only [U,sum_sub_distrib,mul_sub]
lemma scale (t : ℝ) (a : X → ℝ) : U (fun x => t*a x) = t*U a := by
  simp only [U,← mul_sum,mul_left_comm]
lemma right (a : X → ℝ) (t : ℝ) : U (fun x => a x*t) = U a*t := by
  simp only [U,← sum_mul,mul_assoc]
lemma mono {a b : X → ℝ} (h : ∀ x, a x ≤ b x) : U a ≤ U b :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => h x)) (by positivity)
lemma swap (a : X → Y → ℝ) : U (fun x => U (a x)) = U (fun y => U (fun x => a x y)) := by
  simp only [U,← mul_sum]
  rw [sum_comm,mul_left_comm]
lemma product (a : X × Y → ℝ) : U a = U (fun x => U (fun y => a (x,y))) := by
  simp only [U,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,← mul_sum]
  ring
lemma equiv (e : X ≃ Y) (a : Y → ℝ) : U (fun x => a (e x)) = U a := by
  simp only [U,Fintype.card_congr e,Equiv.sum_comp]

variable {F : Type} [Field F] [Fintype F] {d e : ℕ}

omit [Field F] in
lemma castMean (a : Form F d → ℚ) : (Mixing.mean a : ℝ) = U (fun x => (a x : ℝ)) := by
  simp [Mixing.mean,Mixing.size,U,div_eq_mul_inv,mul_comm]

lemma translation (t : Form F d) (v : Form F d → ℝ) : U (fun x => v (x+t)) = U v :=
  equiv (Equiv.addRight t) v

variable (f : Form F (d+e) → Form F d → ℚ)
  (t : Form F e → Form F (d+e) → ℝ)

def test (x : Form F (d+e) × Form F d) :=
  U (fun L => t L (x.1 + Mixing.product L x.2))

lemma unweighted : U (test t) = U (fun L => U (t L)) := by
  unfold test
  rw [swap]
  congr 1
  funext L
  rw [product,swap]
  simp only [translation,const]

lemma weighted : U (fun x => (f x.1 x.2 : ℝ) * test t x) =
    U (fun L => U (fun z => (Mixing.output f L z : ℝ) * t L z)) := by
  unfold test
  simp_rw [← scale]
  rw [swap]
  congr 1
  funext L
  rw [product,swap]
  simp_rw [Mixing.output,castMean,← right]
  rw [swap (fun z B => (f (z - Mixing.product L B) B : ℝ) * t L z)]
  congr 1
  funext B
  simpa only [add_sub_cancel_right] using translation (Mixing.product L B)
    (fun z => (f (z-Mixing.product L B) B : ℝ) * t L z)

lemma centered (a : ℝ) :
    U (fun x => (f x.1 x.2 : ℝ) * test t x) - a * U (test t) =
    U (fun L => U (fun z => ((Mixing.output f L z : ℝ) - a) * t L z)) := by
  rw [weighted,unweighted]
  simp only [sub_mul,sub,scale]

lemma bounded (u a : ℝ) (h : 0 ≤ a ∧ a ≤ 1) : 2*(u*a) ≤ |u| + u := by
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
    nlinarith [mul_le_mul_of_nonneg_left h.2 hu]
  · rw [abs_of_nonpos hu]
    linarith [mul_nonpos_of_nonpos_of_nonneg hu h.1]

theorem covariance (ht : ∀ L z, 0 ≤ t L z ∧ t L z ≤ 1) :
    U (fun x => (f x.1 x.2 : ℝ) * test t x) -
      U (fun x : Form F (d+e) × Form F d => (f x.1 x.2 : ℝ)) * U (test t) ≤
      (LowRank.tv f : ℝ) := by
  let m := U (fun x : Form F (d+e) × Form F d => (f x.1 x.2 : ℝ))
  let err := fun L z => (Mixing.output f L z : ℝ)-m
  have he : U (fun L => U (err L)) = 0 := by
    have hc := centered f (fun _ _ => 1) m
    rw [unweighted] at hc
    simp only [test,const,mul_one] at hc
    change m-m=U (fun L => U (err L)) at hc
    linarith
  have hm : (Mixing.mean (fun B => Mixing.mean (fun A => f A B)) : ℝ) = m := by
    simp only [castMean,m,product]
    rw [swap]
  have hv : (LowRank.tv f : ℝ) = U (fun L => U (fun z => |err L z|))/2 := by
    simp only [LowRank.tv,Rat.cast_div,Rat.cast_ofNat,castMean,Rat.cast_abs,Rat.cast_sub,err,← hm]
  have h := mono (fun L => mono (fun z => bounded (err L z) (t L z) (ht L z)))
  simp only [scale,add,he,add_zero] at h
  rw [centered,hv]
  change U (fun L => U (fun z => err L z * t L z)) ≤ _
  linarith

end
end OneWay.FiberTest

end
section
/- OneWay.Substitution -/

namespace OneWay.Substitution
open Identity Polynomial Finset
noncomputable section
variable {F : Type} [Field F] {d e : ℕ}

def form (d : ℕ) (p : Polynomial F) : Form F d := fun i => p.coeff i.val

@[simp] lemma form_chart (x : Form F d) : form d (chart x) = x :=
  funext (chart_coeff x)

lemma chart_form (p : Polynomial F) (h : p.natDegree ≤ d) : chart (form d p) = p :=
  Energy.chart_of_coeff p h

def act (g : Mat F) (d : ℕ) : Polynomial F →ₗ[F] Polynomial F where
  toFun p := moved g (form d p)
  map_add' p q := by simp [moved,form,add_mul,sum_add_distrib]
  map_smul' a p := by simp [moved,form,smul_eq_C_mul,mul_sum,mul_assoc]

@[simp] theorem on_chart (g : Mat F) (x : Form F d) : act g d (chart x) = moved g x := by
  change moved g (form _ _) = _
  rw [form_chart]

theorem deg (g : Mat F) (p : Polynomial F) : (act g d p).natDegree ≤ d :=
  moved_degree g _

theorem product (g : Mat F) (x : Form F d) (y : Form F e) :
    moved g (Mixing.product y x) = moved g x * moved g y := by
  unfold moved Mixing.product
  simp only [map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (Mixing.index i j) (by intros k _ hk; simp [hk]) (by simp)]
  have ht : d+e-(i.val+j.val) = (d-i.val)+(e-j.val) := by have := i.isLt; have := j.isLt; omega
  simp only [if_true,map_mul,Mixing.index,ht,pow_add]
  ring

theorem mul (g : Mat F) (p q : Polynomial F) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ e) :
    act g (d+e) (p*q) = act g d p * act g e q := by
  rw [← chart_form _ hp, ← chart_form _ hq, ← Mixing.product_chart, on_chart,on_chart,on_chart,product]

theorem pow (g : Mat F) (p : Polynomial F) (hp : p.natDegree ≤ d) (n : ℕ) :
    act g (n*d) (p^n) = (act g d p)^n := by
  induction n with
  | zero => rw [Nat.zero_mul]; simp [act,moved,form]
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,mul _ _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]

def compose (g h : Mat F) : Mat F :=
  ![g 0*h 0+g 1*h 2, g 0*h 1+g 1*h 3, g 2*h 0+g 3*h 2, g 2*h 1+g 3*h 3]

lemma row_deg (a b : F) : (row a b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)

lemma on_row (h : Mat F) (a b : F) :
    act h 1 (row a b) = row (a*h 0+b*h 2) (a*h 1+b*h 3) := by
  simp [act,moved,form,Fin.sum_univ_two,row]
  ring

theorem comp (g h : Mat F) (p : Polynomial F) :
    act h d (act g d p) = act (compose g h) d p := by
  change act h d (moved g (form d p)) = moved (compose g h) (form d p)
  unfold moved
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]
  have rowpow (a b : F) (n : ℕ) : act h n (row a b ^ n) = (act h 1 (row a b)) ^ n := by
    simpa only [mul_one] using pow h _ (row_deg a b) n
  have hd (a b : F) (n : ℕ) : (row a b ^ n).natDegree ≤ n := by
    simpa using natDegree_pow_le_of_le n (row_deg a b)
  have hh := mul h _ _ (hd (g 0) (g 1) (d-i.val)) (hd (g 2) (g 3) i.val)
  rw [Nat.sub_add_cancel (by have := i.isLt; omega),rowpow,rowpow,on_row,on_row] at hh
  rw [hh]
  rfl

def unitMat : Mat F := ![1,0,0,1]
def inv (g : Mat F) : Mat F := ![g 3 / det g,-g 1 / det g,-g 2 / det g,g 0 / det g]

theorem comp_inv (g : Mat F) (hg : det g ≠ 0) : compose g (inv g) = unitMat := by
  funext i
  fin_cases i <;> simp [compose,inv,unitMat] <;> field_simp <;> unfold det <;> ring

theorem inv_comp (g : Mat F) (hg : det g ≠ 0) : compose (inv g) g = unitMat := by
  funext i
  fin_cases i <;> simp [compose,inv,unitMat] <;> field_simp <;> unfold det <;> ring

theorem unit (p : Polynomial F) (hp : p.natDegree ≤ d) : act unitMat d p = p := by
  have he : act unitMat d p = chart (form d p) := by simp [act,moved,unitMat,row,chart]
  exact he.trans (chart_form p hp)

theorem undo (g : Mat F) (hg : det g ≠ 0) (p : Polynomial F) (hp : p.natDegree ≤ d) :
    act (inv g) d (act g d p) = p := by rw [comp,comp_inv g hg,unit p hp]

theorem redo (g : Mat F) (hg : det g ≠ 0) (p : Polynomial F) (hp : p.natDegree ≤ d) :
    act g d (act (inv g) d p) = p := by rw [comp,inv_comp g hg,unit p hp]

end
end OneWay.Substitution

end
section
/- OneWay.Goal -/

namespace OneWay.Goal
noncomputable section

end
end OneWay.Goal

end
section
/- OneWay.TwoCopy -/

namespace OneWay.TwoCopy
open Quantum Phase Identity
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {a : ℕ}

abbrev Basis (F : Type) := Register F × Register F

end
end OneWay.TwoCopy

end
section
/- OneWay.Overlap -/

namespace OneWay.Overlap
open Finset Prune
noncomputable section
open scoped Classical
variable {X I B : Type} [Fintype X] [DecidableEq X] [DecidableEq B] {Y : B → Type}
variable (read : X → (b : B) → Y b)
variable (a z : (b : B) → Y b) (L K : Finset B)

def cyl (a : (b : B) → Y b) (L : Finset B) : Finset X :=
  univ.filter fun x => ∀ b ∈ L, read x b = a b

omit [DecidableEq X] [DecidableEq B] in
@[simp] theorem mem_cyl (x : X) :
    x ∈ cyl read a L ↔ ∀ b ∈ L, read x b = a b := by simp [cyl]

def join (a z : (b : B) → Y b) (L : Finset B) (b : B) : Y b :=
  if b ∈ L then a b else z b

def Agree : Prop := ∀ b ∈ L ∩ K, a b = z b

omit [DecidableEq X] in
theorem contains (h : Agree a z L K) : cyl read z K ⊆ cyl read a (L ∩ K) := by
  intro x hx
  simp only [mem_cyl] at hx ⊢
  intro b hb
  exact (hx b (mem_inter.mp hb).2).trans (h b hb).symm

theorem intersection (h : Agree a z L K) :
    cyl read a L ∩ cyl read z K = cyl read (join a z L) (L ∪ K) := by
  ext x
  simp only [mem_inter, mem_cyl, mem_union, join]
  constructor
  · rintro ⟨hx,hy⟩ b hb
    by_cases e : b ∈ L
    · simpa [e] using hx b e
    · simpa [e] using hy b (hb.resolve_left e)
  · intro hx
    constructor
    · intro b hb
      simpa [hb] using hx b (Or.inl hb)
    · intro b hb
      have e := hx b (Or.inr hb)
      by_cases hl : b ∈ L
      · simpa [hl, h b (mem_inter.mpr ⟨hl,hb⟩)] using e
      · simpa [hl] using e

def Flat (v : X → ℝ) (p : B → ℝ) (S : Finset B) : Prop :=
  ∀ u, mass v (cyl read u S) = ∏ b ∈ S, p b

theorem product (v : X → ℝ) (p : B → ℝ) (h : Agree a z L K)
    (old : Flat read v p L) (new : Flat read v p K)
    (both : Flat read v p (L ∪ K)) (common : Flat read v p (L ∩ K)) :
    mass v (cyl read a L ∩ cyl read z K) * mass v (cyl read a (L ∩ K)) =
      mass v (cyl read a L) * mass v (cyl read z K) := by
  rw [intersection read a z L K h, both _,common _,old _,new _]
  exact prod_union_inter

omit [DecidableEq X] in

theorem flat_of_split [∀ b, Fintype (Y b)] {W : Type} [Fintype W] [Nonempty W]
    (e : X ≃ ((b : L) → Y b) × W)
    (he : ∀ x (b : L), (e x).1 b = read x b) :
    Flat read (fun _ => (Fintype.card X : ℝ)⁻¹)
      (fun b => (Fintype.card (Y b) : ℝ)⁻¹) L := by
  intro u
  let z : (b : L) → Y b := fun b => u b
  have hmem (x : X) : x ∈ cyl read u L ↔ (e x).1 = z := by
    rw [mem_cyl]
    constructor
    · intro h
      funext b
      exact (he x b).trans (h b b.property)
    · intro h b hb
      exact (he x ⟨b,hb⟩).symm.trans (congrFun h ⟨b,hb⟩)
  let E : (cyl read u L) ≃ W :=
    { toFun := fun x => (e x).2
      invFun := fun w => ⟨e.symm (z,w), (hmem _).mpr (by simp)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply e.injective
        change e (e.symm (z,(e x.val).2)) = e x.val
        rw [Equiv.apply_symm_apply, ← (hmem _).mp x.property]
      right_inv := by intro w; simp }
  have hcard : (cyl read u L).card = Fintype.card W := by
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  have hX : Fintype.card X = (∏ b ∈ L, Fintype.card (Y b)) * Fintype.card W := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi,
      prod_coe_sort L (fun b => Fintype.card (Y b))]
  have hw : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mass, sum_const, nsmul_eq_mul, hcard, hX, Nat.cast_mul,
    Nat.cast_prod, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hw, one_mul, prod_inv_distrib]

end
end OneWay.Overlap

end
section
/- OneWay.FiberAverage -/

namespace OneWay.FiberAverage
open Finset Communication FiberTest
open scoped Classical
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V]

abbrev Part (r : X → V) (b : V) := {x // r x = b}

def center (r : X → V) (u : X → ℝ) (b : V) := U (fun y : Part r b => u y)

lemma mass_U (v : X → ℝ) : (Fintype.card X : ℝ)*U v = ∑ x, v x := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [U]
  · rw [U,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

lemma range_U (v : X → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) : 0 ≤ U v ∧ U v ≤ 1 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [U]
  · exact ⟨(const (X:=X) 0).symm.trans_le (mono (fun x => (hv x).1)),
      (mono (fun x => (hv x).2)).trans_eq (const 1)⟩

lemma split (r : X → V) (u : X → ℝ) :
    (∑ x, u x) = ∑ b, (Fintype.card (Part r b) : ℝ)*center r u b := by
  rw [← sum_fiberwise_of_maps_to (show ∀ x ∈ univ, r x ∈ univ from fun _ _ => mem_univ _) u]
  apply sum_congr rfl
  intro b _
  rw [center,mass_U]
  exact sum_subtype _ (fun _ => by simp) _

def kept (w : Law X) (cut : Finset X) (x : X) :=
  (Fintype.card X:ℝ) * if x ∈ cut then 0 else w.w x

end
end OneWay.FiberAverage

end
section
/- OneWay.ValueTwoBase -/

namespace OneWay.ValueTwo
open Identity Phase Quantum Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {a : ℕ}

def ev {n : ℕ} (f : Form F n) (p : F × F) := atPair f p.1 p.2
def value (x : Alice F a) (b : Bool) (p : F × F) := if b then ev x.2 p else ev x.1 p

def sent (c : ℝ) (x : Alice F a) : Vec (Register F) := fun i =>
  if i.2.2 = value x i.1 i.2.1 then c else 0

theorem sent_norm (c : ℝ) (hc : c^2 = 1/(2*(Fintype.card F : ℝ)^2)) (x : Alice F a) :
    normSq (sent c x) = 1 := by
  have hq : (Fintype.card F:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [normSq,sent,Fintype.sum_prod_type,ite_pow,zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat,hc]
  rw [Fintype.card_prod,Nat.cast_mul]
  field_simp

def align (y : Bob F a) (i : Label F) : Label F :=
  (linear y.1 i.1, if ev y.2.1 i.1 = 0 then i.2 else (ev y.2.2 i.1-i.2) / ev y.2.1 i.1)

omit [Fintype F] in
theorem inject_point (g : Mat F) (hg : det g ≠ 0) : Function.Injective (linear g) := by
  have rule (p : F × F) :
      (g 3*(linear g p).1-g 1*(linear g p).2,
       g 0*(linear g p).2-g 2*(linear g p).1) = (det g*p.1,det g*p.2) := by
    apply Prod.ext <;> simp [linear,det] <;> ring
  intro p q he
  have hh := (rule p).symm.trans (by rw [he,rule])
  exact Prod.ext (mul_left_cancel₀ hg (congrArg Prod.fst hh))
    (mul_left_cancel₀ hg (congrArg Prod.snd hh))

theorem perm (y : Bob F a) (hg : det y.1 ≠ 0) : Function.Bijective (align y) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨p,u⟩ ⟨q,v⟩ eq
  have hp := inject_point y.1 hg (congrArg Prod.fst eq)
  change p=q at hp
  subst q
  have hv := congrArg Prod.snd eq
  by_cases h : ev y.2.1 p = 0
  · simpa [align,h] using congrArg (fun z => (p,z)) hv
  · simp only [align,h,if_false,div_left_inj' h,sub_right_inj] at hv
    rw [hv]

def receiver (h : ℝ) (hh : h^2=1/2) (y : Bob F a) : Gate (Register F) :=
  if hv : valid y.1 y.2.1 then
    (hadamard h hh).after (alignGate (fun _ => 1) (align y) (by simp) (perm y hv.1))
  else Gate.id

def keep (y : Bob F a) (i : Register F) : Bool :=
  decide (valid y.1 y.2.1 ∧ (i.1 = false ∨ ev y.2.1 i.2.1 = 0))

def good (x : Alice F a) (y : Bob F a) (p : F × F) :=
  ev y.2.1 p ≠ 0 ∧ ev x.1 p + ev y.2.1 p * ev x.2 (linear y.1 p) ≠ ev y.2.2 p

def wrong (x : Alice F a) (y : Bob F a) :=
  univ.filter (good x y)

omit [Field F] in
theorem delta_sq (m n : F) (c h : ℝ) :
    (∑ t, (h*((if t=m then c else 0) - (if t=n then c else 0)))^2) =
      if m=n then 0 else 2*h^2*c^2 := by
  by_cases eq : m=n
  · simp [eq]
  rw [if_neg eq]
  have e (t : F) : (h*((if t=m then c else 0) - (if t=n then c else 0)))^2 =
    (if t=m then h^2*c^2 else 0)+(if t=n then h^2*c^2 else 0) := by
    by_cases e₁ : t=m <;> by_cases e₂ : t=n <;> simp_all [mul_pow]
  simp [e,sum_add_distrib,two_mul,add_mul]

def one (c h : ℝ) (hc : c^2=1/(2*(Fintype.card F : ℝ)^2)) (hh : h^2=1/2) :
    Quantum.Protocol (Alice F a) (Bob F a) (Register F) :=
  ⟨sent c,sent_norm c hc,receiver h hh,keep⟩

theorem rejected (c h : ℝ) (hc : c^2=1/(2*(Fintype.card F : ℝ)^2)) (hh : h^2=1/2)
    (x : Alice F a) (y : Bob F a) (hv : valid y.1 y.2.1) :
    born (fun i => !keep y i) ((receiver h hh y).run (sent c x)) =
      ((wrong x y).card : ℝ)/(2*(Fintype.card F:ℝ)^2) := by
  let v := (receiver h hh y).run (sent c x)
  let loss := fun (b : Bool) (p : F × F) (t : F) => if !keep y (b,p,t) then v (b,p,t)^2 else 0
  have no (p t) : loss false p t = 0 := by simp [loss,keep,hv]
  have eq (p : F × F) : (∑ t, loss true p t) = if good x y p then c^2 else 0 := by
    by_cases hl : ev y.2.1 p = 0
    · simp [loss,keep,hv,hl,good]
    have iff' (t : F) : (ev y.2.2 p - t) / ev y.2.1 p = ev x.2 (linear y.1 p) ↔
        t = ev y.2.2 p - ev y.2.1 p * ev x.2 (linear y.1 p) := by
      rw [div_eq_iff hl]
      constructor <;> intro he <;> linear_combination -he
    have ht (t : F) : loss true p t = (h*((if t=ev x.1 p then c else 0) -
        (if t=ev y.2.2 p - ev y.2.1 p * ev x.2 (linear y.1 p) then c else 0)))^2 := by
      simp [loss,keep,hv,hl,v,receiver,Gate.after,hadamard,alignGate,sent,value,align,iff']
    simp only [ht,delta_sq,good,ne_eq,hl,not_false_eq_true,true_and,hh]
    by_cases he : ev x.1 p + ev y.2.1 p * ev x.2 (linear y.1 p) = ev y.2.2 p
    · simp [(eq_sub_iff_add_eq).mpr he]
    · simp [he,show ev x.1 p ≠ ev y.2.2 p - ev y.2.1 p * ev x.2 (linear y.1 p) from
        fun e => he (eq_sub_iff_add_eq.mp e)]
  change born _ v = _
  rw [born,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i : Label F, loss true i.1 i.2) + (∑ i : Label F, loss false i.1 i.2) = _
  simp only [no,sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  simp only [eq]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hc]
  unfold wrong
  ring

end
end OneWay.ValueTwo

end
section
/- OneWay.Counting -/

namespace OneWay.Counting
open Communication Sampling Prune Finset
noncomputable section

theorem growth (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : (n:ℝ)*x ≤ 1/2) :
    (1+x)^n ≤ 2 := by
  have aux (m : ℕ) : (1+x)^m * (1 - (m:ℝ)*x) ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)).trans ih
      nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (sq_nonneg x)]
  have := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - (n:ℝ)*x by linarith)
    (show 0 ≤ (1+x)^n by positivity)
  linarith [aux n]

open scoped Classical
open Overlap
variable {X G I B : Type} [Fintype X] [Fintype G] [Nonempty G] {Y : B → Type}

end
end OneWay.Counting

end
section
/- OneWay.SqrtPrefixPartition -/

namespace OneWay.SqrtPrefix
open Finset Peeling
noncomputable section
open scoped Classical
variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S]
variable (D : Prefixes X S) (b ε : ℝ) (N : ℕ)

structure Good (A : Finset X) (s : S) : Prop where
  sub : A ⊆ D.fiber s
  small : D.cost s ≤ N
  dense : ε ≤ density D A s
  cap : ∀ t j, D.fiber t ⊆ D.fiber s → D.cost t = D.cost s+j →
    density D A t ≤ b^j * density D A s

lemma extract (hb : 1<b) (hε : 0<ε) (hN : 1≤ε*b^N)
    (A : Finset X) (big : ε ≤ density D A D.root) :
    ∃ s, (A ∩ D.fiber s).Nonempty ∧ Good D b ε N (A ∩ D.fiber s) s := by
  let v := fun s => density D A s / b^D.cost s
  obtain ⟨s,_,hs⟩ := exists_max_image univ v ⟨D.root,mem_univ _⟩
  have pos (m : ℕ) : 0 < b^m := pow_pos (by linarith) _
  have hr : ε * b^D.cost s ≤ density D A s := by
    apply (le_div_iff₀ (pos _)).mp
    exact big.trans (by simpa [v,D.zero] using hs D.root (mem_univ _))
  have hcost : D.cost s ≤ N := by
    apply (pow_le_pow_iff_right₀ hb).mp
    apply le_of_mul_le_mul_left _ hε
    exact hr.trans ((den_le_one D A s).trans hN)
  have hd : ε ≤ density D A s :=
    (le_mul_of_one_le_right hε.le (one_le_pow₀ hb.le)).trans hr
  have ne : (A ∩ D.fiber s).Nonempty := by
    by_contra! he
    have hx := lt_of_lt_of_le hε hd
    simp [density,he] at hx
  have restrict (t : S) (h : D.fiber t ⊆ D.fiber s) :
      density D (A ∩ D.fiber s) t = density D A t := by
    simp [density,inter_assoc,inter_eq_right.mpr h]
  refine ⟨s,ne,inter_subset_right,hcost,by simpa [restrict s Subset.rfl] using hd,?_⟩
  intro t j h hc
  rw [restrict t h,restrict s Subset.rfl]
  have hh := (div_le_div_iff₀ (pos _) (pos _)).mp (hs t (mem_univ _))
  rw [hc,pow_add] at hh
  apply (mul_le_mul_iff_left₀ (pos (D.cost s))).mp
  simpa [mul_comm,mul_left_comm,mul_assoc] using hh

abbrev Chunk (X S : Type) := S × Finset X

theorem partition (hb : 1<b) (hε : 0<ε) (hN : 1≤ε*b^N) (A : Finset X) :
    ∃ L : Finset (Chunk X S),
      (∀ i ∈ L, i.2.Nonempty ∧ i.2 ⊆ A ∧ Good D b ε N i.2 i.1) ∧
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint i.2 j.2) ∧
      density D (A \ L.biUnion Prod.snd) D.root < ε := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases small : density D A D.root < ε
    · exact ⟨∅, by simp, by simp, by simpa using small⟩
    obtain ⟨s,ne,good⟩ := extract D b ε N hb hε hN A (le_of_not_gt small)
    let H := D.fiber s
    let i : Chunk X S := (s,A ∩ H)
    have lt : A \ H ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      rintro he
      obtain ⟨x,hx⟩ := ne
      exact (mem_sdiff.mp (he.symm ▸ (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    obtain ⟨L,h₁,h₂,h₃⟩ := ih (A \ H) lt
    have dis (j) (hj : j ∈ L) : Disjoint i.2 j.2 := by
      refine disjoint_left.mpr (fun x hx hx' => ?_)
      exact (mem_sdiff.mp ((h₁ j hj).2.1 hx')).2 (mem_inter.mp hx).2
    refine ⟨insert i L,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨ne,inter_subset_left,good⟩
      · exact ⟨(h₁ j hj).1,(h₁ j hj).2.1.trans sdiff_subset,(h₁ j hj).2.2⟩
    · intro j hj l hl hne
      rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hl with rfl|d
      · contradiction
      · exact dis _ d
      · exact (dis _ a).symm
      · exact h₂ _ a _ d hne
    · have eq : A \ (insert i L).biUnion Prod.snd = (A \ H) \ L.biUnion Prod.snd := by
        ext; simp [i, Finset.mem_biUnion]; tauto
      simpa only [eq] using h₃

end
end OneWay.SqrtPrefix

end
section
/- OneWay.ValueTwo -/

namespace OneWay.ValueTwo
open Identity Phase Quantum Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {a : ℕ}

def diff (x : Alice F a) (y : Bob F a) (p : F × F) :=
  ev x.1 p + ev y.2.1 p * ev x.2 (linear y.1 p) - ev y.2.2 p

omit [Fintype F] in
lemma scaled (x : Alice F a) (y : Bob F a) (u v w : F) :
    diff x y (u*v,u*w) = u^(2*a) * diff x y (v,w) := by
  have lin : linear y.1 (u*v,u*w) =
    (u*(linear y.1 (v,w)).1,u*(linear y.1 (v,w)).2) := by apply Prod.ext <;> simp [linear] <;> ring
  simp only [diff,ev,lin,atPair_scale,show 2*a=a+a by omega,pow_add]
  ring

omit [Fintype F] in
lemma chart_diff (x : Alice F a) (y : Bob F a) (z : F) :
    diff x y (1,z) = (errorPoly x y).eval z := by
  simp [diff,ev,linear,errorPoly,target,moved_eval,chart_eval]

omit [Fintype F] in
lemma complete_point (x : Alice F a) (y : Bob F a) (yes : test x y = true)
    (p : F × F) : diff x y p = 0 := by
  obtain ⟨_,_,eq⟩ := (test_true _ _).mp yes
  obtain ⟨u,v⟩ := p
  by_cases h : u=0
  · subst u
    have top := congrArg (fun t : Polynomial F => t.coeff (2*a)) eq
    have mul := Polynomial.coeff_mul_add_eq_of_natDegree_le (chart_degree y.2.1) (moved_degree y.1 x.2)
    rw [← two_mul] at mul
    simp only [target,Polynomial.coeff_add,mul,Orbit.chart_top,Orbit.moved_top] at top
    have one : diff x y (0,1) = 0 := by simpa [diff,ev,linear,sub_eq_zero] using top
    simpa using (scaled x y v 0 1).trans (by rw [one,mul_zero])
  · have he : errorPoly x y = 0 := sub_eq_zero.mpr eq
    have hs := scaled x y u 1 (v/u)
    rw [chart_diff,he,Polynomial.eval_zero,mul_zero,mul_one,mul_div_cancel₀ _ h] at hs
    exact hs

theorem chart_count (x : Alice F a) (y : Bob F a) :
    (Fintype.card F-1)*(Fintype.card F-(exceptional x y).card) ≤ (wrong x y).card := by
  let T : Finset (F × F) := (univ.erase 0) ×ˢ (univ \ exceptional x y)
  let b (z : F × F) := (z.1,z.1*z.2)
  have map (i : F × F) (hi : i ∈ T) : b i ∈ wrong x y := by
    rcases i with ⟨u,z⟩
    obtain ⟨hu,hz⟩ := mem_product.mp hi
    have nu : u ≠ 0 := ne_of_mem_erase hu
    have nz : (chart y.2.1).eval z ≠ 0 ∧ (errorPoly x y).eval z ≠ 0 := by
      simpa [exceptional,not_or] using (mem_sdiff.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · have eq := atPair_scale y.2.1 u 1 z
      change atPair y.2.1 u (u*z) ≠ 0
      rw [mul_one,← chart_eval] at eq
      rw [eq]
      exact mul_ne_zero (pow_ne_zero _ nu) nz.1
    · rw [← sub_ne_zero]
      change diff x y (u,u*z) ≠ 0
      have eq := scaled x y u 1 z
      rw [mul_one,chart_diff] at eq
      rw [eq]
      exact mul_ne_zero (pow_ne_zero _ nu) nz.2
  have inj : (T : Set (F × F)).InjOn b := by
    rintro ⟨u,z⟩ hi ⟨v,w⟩ _ he
    have eq : u=v := congrArg Prod.fst he
    subst v
    exact Prod.ext rfl (mul_left_cancel₀ (ne_of_mem_erase (mem_product.mp hi).1) (congrArg Prod.snd he))
  have count := card_le_card_of_injOn b map inj
  simpa [T,card_sdiff_of_subset] using count

def single : Quantum.Protocol (Alice F a) (Bob F a) (Register F) :=
  one (Real.sqrt (1/(2*(Fintype.card F:ℝ)^2))) (Real.sqrt (1/2))
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by norm_num))

def double : Quantum.Protocol (Alice F a) (Bob F a) (TwoCopy.Basis F) := single.parallel single

theorem probability_double (x : Alice F a) (y : Bob F a) :
    Quantum.probability double x y = if valid y.1 y.2.1 then
      (1 - ((wrong x y).card:ℝ)/(2*(Fintype.card F:ℝ)^2))^2 else 0 := by
  rw [double,probability_parallel]
  by_cases hv : valid y.1 y.2.1
  · rw [if_pos hv]
    have h := born_complement (keep y) ((single.decode y).run (single.send x))
    change born _ _ + born _ ((receiver _ _ y).run (sent _ x)) = _ at h
    rw [rejected _ _ (Real.sq_sqrt (by positivity)) _ x y hv] at h
    rw [(single.decode y).preserves,single.normed] at h
    change probability single x y + _ = 1 at h
    rw [eq_sub_of_add_eq h]
    ring
  · simp [single,one,probability,born,keep,hv]

theorem correct (x : Alice F a) (y : Bob F a) (hq : 24*a+8 ≤ Fintype.card F) :
    |Quantum.probability double x y - Communication.bit (test x y)| ≤ 1/3 := by
  rw [probability_double]
  cases he : test x y with
  | true =>
    obtain ⟨hg,hl,_⟩ := (test_true _ _).mp he
    have hv : valid y.1 y.2.1 := ⟨hg,hl⟩
    have emp : wrong x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have d := complete_point x y he p
      exact ((mem_filter.mp hp).2).2 (sub_eq_zero.mp d)
    simp [hv,Communication.bit,emp]
  | false =>
    by_cases hv : valid y.1 y.2.1
    · rw [if_pos hv]
      let q : ℝ := Fintype.card F
      let n : ℝ := (wrong x y).card
      let e : ℝ := (exceptional x y).card
      have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      have he₁ : 8*e+8 ≤ q := by
        have hh := exceptional_card x y hv.1 hv.2 he
        dsimp [e,q]; exact_mod_cast (show 8*(exceptional x y).card+8 ≤ Fintype.card F by omega)
      have hb := chart_count x y
      have count : (q-1)*(q-e) ≤ n := by
        dsimp [q,e,n]
        have hh := (Nat.cast_le (α := ℝ)).mpr hb
        simpa only [Nat.cast_mul,Nat.cast_sub hq1,Nat.cast_sub (card_le_univ _), Nat.cast_one] using hh
      have hn : n/(2*q^2) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        have h : n ≤ q*q := by
          dsimp [n,q]
          exact_mod_cast (show (wrong x y).card ≤ Fintype.card F * Fintype.card F by simpa using card_le_univ (wrong x y))
        nlinarith
      have hr : 7/16 ≤ n/(2*q^2) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr he₁),show 0 ≤ e by dsimp [e]; positivity]
      simp only [Communication.bit,Bool.false_eq_true,if_false,sub_zero]
      rw [abs_of_nonneg (sq_nonneg _)]
      change (1-n/(2*q^2))^2 ≤ _
      nlinarith [mul_nonneg (show 0 ≤ 9/16-(1-n/(2*q^2)) by linarith)
        (show 0 ≤ 9/16+(1-n/(2*q^2)) by linarith)]
    · simp [hv,Communication.bit]

theorem upper (k : ℕ) (hk : 32 ≤ k) :
    Fintype.card (TwoCopy.Basis (Family.F k)) = 2^((1+3*Family.m k)*2) ∧
    ∃ P : Quantum.Protocol (AliceBits k) (BobBits k) (TwoCopy.Basis (Family.F k)),
      ∀ x y, |Quantum.probability P x y - Communication.bit (problem k (by omega) x y)| ≤ 1/3 := by
  have hk' : 16 ≤ k := by omega
  have hc := Family.card_eq k hk'
  have hq : 24*(k-1)+8 ≤ Fintype.card (Family.F k) := by
    rw [hc]
    have h := (Family.q_bounds k hk').1
    have h' := Nat.mul_le_mul_right k hk
    change _ ≤ Family.q k
    omega
  refine ⟨?_,⟨fun x => double.send (readAlice k hk' x),fun x => double.normed _,
    fun y => double.decode (readBob k hk' y),fun y => double.accept (readBob k hk' y)⟩,?_⟩
  · simp only [TwoCopy.Basis,Register,Label,Fintype.card_prod,Fintype.card_bool,hc]
    rw [show (1+3*Family.m k)*2 = 1+((Family.m k+Family.m k)+Family.m k)+(1+((Family.m k+Family.m k)+Family.m k)) by omega]
    simp only [pow_add,pow_one]
  · exact fun x y => correct _ _ hq

end
end OneWay.ValueTwo

end
section
/- OneWay.Footprints -/

namespace OneWay.Footprints
open Finset Counting Communication Overlap Prune
noncomputable section
open scoped Classical
variable {X G I B : Type} [Fintype X] {Y : B → Type}

def Closed (needs : B → B → Prop) (L : Finset B) : Prop :=
  ∀ b ∈ L, ∀ c, needs b c → c ∈ L

structure Data (C : ℕ) (v w : Law X) (read : X → (b : B) → Y b)
    (p : B → ℝ) (F : G → Finset I) (K : G → I → Finset B)
    (s : G → I → ℕ) (hit : G → I → G → Prop) where
  partner : G → B → Prop
  first : B → Prop
  needs : B → B → Prop
  closed : ∀ g i, i ∈ F g → Closed needs (K g i)
  width : ∀ g i, i ∈ F g → (K g i).card ≤ 3*C
  cost : ∀ g i, i ∈ F g → s g i ≤ 2*C
  ordinary : ∀ g i, i ∈ F g → ((K g i).filter fun b => ¬ partner g b).card ≤ s g i
  available : ∀ g i, i ∈ F g → ∀ b ∈ K g i, ¬ partner g b → first b
  collision : ∀ g i, i ∈ F g → ∀ b ∈ K g i, ∀ h, partner h b → hit g i h
  flat : ∀ L, Closed needs L → L.card ≤ 3*C^2 → Flat read v.w p L
  spread : ∀ L, (∀ b ∈ L, first b) → L.card ≤ 2*C →
    ∀ a, mass w.w (cyl read a L) ≤ 2^L.card * mass v.w (cyl read a L)

variable {C : ℕ} {v w : Law X} {read : X → (b : B) → Y b}
    {p : B → ℝ} {F : G → Finset I} {K : G → I → Finset B}
    {s : G → I → ℕ} {hit : G → I → G → Prop}
    (d : Data C v w read p F K s hit) (t : Fin C → G)

end
end OneWay.Footprints

end
section
/- OneWay.FourierParams -/

namespace OneWay.FourierParams

theorem bounds (s : ℕ) (hs : 2 ≤ s) :
    let t : ℝ := 1/(4*s)
    0 < t ∧ (1/2:ℝ)^2*(1+t)^(2*s-2) ≤ 1 ∧
      (2*(s:ℝ)-1)*t^2 ≤ 1 ∧ (1/2:ℝ)*(1+t⁻¹)*t ≤ 1 := by
  have h : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  let t : ℝ := 1/(4*s)
  have ht : 0 < t := by unfold t; positivity
  have he : (s:ℝ)*t = 1/4 := by unfold t; field_simp
  have small : t ≤ 1 := by nlinarith
  have hN : (↑(2*s-2):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast Nat.sub_le (2*s) 2
  have hg := Counting.growth t ht.le (2*s-2) (by nlinarith)
  refine ⟨ht,?_,?_,?_⟩
  · change (1/2:ℝ)^2*(1+t)^(2*s-2) ≤ 1
    linarith
  · change (2*(s:ℝ)-1)*t^2 ≤ 1
    nlinarith [congrArg (fun a : ℝ => a*t) he]
  · change (1/2:ℝ)*(1+t⁻¹)*t ≤ 1
    nlinarith [inv_mul_cancel₀ ht.ne']

end OneWay.FourierParams

end
section
/- OneWay.SqrtPadding -/

namespace OneWay.SqrtPadding
open Communication
noncomputable section
def scale (t j : ℕ) := 2^(t+2*j)
def length (t j : ℕ) := (3*scale t j + 3)*(2*(t+2*j))

theorem scale_next (t j : ℕ) : scale t (j+1) = 4*scale t j := by
  unfold scale
  rw [show t+2*(j+1)=(t+2*j)+2 by omega,pow_add]
  ring

theorem field_bits (t j : ℕ) : Family.m (scale t j) = 2*(t+2*j) := by
  unfold Family.m scale
  rw [← pow_add,Nat.clog_pow _ _ (by decide)]
  omega

theorem large (t j : ℕ) (ht : 5 ≤ t) : 32 ≤ scale t j :=
  pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega : 5 ≤ t+2*j)

theorem fit (t j : ℕ) :
    (3*scale t j+3)*Family.m (scale t j) = length t j := by
  rw [field_bits,length]

theorem cover (t j₀ n : ℕ) (ht : 5 ≤ t) (hn : length t j₀ ≤ n) :
    ∃ j ≥ j₀, length t j ≤ n ∧ n < length t (j+1) := by
  have ex : ∃ i, n < length t (j₀+i+1) := by
    refine ⟨n,?_⟩
    unfold length
    have h : 2*(t+2*(j₀+n+1)) ≤ (3*scale t (j₀+n+1)+3)*(2*(t+2*(j₀+n+1))) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  let x := Nat.find ex
  refine ⟨j₀+x,by omega,?_,Nat.find_spec ex⟩
  cases h : x with
  | zero => simpa [h] using hn
  | succ i =>
    have he : i < Nat.find ex := by change i<x; omega
    have := Nat.find_min ex he
    simpa [Nat.add_assoc] using le_of_not_gt this

def embed {a n : ℕ} (h : a ≤ n) (x : Bits a) : Bits n :=
  ⟨x.val,x.isLt.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

def drop (a : ℕ) {n : ℕ} (x : Bits n) : Bits a :=
  ⟨x.val % 2^a,Nat.mod_lt _ (by positivity)⟩

theorem retract {a n : ℕ} (h : a ≤ n) (x : Bits a) : drop a (embed h x) = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

def padded (k n : ℕ) (hk : 16 ≤ k) (x y : Bits n) : Bool :=
  problem k hk (drop _ x) (drop _ y)

def QuantumUpper {n : ℕ} (f : Bits n → Bits n → Bool) (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K = 2^q ∧
    ∃ P : Quantum.Protocol (Bits n) (Bits n) K,
      ∀ x y, |Quantum.probability P x y - bit (f x y)| ≤ 1/3

def Lower (t j : ℕ) (h : 16 ≤ scale t j) : Prop :=
  ∀ (c : ℕ) (Ω : Type) [Fintype Ω] (P : Protocol (AliceBits (scale t j)) (BobBits (scale t j)) Ω c),
    P.correct (problem _ h) (1/3) → 2^j < 2*c

def TheoremStatement : Prop :=
  ∃ (B n₀ : ℕ), 0 < B ∧ ∀ n ≥ n₀,
    ∃ (f : Bits n → Bits n → Bool) (q : ℕ),
      q ≤ 2+12*Nat.clog 2 n ∧ QuantumUpper f q ∧
      ∀ (c : ℕ) (Ω : Type) [Fintype Ω] (P : Protocol (Bits n) (Bits n) Ω c),
        P.correct f (1/3) → n ≤ B*c^2*Nat.clog 2 n

theorem of_lower (t j₀ : ℕ) (ht : 5 ≤ t)
    (hl : ∀ j ≥ j₀, Lower t j (by have := large t j ht; omega)) : TheoremStatement := by
  refine ⟨256*2^t,length t j₀,by positivity,?_⟩
  intro n hn
  obtain ⟨j,hj,hfit,hnext⟩ := cover t j₀ n ht hn
  let k := scale t j
  have hk := large t j ht
  have hkb : (3*k+3)*Family.m k ≤ n := by simpa [k,fit] using hfit
  have hka : (3*k-1)*Family.m k ≤ n := (Nat.mul_le_mul_right _ (by omega)).trans hkb
  have hkn : k ≤ n := by
    have hm : 0 < Family.m k := Family.m_pos _ (by change 16 ≤ scale t j; omega)
    have hh := Nat.le_mul_of_pos_right (3*k+3) hm
    omega
  have log : t+2*j ≤ Nat.clog 2 n := by
    have hm := Nat.clog_mono_right 2 hkn
    simpa only [k,scale,Nat.clog_pow _ _ (by decide : 1 < 2)] using hm
  obtain ⟨hK,Q,hQ⟩ := ValueTwo.upper k hk
  let f := padded k n (by omega)
  refine ⟨f,(1+3*Family.m k)*2,?_,?_,?_⟩
  · rw [show Family.m k = _ from field_bits t j]
    omega
  · refine ⟨_,_,hK,⟨fun x => Q.send (drop _ x),fun x => Q.normed _,
        fun y => Q.decode (drop _ y),fun y => Q.accept (drop _ y)⟩,?_⟩
    exact fun x y => hQ _ _
  · intro c Ω inst P ok
    let R : Protocol (AliceBits k) (BobBits k) Ω c :=
      ⟨P.coins,fun i => ⟨fun x => (P.run i).encode (embed hka x),
        fun m y => (P.run i).decode m (embed hkb y)⟩⟩
    have hR : R.correct (problem k (by omega)) (1/3) := by
      intro x y
      have he := ok (embed hka x) (embed hkb y)
      change |P.accept (embed hka x) (embed hkb y) - bit (problem k _ x y)| ≤ _
      simpa only [f,padded,retract] using he
    have hc := hl j hj c Ω R hR
    have hmul : k ≤ 4*2^t*c^2 := by
      dsimp [k,scale]
      rw [pow_add,pow_mul']
      have hh := Nat.pow_le_pow_left hc.le 2
      nlinarith only [Nat.mul_le_mul_left (2^t) hh]
    have hx : n < (3*(4*k)+3)*(2*(t+2*(j+1))) := by simpa only [length,scale_next] using hnext
    have ha : 3*(4*k)+3 ≤ 16*k := by omega
    have hb : 2*(t+2*(j+1)) ≤ 4*Nat.clog 2 n := by omega
    have hv := Nat.mul_le_mul ha hb
    calc
      n ≤ _ := hx.le.trans hv
      _ = 64*k*Nat.clog 2 n := by ring
      _ ≤ 256*2^t*c^2*Nat.clog 2 n := by
        apply Nat.mul_le_mul_right
        nlinarith only [Nat.mul_le_mul_left 64 hmul]
end
end OneWay.SqrtPadding

end
section
/- OneWay.Digits -/

namespace OneWay.Digits
open Polynomial OneWay.Identity OneWay.Residue Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {d n : ℕ}

def digit (P : Polynomial F) : ℕ → Polynomial F → Polynomial F
  | 0, x => x %ₘ P
  | j+1, x => digit P j (x /ₘ P)

lemma short (P : Polynomial F) (hp : P.Monic) (j : ℕ) (x : Polynomial F) :
    (digit P j x).degree < (P.natDegree : WithBot ℕ) := by
  induction j generalizing x with
  | zero => rw [digit, ← degree_eq_natDegree hp.ne_zero]; exact degree_modByMonic_lt x hp
  | succ j ih => exact ih _

lemma remainder (P : Polynomial F) (hp : P.Monic) (x y : Polynomial F) :
    x %ₘ P = y %ₘ P ↔ P ∣ x-y := by
  rw [← modByMonic_eq_zero_iff_dvd hp, sub_modByMonic, sub_eq_zero]

theorem congruent (P : Polynomial F) (hp : P.Monic) (k : ℕ) (x y : Polynomial F) :
    (∀ j < k, digit P j x = digit P j y) ↔ P^k ∣ x-y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have step (h : x %ₘ P = y %ₘ P) :
        P^(k+1) ∣ x-y ↔ P^k ∣ (x /ₘ P) - (y /ₘ P) := by
      have eq : x-y = P * ((x /ₘ P) - (y /ₘ P)) := by
        calc
          _ = (x %ₘ P + P * (x /ₘ P)) - (y %ₘ P + P * (y /ₘ P)) := by
            rw [modByMonic_add_div, modByMonic_add_div]
          _ = _ := by rw [h,mul_sub,add_sub_add_left_eq_sub]
      rw [eq,pow_succ',mul_dvd_mul_iff_left hp.ne_zero]
    constructor
    · intro h
      exact (step (h 0 (by omega))).mpr ((ih _ _).mp (fun j hj => h (j+1) (by omega)))
    · intro h
      have h₀ : x %ₘ P = y %ₘ P := (remainder P hp x y).mpr
        (dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) h)
      rintro (_|j) hj
      · exact h₀
      · exact (ih _ _).mpr ((step h₀).mp h) j (by omega)

abbrev Point (n : ℕ) := Option (Fin n)
abbrev Block (n : ℕ) := Point n × ℕ

def width (M : Moduli F n) (b : ℕ) : Point n → ℕ
  | none => b
  | some i => (M i).natDegree

abbrev Value (M : Moduli F n) (b : ℕ) (u : Block n) := Fin (width M b u.1) → F

def block (M : Moduli F n) (b : ℕ) (x : Form F d) (u : Block n) : Value M b u :=
  match u with
  | (none, j) => fun i => (chart x).coeff (d - (j*b+i.val))
  | (some p, j) => fun i => (digit (M p) j (chart x)).coeff i.val

def lengthAt (S : Finset (Block n)) (p : Point n) := (S.filter (fun u => u.1 = p)).card

def down (S : Finset (Block n)) := ∀ p j, (p,j) ∈ S → ∀ k < j, (p,k) ∈ S

lemma mem_prefix {S : Finset (Block n)} (h : down S) (p : Point n) (j : ℕ) :
    (p,j) ∈ S ↔ j < lengthAt S p := by
  let f : ℕ ↪ Block n := ⟨fun k => (p,k),fun _ _ e => congrArg Prod.snd e⟩
  let A := S.filter (fun u => u.1 = p)
  constructor
  · intro hj
    have incl : (range (j+1)).map f ⊆ A := by
      intro u hu
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hu
      exact mem_filter.mpr ⟨(Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))).elim
        (fun e => h p j hj k e) (fun e => e ▸ hj),rfl⟩
    have := card_le_card incl
    rw [card_map,card_range] at this
    exact this
  · intro hlen
    by_contra hj
    have incl : A ⊆ (range j).map f := by
      rintro ⟨p',k⟩ hu
      obtain ⟨hk,he⟩ := mem_filter.mp hu
      change p' = p at he
      subst p'
      have lt : k < j := by
        by_contra! hn
        exact hj ((Nat.lt_or_eq_of_le hn).elim (h p k hk j) (fun e => e ▸ hk))
      exact mem_map.mpr ⟨k,mem_range.mpr lt,rfl⟩
    have := card_le_card incl
    rw [card_map,card_range] at this
    exact (not_lt_of_ge this) hlen

def powers (M : Moduli F n) (S : Finset (Block n)) : Moduli F n :=
  fun i => M i ^ lengthAt S (some i)

def cost (M : Moduli F n) (b : ℕ) (S : Finset (Block n)) := ∑ u ∈ S, width M b u.1

theorem cost_eq (M : Moduli F n) (hm : ∀ i, (M i).Monic) (b : ℕ) (S : Finset (Block n)) :
    cost M b S = finiteCost (powers M S) + lengthAt S none*b := by
  unfold cost
  rw [← sum_fiberwise S Prod.fst]
  have eq (p : Point n) : (∑ u ∈ S with u.1 = p, width M b u.1) = lengthAt S p * width M b p := by
    calc
      _ = ∑ _u ∈ S with _u.1 = p, width M b p := sum_congr rfl
        (fun u hu => congrArg (width M b) (mem_filter.mp hu).2)
      _ = _ := by simp [lengthAt]
  simp_rw [eq]
  rw [Fintype.sum_option,add_comm]
  simp only [width,finiteCost,powers,(hm _).natDegree_pow]

variable (M : Moduli F n) (b : ℕ)

abbrev Data (S : Finset (Block n)) := (u : S) → Value M b u.val
abbrev Tail (S : Finset (Block n)) (d : ℕ) :=
  Free (powers M S) (lengthAt S none*b) d

def restrict (S : Finset (Block n)) (x : Form F d) : Data M b S :=
  fun u => block M b x u

def split (S : Finset (Block n)) (x : Form F d) : Data M b S × Tail M b S d :=
  (restrict M b S x, middle (powers M S) (lengthAt S none*b) x)

theorem read_eq {S : Finset (Block n)} (hs : down S)
    (hm : ∀ i, (M i).Monic) {x y : Form F d}
    (he : restrict M b S x = restrict M b S y) :
    read (powers M S) (lengthAt S none*b) x = read (powers M S) (lengthAt S none*b) y := by
  apply Prod.ext
  · funext i j
    have hp := hm i
    have hd : M i ^ lengthAt S (some i) ∣ chart x - chart y := by
      apply (congruent _ hp _ _ _).mp
      intro k hk
      apply Polynomial.ext
      intro l
      by_cases hl : l < (M i).natDegree
      · have hk' := (mem_prefix hs (some i) k).mpr hk
        exact congrFun (congrFun he ⟨(some i,k),hk'⟩) ⟨l,hl⟩
      · have hz (p : Polynomial F) := (degree_lt_iff_coeff_zero _ _).mp
          (short _ hp k p) l (Nat.le_of_not_gt hl)
        rw [hz,hz]
    exact congrArg (fun v : Polynomial F => v.coeff j.val)
      ((remainder _ (hp.pow _) _ _).mpr hd)
  · funext j
    have hb : 0 < b := by
      by_contra! hn
      have hj := j.isLt
      simp [Nat.eq_zero_of_le_zero hn] at hj
    have hk := (mem_prefix hs none (j.val/b)).mpr ((Nat.div_lt_iff_lt_mul hb).mpr j.isLt)
    have e := congrFun (congrFun he ⟨(none,j.val/b),hk⟩) ⟨j.val%b,Nat.mod_lt _ hb⟩
    have hd : j.val/b*b + j.val%b = j.val := by rw [mul_comm,Nat.div_add_mod]
    simpa only [Residue.read, restrict, block, hd] using e

variable [Fintype F]

theorem card (S : Finset (Block n)) :
    Fintype.card (Data M b S) = Fintype.card F ^ cost M b S := by
  unfold Data Value
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,prod_pow_eq_pow_sum]
  rw [sum_coe_sort S (fun u => width M b u.1)]
  rfl

theorem bijective (S : Finset (Block n)) (hs : down S)
    (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    (ht : cost M b S ≤ d+1) :
    Function.Bijective (split (d := d) M b S) := by
  have hcost := cost_eq M hm b S
  rw [hcost] at ht
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    apply Residue.injective (powers M S) (lengthAt S none*b)
      (fun i => (hm i).pow _) (fun i j h => (hc i j h).pow) ht
    have hh := congrArg Prod.snd h
    exact Prod.ext (read_eq M b hs hm (congrArg Prod.fst h)) hh
  · rw [Fintype.card_prod, card, hcost]
    simp only [Form, Tail, Free, Fintype.card_fun, Fintype.card_fin, ← pow_add,
      Nat.add_sub_of_le ht]

abbrev Fiber (d : ℕ) (R : Finset (Block n)) (a : Data M b R) :=
  {x : Form F d // restrict M b R x = a}

def extend (R S : Finset (Block n)) (a : Data M b R) (x : Fiber M b d R a) :
    Data M b S × Tail M b (R ∪ S) d :=
  (restrict M b S x.val,(split M b (R ∪ S) x.val).2)

theorem conditional (R S : Finset (Block n)) (a : Data M b R)
    (hdis : Disjoint R S) (hs : down (R ∪ S))
    (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    (ht : cost M b (R ∪ S) ≤ d+1) :
    Function.Bijective (extend (d := d) M b R S a) := by
  obtain ⟨hi,ho⟩ := bijective M b (R ∪ S) hs hm hc ht
  constructor
  · intro x y h
    apply Subtype.ext
    apply hi
    have hf := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    refine Prod.ext ?_ hr
    funext u
    rcases mem_union.mp u.property with hR | hS
    · exact congrFun (x.property.trans y.property.symm) ⟨u.val,hR⟩
    · exact congrFun hf ⟨u.val,hS⟩
  · rintro ⟨v,w⟩
    let z : Data M b (R ∪ S) := fun u =>
      if h : u.val ∈ R then a ⟨u.val,h⟩ else v ⟨u.val,(mem_union.mp u.property).resolve_left h⟩
    obtain ⟨x,hx⟩ := ho (z,w)
    have hz : restrict M b (R ∪ S) x = z := congrArg Prod.fst hx
    have he : restrict M b R x = a := by
      funext u
      have := congrFun hz ⟨u.val,mem_union_left S u.property⟩
      simpa only [restrict,z,dif_pos u.property] using this
    have he' : restrict M b S x = v := by
      funext u
      have := congrFun hz ⟨u.val,mem_union_right R u.property⟩
      have hn : u.val ∉ R := disjoint_left.mp hdis.symm u.property
      simpa only [restrict,z,dif_neg hn] using this
    have htail := congrArg Prod.snd hx
    exact ⟨⟨x,he⟩,Prod.ext he' htail⟩

end
end OneWay.Digits

namespace OneWay.Digits
open Polynomial OneWay.Identity OneWay.Residue Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {d n : ℕ}

def quotient (P : Polynomial F) (hp : P.Monic) : Polynomial F →ₗ[F] Polynomial F where
  toFun x := x /ₘ P
  map_add' x y := by
    apply mul_left_cancel₀ hp.ne_zero
    have h := modByMonic_add_div (x+y) P
    rw [add_modByMonic] at h
    linear_combination h - modByMonic_add_div x P - modByMonic_add_div y P
  map_smul' r x := by
    apply mul_left_cancel₀ hp.ne_zero
    have h := modByMonic_add_div (r • x) P
    rw [smul_modByMonic] at h
    simp only [smul_eq_C_mul, RingHom.id_apply] at h ⊢
    linear_combination h - C r * modByMonic_add_div x P

def digitMap (P : Polynomial F) (hp : P.Monic) (j : ℕ) :
    Polynomial F →ₗ[F] Polynomial F where
  toFun := digit P j
  map_add' x y := by
    induction j generalizing x y with
    | zero => exact add_modByMonic _ _
    | succ j ih =>
      change digit P j (quotient P hp (x+y)) = _
      rw [map_add, ih]
      rfl
  map_smul' r x := by
    induction j generalizing x with
    | zero => exact smul_modByMonic _ _
    | succ j ih =>
      change digit P j (quotient P hp (r • x)) = _
      rw [map_smul, ih]
      rfl

def chartMap : Form F d →ₗ[F] Polynomial F where
  toFun := chart
  map_add' _ _ := by simp [chart,add_mul,sum_add_distrib]
  map_smul' _ _ := by simp [chart,smul_eq_C_mul,mul_sum,mul_assoc]

def blockMap (M : Moduli F n) (hm : ∀ i, (M i).Monic) (b : ℕ) (u : Block n) :
    Form F d →ₗ[F] Value M b u where
  toFun x := block M b x u
  map_add' x y := by
    rcases u with ⟨_|i,j⟩
    · funext k
      change (chartMap (x+y)).coeff _ = _
      rw [map_add,coeff_add]
      rfl
    · funext k
      change ((digitMap _ (hm i) j) (chartMap (x+y))).coeff _ = _
      rw [map_add,map_add,coeff_add]
      rfl
  map_smul' r x := by
    rcases u with ⟨_|i,j⟩
    · funext k
      change (chartMap (r • x)).coeff _ = _
      rw [map_smul,coeff_smul]
      rfl
    · funext k
      change ((digitMap _ (hm i) j) (chartMap (r • x))).coeff _ = _
      rw [map_smul,map_smul,coeff_smul]
      rfl

end
end OneWay.Digits

namespace OneWay.Digits
open Polynomial OneWay.Identity OneWay.Residue Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e : ℕ}
variable (M : Moduli F n) (b : ℕ) (R T : Finset (Block n)) (a : Data M b R) (z : Data M b T)

abbrev PairBlock (n : ℕ) := Block n ⊕ Block n
abbrev PairFiber := Fiber M b d R a × Fiber M b e T z
abbrev PairValue (u : PairBlock n) := Value M b (Sum.elim id id u)

def pairRead (x : PairFiber (d := d) (e := e) M b R T a z) (u : PairBlock n) : PairValue M b u :=
  match u with
  | .inl v => block M b x.1.val v
  | .inr v => block M b x.2.val v

theorem pairFlat (S : Finset (PairBlock n))
    (hl : Disjoint R S.toLeft) (hr : Disjoint T S.toRight)
    (hL : down (R ∪ S.toLeft)) (hR : down (T ∪ S.toRight))
    (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    (hX : cost M b (R ∪ S.toLeft) ≤ d+1) (hY : cost M b (T ∪ S.toRight) ≤ e+1) :
    Overlap.Flat (pairRead (d := d) (e := e) M b R T a z)
      (fun _ => (Fintype.card (PairFiber (d := d) (e := e) M b R T a z) : ℝ)⁻¹)
      (fun u => (Fintype.card (PairValue M b u) : ℝ)⁻¹) S := by
  let l := Equiv.ofBijective _ (conditional M b R S.toLeft a hl hL hm hc hX)
  let r := Equiv.ofBijective _ (conditional M b T S.toRight z hr hR hm hc hY)
  let f := fun x : PairFiber (d := d) (e := e) M b R T a z =>
    ((fun u : S => pairRead M b R T a z x u.val), (l x.1).2, (r x.2).2)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hh := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      have h₁ := congrArg Prod.fst ht
      have h₂ := congrArg Prod.snd ht
      apply Prod.ext
      · apply l.injective
        refine Prod.ext ?_ h₁
        funext u
        exact congrFun hh ⟨.inl u.val,mem_toLeft.mp u.property⟩
      · apply r.injective
        refine Prod.ext ?_ h₂
        funext u
        exact congrFun hh ⟨.inr u.val,mem_toRight.mp u.property⟩
    · rintro ⟨v,wl,wr⟩
      let vl : Data M b S.toLeft := fun u => v ⟨.inl u.val,mem_toLeft.mp u.property⟩
      let vr : Data M b S.toRight := fun u => v ⟨.inr u.val,mem_toRight.mp u.property⟩
      obtain ⟨x,hx⟩ := l.surjective (vl,wl)
      obtain ⟨y,hy⟩ := r.surjective (vr,wr)
      refine ⟨(x,y),Prod.ext ?_ ?_⟩
      · funext u
        rcases u with ⟨u|u,hu⟩
        · exact congrFun (congrArg Prod.fst hx) ⟨u,mem_toLeft.mpr hu⟩
        · exact congrFun (congrArg Prod.fst hy) ⟨u,mem_toRight.mpr hu⟩
      · simp only [f,hx,hy]
  exact Overlap.flat_of_split _ S (Equiv.ofBijective f hf) (fun _ _ => rfl)

end
end OneWay.Digits

namespace OneWay.Digits
open Polynomial OneWay.Identity OneWay.Residue Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}
variable (M : Moduli F n) (b : ℕ) (R T : Finset (Block n)) (a : Data M b R) (z : Data M b T)

def needs (u v : Block n) := u ∈ R ∨ (v ∉ R ∧ u.1 = v.1 ∧ v.2 < u.2)

lemma closed_iff (S : Finset (Block n)) (hd : down R) :
    Footprints.Closed (needs R) S ↔ Disjoint R S ∧ down (R ∪ S) := by
  constructor
  · intro hs
    refine ⟨disjoint_left.mpr ?_, ?_⟩
    · intro u hu hv
      have hr := hs u hv (none, S.sup Prod.snd + 1) (Or.inl hu)
      have le := Finset.le_sup (f := Prod.snd) hr
      exact Nat.not_succ_le_self _ le
    · intro p j hj k hk
      rcases mem_union.mp hj with hj|hj
      · exact mem_union_left _ (hd p j hj k hk)
      by_cases he : (p,k) ∈ R
      · exact mem_union_left _ he
      · exact mem_union_right _ (hs (p,j) hj (p,k) (Or.inr ⟨he,rfl,hk⟩))
  · rintro ⟨hs,hp⟩ ⟨p,j⟩ hj ⟨q,k⟩ (h|⟨hn,he,hk⟩)
    · exact (disjoint_left.mp hs h hj).elim
    · change p = q at he
      subst q
      exact (mem_union.mp (hp p j (mem_union_right _ hj) k hk)).resolve_left hn

def pairNeeds : PairBlock n → PairBlock n → Prop
  | .inl u, .inl v => needs R u v
  | .inr u, .inr v => needs T u v
  | _, _ => False

end
end OneWay.Digits

namespace OneWay.Digits
open Polynomial OneWay.Identity OneWay.Residue Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

end
end OneWay.Digits

end
section
/- OneWay.DirectPruning -/

namespace OneWay.Counting
open Communication Sampling Prune Finset Overlap
noncomputable section
open scoped Classical
variable {X G I B : Type} [Fintype X] [Fintype G] [Nonempty G] {Y : B → Type}

end
end OneWay.Counting

end
section
/- OneWay.SqrtPrefixOverlap -/

namespace OneWay.SqrtPrefix
open Finset Prune Overlap Communication
open scoped Classical
noncomputable section
variable {X B : Type} [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq B]
variable {Y : B → Type} (read : X → (b : B) → Y b)

def bits (width : B → ℕ) (S : Finset B) := ∑ i ∈ S, width i

omit [DecidableEq B] in
lemma bits_mono (width : B → ℕ) {S T : Finset B} (h : S ⊆ T) :
    bits width S ≤ bits width T := sum_le_sum_of_subset h

lemma bits_union (width : B → ℕ) (S T : Finset B) :
    bits width (S ∪ T) ≤ bits width S + bits width T := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := width)
  unfold bits; omega

abbrev Key (C : Finset (Finset B)) := C × X

def keys (width : B → ℕ) (C : Finset (Finset B)) (empty : ∅ ∈ C) : Peeling.Prefixes X (Key (X := X) C) where
  fiber i := cyl read (read i.2) i.1.val
  cost i := bits width i.1.val
  root := (⟨∅,empty⟩,Classical.choice inferInstance)
  total := by ext; simp
  zero := by simp [bits]
  inhabited i := ⟨i.2,by simp⟩

def onSet (A : Finset X) (hn : A.Nonempty) : Law X where
  w x := if x ∈ A then (A.card : ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.card_ne_zero)

omit [Nonempty X] in
lemma onSet_mass (A : Finset X) (hn : A.Nonempty) (J : Finset X) :
    mass (onSet A hn).w J = ((A ∩ J).card : ℝ)/A.card := by
  simp [mass,onSet,inter_comm,div_eq_mul_inv]

omit [DecidableEq X] in
lemma uniform_mass (J : Finset X) :
    mass (uniform X).w J = (J.card : ℝ)/Fintype.card X := by
  simp [mass,uniform,div_eq_mul_inv]

lemma piece_cap (width : B → ℕ) (C : Finset (Finset B)) (empty : ∅ ∈ C) (b ε : ℝ) (N : ℕ) (hb : 1≤b)
    (A U : Finset X) (hn : A.Nonempty) (i : Key (X := X) C)
    (hU : U ⊆ A) (good : Good (keys read width C empty) b ε N U i)
    (L : Finset B) (z : (u : B) → Y u) (hl : i.1.val ∪ L ∈ C)
    (K : ℝ) (hk : b^bits width L ≤ K) :
    let H := cyl read (read i.2) i.1.val
    let J := cyl read z L
    mass (onSet A hn).w (U ∩ J) * mass (uniform X).w H ≤
      K * mass (onSet A hn).w U * mass (uniform X).w (H ∩ J) := by
  intro H J
  have hu : U ⊆ H := good.sub
  have hnK : 0 ≤ K := (pow_nonneg (by linarith) _).trans hk
  by_cases hne : (H ∩ J).Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp hne
    have hUJ : U ∩ J = ∅ := subset_empty.mp (he ▸ inter_subset_inter hu Subset.rfl)
    simp [he,hUJ,mass]
  obtain ⟨x,hx⟩ := hne
  let t : Key (X := X) C := (⟨i.1.val ∪ L,hl⟩,x)
  have he : (keys read width C empty).fiber t = H ∩ J := by
    ext y
    have hm := mem_inter.mp hx
    change (y ∈ cyl read (read x) (i.1.val ∪ L)) ↔
      y ∈ cyl read (read i.2) i.1.val ∩ cyl read z L
    simp only [H,J,mem_cyl,mem_inter] at hm ⊢
    constructor
    · intro h
      exact ⟨fun u hu => (h u (mem_union_left _ hu)).trans (hm.1 u hu),
        fun u hu => (h u (mem_union_right _ hu)).trans (hm.2 u hu)⟩
    · rintro ⟨h₁,h₂⟩ u hu
      rcases mem_union.mp hu with h|h
      · exact (h₁ u h).trans (hm.1 u h).symm
      · exact (h₂ u h).trans (hm.2 u h).symm
  have hcost : (keys read width C empty).cost t = (keys read width C empty).cost i + (bits width (L \ i.1.val)) := by
    change bits width (i.1.val ∪ L) = bits width i.1.val + bits width (L \ i.1.val)
    unfold bits
    have hh := sum_union (s₁ := i.1.val) (s₂ := L \ i.1.val) (f := width) disjoint_sdiff
    simpa only [Finset.union_sdiff_self_eq_union] using hh
  have d := good.cap t _ (he ▸ inter_subset_left) hcost
  change ((U ∩ (keys read width C empty).fiber t).card : ℝ) / ((keys read width C empty).fiber t).card ≤
    _ * (((U ∩ H).card:ℝ)/H.card) at d
  rw [he,← inter_assoc,inter_eq_left.mpr hu] at d
  have Hpos : 0 < (H.card : ℝ) := by exact_mod_cast (show H.Nonempty from ⟨x,(mem_inter.mp hx).1⟩).card_pos
  have Ipos : 0 < ((H ∩ J).card : ℝ) := by exact_mod_cast (show (H ∩ J).Nonempty from ⟨x,hx⟩).card_pos
  have Apos : 0 < (A.card : ℝ) := by exact_mod_cast hn.card_pos
  have Xpos : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hk' : b^(bits width (L \ i.1.val)) ≤ K := (pow_le_pow_right₀ hb (bits_mono width sdiff_subset)).trans hk
  have d' := d.trans (mul_le_mul_of_nonneg_right hk' (show 0 ≤ ((U.card:ℝ) / H.card) by positivity))
  rw [←mul_div_assoc] at d'
  have e := (div_le_div_iff₀ Ipos Hpos).mp d'
  simp only [onSet_mass, uniform_mass,←inter_assoc,inter_eq_right.mpr hU]
  field_simp
  nlinarith only [e]

omit [Nonempty X] in

theorem group_cap (width : B → ℕ) (hw : ∀ i, 0 < width i) {I : Type} (w v : Law X) (D : Finset I) (U : I → Finset X)
    (L : Finset B) (R : I → Finset B) (E : Finset B → Finset X) (J : Finset X)
    (K : ℝ) (hk : 0 ≤ K) (sub : ∀ i ∈ D, R i ⊆ L)
    (dis : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (U i) (U j))
    (contain : ∀ i ∈ D, U i ⊆ E (R i))
    (spread : ∀ i ∈ D, mass w.w (E (R i)) ≤ 2^(bits width (R i)) * mass v.w (E (R i)))
    (pos : ∀ i ∈ D, 0 < mass v.w (E (R i)))
    (bound : ∀ i ∈ D, mass w.w (U i ∩ J)*mass v.w (E (R i)) ≤
      K*mass v.w J*mass w.w (U i)) :
    (∑ i ∈ D, mass w.w (U i ∩ J)) ≤ K * mass v.w J * 3^(bits width L) := by
  classical
  let A := K * mass v.w J
  have ha : 0 ≤ A := mul_nonneg hk (sum_nonneg fun x _ => v.nonneg x)
  have step (T : Finset B) : (∑ i ∈ D with R i = T, mass w.w (U i ∩ J)) ≤ A * 2^(bits width T) := by
    let S := D.filter (fun i => R i = T)
    by_cases hs : S = ∅
    · change (∑ i ∈ S, _) ≤ _
      rw [hs,sum_empty]
      positivity
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    obtain ⟨hjD,hjR⟩ := mem_filter.mp hj
    have he := pos j hjD
    have hw := spread j hjD
    rw [hjR] at he hw
    have hpay : (∑ i ∈ S, mass w.w (U i)) ≤ mass w.w (E T) := by
      rw [show (∑ i ∈ S, mass w.w (U i)) = mass w.w (S.biUnion U) by
        unfold mass
        exact (sum_biUnion (fun i hi j hj hij =>
          dis i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)).symm]
      apply Prune.mono _ w.nonneg
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      rw [← (mem_filter.mp hi).2]
      exact contain _ (mem_filter.mp hi).1 hx
    apply le_of_mul_le_mul_right _ he
    change (∑ i ∈ S, _) * _ ≤ _
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ S, A * mass w.w (U i) := sum_le_sum (fun i hi => by
        simpa only [(mem_filter.mp hi).2] using bound i (mem_filter.mp hi).1)
      _ = A * _ := (mul_sum ..).symm
      _ ≤ A * (2^(bits width T) * mass v.w (E T)) := mul_le_mul_of_nonneg_left (hpay.trans hw) ha
      _ = _ := by ring
  rw [← sum_fiberwise_of_maps_to (fun i (hi : i ∈ D) => mem_powerset.mpr (sub i hi))]
  refine (sum_le_sum (fun T _ => step T)).trans ?_
  rw [← mul_sum]
  have eq := prod_add (fun i : B => (2:ℝ)^width i) (fun _ => (1:ℝ)) L
  simp only [prod_const,one_pow,mul_one,Finset.prod_pow_eq_pow_sum] at eq
  have step' (i : B) : (2:ℝ)^width i + 1 ≤ 3^width i := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hw i))
    rw [hd]
    clear hd
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [pow_succ (2:ℝ) (d+1), pow_succ (3:ℝ) (d+1)]
      change (2:ℝ)^(d+1)+1 ≤ 3^(d+1) at ih
      linarith [show 0 ≤ (3:ℝ)^(d+1) by positivity]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold bits
  rw [←eq,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => step' i)

end
end OneWay.SqrtPrefix

end
section
/- OneWay.LevelTransfer -/

namespace OneWay.LevelTransfer
open Finset
noncomputable section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def dot (w g : X → ℝ) := ∑ x, w x * g x
def poly (u : I → ℝ) (e : I → X → ℝ) (x : X) := ∑ i, u i * e i x

theorem expand (w : X → ℝ) (e : I → X → ℝ) (u : I → ℝ) (p : ℕ) :
    dot w (fun x => poly u e x ^ p) =
      ∑ t : Fin p → I, (∏ j, u (t j)) * dot w (fun x => ∏ j, e (t j) x) := by
  classical
  simp only [dot,poly,Fintype.sum_pow,mul_sum,prod_mul_distrib]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem transfer (w : X → ℝ) (v : Y → ℝ) (e : I → X → ℝ)
    (h : I → Y → ℝ) (u : I → ℝ) (p : ℕ)
    (matchProd : ∀ t : Fin p → I, dot w (fun x => ∏ j, e (t j) x) =
        dot v (fun y => ∏ j, h (t j) y)) :
    dot w (fun x => poly u e x ^ p) = dot v (fun y => poly u h y ^ p) := by
  rw [expand,expand]
  simp only [matchProd]

def coeff (w f : X → ℝ) (e : I → X → ℝ) (i : I) :=
  dot (fun x => w x * f x) (e i)

theorem pair (w f : X → ℝ) (e : I → X → ℝ) :
    dot (fun x => w x * f x) (poly (coeff w f e) e) = ∑ i, coeff w f e i ^ 2 := by
  simp only [dot,poly,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_left_comm (w _ * f _), ← mul_sum, coeff, dot, pow_two]

theorem truncate (w f g : X → ℝ) (p : ℕ) (he : Even p) (hp : p ≠ 0)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2^p)
    (M R : ℝ) (hm : 1 ≤ M) (hr : 0 < R) (mass : dot w f ≤ M)
    (moment : dot w (fun x => g x^p) ≤ R^p) :
    dot (fun x => w x * f x) g ≤ 4*M*R := by
  let r := 2*R
  have hr' : 0 < r := by unfold r; positivity
  have pt (x : X) : f x * (g x/r) ≤ f x + (g x/R)^p := by
    have ha : g x/r ≤ 1 + (g x/r)^p := by
      rcases le_total (g x/r) 1 with hl|hl
      · linarith [he.pow_nonneg (g x/r)]
      · linarith [le_self_pow₀ hl hp]
    calc
      _ ≤ f x * (1 + (g x/r)^p) := mul_le_mul_of_nonneg_left ha (hf x).1
      _ ≤ f x + 2^p*(g x/r)^p := by
        rw [mul_add,mul_one]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hf x).2 (he.pow_nonneg _))
      _ = _ := by rw [← mul_pow,show 2*(g x/r)=g x/R by unfold r; ring]
  have hs : dot (fun x => w x * f x) g / r ≤ dot w f + dot w (fun x => g x^p)/R^p := by
    simp only [dot,div_eq_mul_inv,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hh := mul_le_mul_of_nonneg_left (pt x) (hw x)
    rw [div_pow] at hh
    simpa only [div_eq_mul_inv,mul_assoc,mul_add] using hh
  have h₁ := (div_le_one (pow_pos hr p)).mpr moment
  have h₂ := (div_le_iff₀ hr').mp (show dot (fun x => w x * f x) g / r ≤ 2*M by linarith)
  unfold r at h₂
  linarith

theorem bootstrap (w f : X → ℝ) (e : I → X → ℝ) (p : ℕ) (he : Even p) (hp : p ≠ 0)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2^p)
    (M A B : ℝ) (hm : 1 ≤ M) (ha : 0 < A) (hab : 4*A ≤ B) (mass : dot w f ≤ M)
    (moment : ∀ Γ : ℝ, M*B ≤ Γ → (∑ i, coeff w f e i ^ 2) ≤ Γ^2 →
       dot w (fun x => poly (coeff w f e) e x ^ p) ≤ (A*Γ)^p) :
    (∑ i, coeff w f e i ^ 2) ≤ (M*B)^2 := by
  by_contra! h
  let E := ∑ i, coeff w f e i ^ 2
  let Γ := Real.sqrt E
  have hs : Γ^2 = E := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have hB : 0 < B := by linarith
  have hpos : 0 < M*B := by positivity
  have hΓ : M*B < Γ :=
    (sq_lt_sq₀ hpos.le (Real.sqrt_nonneg _)).mp (hs.symm ▸ (show (M*B)^2 < E from h))
  have hn : 0 < Γ := hpos.trans hΓ
  have h' := truncate w f _ p he hp hw hf M (A*Γ) hm (mul_pos ha hn) mass
    (moment Γ hΓ.le hs.ge)
  rw [pair] at h'
  change E ≤ _ at h'
  have h'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ M)) hn.le
  nlinarith only [h',hs,h'',mul_lt_mul_of_pos_right hΓ hn]

end
end OneWay.LevelTransfer

end
section
/- SumOfSquares.Toolkit.Product.Space -/
namespace SoS
open Finset
structure FinProb (Ω : Type*) [Fintype Ω] where
  μ : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  sum_eq_one : ∑ ω, μ ω = 1
namespace FinProb
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinProb Ω)
noncomputable section
def kId (a w : Ω) : ℝ := if a = w then 1 else 0
def kAvg (_a w : Ω) : ℝ := P.μ w
def kL (a w : Ω) : ℝ := kId a w - P.μ w
def kT (ρ : ℝ) (a w : Ω) : ℝ := P.kAvg a w + ρ * P.kL a w
end
end FinProb
end SoS
end
section
/- OneWay.Points -/

namespace OneWay.Points
open Polynomial Finset Identity
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (C : ℕ)

abbrev Site := {p : Polynomial F // p.Monic ∧ Irreducible p ∧ p.natDegree ≤ C}

instance : Fintype (Site F C) := Fintype.ofInjective
  (fun p : Site F C => fun i : Fin (C+1) => p.val.coeff i.val) (by
    intro p q h
    apply Subtype.ext
    ext j
    by_cases hj : j < C+1
    · exact congrFun h ⟨j,hj⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.property.2.2 (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.property.2.2 (by omega))])

abbrev N := Fintype.card (Site F C)
def site : Fin (N F C) ≃ Site F C := (Fintype.equivFin _).symm

def M : Residue.Moduli F (N F C) := fun i =>
  let p := (site F C i).val
  p^(C/p.natDegree)

theorem monic (i : Fin (N F C)) : (M F C i).Monic :=
  (site F C i).property.1.pow _

abbrev Place := Digits.Point (N F C)
def width := Digits.width (M F C) C

abbrev Label := Place F C ⊕ Place F C
def place (u : Label F C) := Sum.elim id id u
abbrev Index := Σ u : Label F C, Fin (width F C (place F C u))

def raw (d e : ℕ) (u : Label F C) :
    Energy.Space F d e →ₗ[F] (Fin (width F C (place F C u)) → F) :=
  match u with
  | .inl p => (Digits.blockMap (M F C) (monic F C) C (p,0)).comp (LinearMap.fst F _ _)
  | .inr p => (Digits.blockMap (M F C) (monic F C) C (p,0)).comp (LinearMap.snd F _ _)

def read (d e : ℕ) (i : Index F C) : Energy.Space F d e →ₗ[F] F :=
  (LinearMap.proj i.2).comp (raw F C d e i.1)

end
end OneWay.Points

end
section
/- OneWay.PrefixDivisor -/

namespace OneWay.PrefixDivisor
open Digits Identity Polynomial Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {n d t : ℕ}

def Divides (t : ℕ) (D : Polynomial F) (d : ℕ) (Q : Polynomial F) :=
  ∃ W : Polynomial F, W.natDegree ≤ d-t ∧ Q = D*W

variable (M : Residue.Moduli F n) (b : ℕ) (R : Finset (Block n))

def D := ∏ i, powers M R i

theorem monic (hm : ∀ i, (M i).Monic) : (D M R).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (hm i).pow _)

theorem degree (hm : ∀ i, (M i).Monic) :
    (D M R).natDegree + lengthAt R none*b = cost M b R := by
  rw [cost_eq M hm b R]
  congr 1
  exact natDegree_prod_of_monic _ _ (fun i _ => (hm i).pow _)

lemma finite_dvd (hR : down R) (hm : ∀ i, (M i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    (x y : Form F d) (he : restrict M b R x = restrict M b R y) :
    D M R ∣ chart x - chart y := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ h
    exact (hc i j h).pow
  · intro i _
    apply (congruent _ (hm i) _ _ _).mp
    intro j hj
    ext k
    by_cases hk : k < (M i).natDegree
    · exact congrFun (congrFun he ⟨(some i,j),(mem_prefix hR _ _).mpr hj⟩) ⟨k,hk⟩
    · have hz (p : Polynomial F) := (degree_lt_iff_coeff_zero _ _).mp
        (short _ (hm i) j p) k (Nat.le_of_not_gt hk)
      rw [hz,hz]

lemma infinity_bound (hR : down R) (hm : ∀ i, (M i).Monic) (ht : cost M b R ≤ d)
    (x y : Form F d) (he : restrict M b R x = restrict M b R y) :
    (chart x - chart y).natDegree ≤ d - lengthAt R none*b := by
  have hex := congrArg Prod.snd (Digits.read_eq M b hR hm he)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub,sub_eq_zero]
  by_cases hd : j ≤ d
  · have hj' : d-j < lengthAt R none*b := by have := degree M b R hm; omega
    have := congrFun hex ⟨d-j,hj'⟩
    simpa only [Residue.read,Nat.sub_sub_self hd] using this
  · rw [coeff_eq_zero_of_natDegree_lt ((chart_degree x).trans_lt (Nat.lt_of_not_ge hd)),
        coeff_eq_zero_of_natDegree_lt ((chart_degree y).trans_lt (Nat.lt_of_not_ge hd))]

theorem agreement (hR : down R) (hm : ∀ i, (M i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) (ht : cost M b R ≤ d)
    (x y : Form F d) :
    restrict M b R x = restrict M b R y ↔ Divides (cost M b R) (D M R) d (chart x-chart y) := by
  have hd := degree M b R hm
  constructor
  · intro he
    obtain ⟨W,hW⟩ := finite_dvd M b R hR hm hc x y he
    refine ⟨W,?_,hW⟩
    by_cases hz : W = 0
    · simp [hz]
    have hh := infinity_bound M b R hR hm ht x y he
    rw [hW,natDegree_mul (monic M R hm).ne_zero hz] at hh
    omega
  · rintro ⟨W,hdeg,hW⟩
    funext u
    rcases u with ⟨⟨_|i,j⟩,hu⟩
    · funext k
      have hj := (mem_prefix hR _ _).mp hu
      have hh := Nat.mul_le_mul_right b (show j+1 ≤ lengthAt R none by omega)
      rw [add_mul,one_mul] at hh
      have hk : k.val < b := k.isLt
      have hi : (chart x - chart y).natDegree < d - (j*b+k.val) := by
        rw [hW]
        have h := natDegree_mul_le (p := D M R) (q := W)
        omega
      simpa only [coeff_sub,sub_eq_zero,Digits.restrict,block] using coeff_eq_zero_of_natDegree_lt hi
    · have hj := (mem_prefix hR _ _).mp hu
      have hv : M i ^ lengthAt R (some i) ∣ chart x - chart y :=
        dvd_trans (dvd_prod_of_mem (powers M R) (mem_univ i)) ⟨W,hW⟩
      have he := (congruent _ (hm i) _ _ _).mpr hv j hj
      funext k
      exact congrArg (fun p : Polynomial F => p.coeff k.val) he

variable (hR : down R) (hm : ∀ i, (M i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) (ht : cost M b R ≤ d)
    (x₀ : Form F d)

def affine (z : Form F (d-cost M b R)) : Form F d :=
  Substitution.form d (chart x₀ + D M R * chart z)

include hm ht in
theorem affine_chart (z : Form F (d-cost M b R)) :
    chart (affine M b R x₀ z) = chart x₀ + D M R * chart z := by
  apply Substitution.chart_form
  apply natDegree_add_le_of_degree_le (chart_degree x₀)
  have := degree M b R hm
  have := chart_degree z
  have := natDegree_mul_le (p := D M R) (q := chart z)
  omega

def param : Form F (d-cost M b R) ≃ Fiber M b d R (restrict M b R x₀) := by
  let f := fun z => affine M b R x₀ z
  have h (z : Form F (d-cost M b R)) : restrict M b R (f z) = restrict M b R x₀ := by
    apply (agreement M b R hR hm hc ht _ _).mpr
    refine ⟨chart z,chart_degree z,?_⟩
    rw [show chart (f z) = _ from affine_chart M b R hm ht x₀ z,add_sub_cancel_left]
  let g : Form F (d-cost M b R) → Fiber M b d R (restrict M b R x₀) := fun z => ⟨f z,h z⟩
  refine Equiv.ofBijective g ?_
  constructor
  · intro x y e
    have ee := congrArg Subtype.val e
    change f x = f y at ee
    have hh : chart (affine M b R x₀ x) = chart (affine M b R x₀ y) :=
      congrArg chart ee
    rw [affine_chart _ _ _ hm ht,affine_chart _ _ _ hm ht] at hh
    exact chart_injective (mul_left_cancel₀ (monic M R hm).ne_zero (add_left_cancel hh))
  · rintro ⟨x,hx⟩
    obtain ⟨W,hw,e⟩ := (agreement M b R hR hm hc ht _ _).mp hx
    refine ⟨Substitution.form _ W,Subtype.ext (chart_injective ?_)⟩
    change chart (affine M b R x₀ _) = chart x
    rw [affine_chart _ _ _ hm ht,Substitution.chart_form _ hw,← e]
    abel

theorem param_chart (z : Form F (d-cost M b R)) :
    chart ((param M b R hR hm hc ht x₀) z).val = chart x₀ + D M R * chart z :=
  affine_chart M b R hm ht x₀ z

end
end OneWay.PrefixDivisor

end
section
/- OneWay.PrefixSystem -/

namespace OneWay.PrefixSystem
open Digits Finset Identity Communication Prune
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}

abbrev Choices (n N : ℕ) := {R : Finset (Block n) // down R ∧ R.card ≤ N}

noncomputable instance (n N : ℕ) : Fintype (Choices n N) := by
  let B := ((univ : Finset (Point n)) ×ˢ range N).powerset
  have incl (R : Choices n N) : R.val ∈ B := by
    apply mem_powerset.mpr
    rintro ⟨p,j⟩ hj
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
    exact ((mem_prefix R.property.1 p j).mp hj).trans_le
      ((card_filter_le _ _).trans R.property.2)
  exact Fintype.ofInjective (fun R : Choices n N => (⟨R.val,incl R⟩ : B))
    (fun _ _ h => Subtype.ext (congrArg (fun s : B => s.val) h))

abbrev X (F : Type) (d e : ℕ) := Form F d × Form F e

structure State (F : Type) (n d e C : ℕ) where
  l : Choices n (3*C)
  r : Choices n (3*C)
  u : X F d e

instance : Fintype (State F n d e C) := Fintype.ofInjective
  (fun s => (s.l,s.r,s.u)) (by rintro ⟨l,r,u⟩ ⟨m,t,w⟩ h; cases h; rfl)

variable (M : Residue.Moduli F n) (b : ℕ)
variable (s : State F n d e C)

def set : Finset (X F d e) := univ.filter fun x =>
  restrict M b s.l.val x.1 = restrict M b s.l.val s.u.1 ∧
  restrict M b s.r.val x.2 = restrict M b s.r.val s.u.2

def system (d e C : ℕ) : Peeling.Prefixes (X F d e) (State F n d e C) where
  fiber := set M b
  cost s := s.l.val.card + s.r.val.card
  root := ⟨⟨∅,by simp [down]⟩,⟨∅,by simp [down]⟩,0⟩
  total := by
    ext x
    simp [set,funext_iff]
  zero := rfl
  inhabited s := ⟨s.u,by simp [set]⟩

abbrev PointSpace := PairFiber (d := d) (e := e) M b s.l.val s.r.val
  (restrict M b s.l.val s.u.1) (restrict M b s.r.val s.u.2)

abbrev read := pairRead (d := d) (e := e) M b s.l.val s.r.val
  (restrict M b s.l.val s.u.1) (restrict M b s.r.val s.u.2)

def emb : PointSpace M b s ↪ X F d e where
  toFun x := (x.1.val,x.2.val)
  inj' := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

instance : Nonempty (PointSpace M b s) := ⟨(⟨s.u.1,rfl⟩,⟨s.u.2,rfl⟩)⟩

theorem full : univ.map (emb M b s) = set M b s := by
  ext x
  simp only [set,mem_filter,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1.property,y.2.property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨(⟨x.1,h₁⟩,⟨x.2,h₂⟩),rfl⟩

def weight (A : Finset (X F d e)) (x : PointSpace M b s) : ℝ :=
  if emb M b s x ∈ A then (A.card : ℝ)⁻¹ else 0

omit [Fintype F] in
theorem weight_sum (A : Finset (X F d e)) (U : Finset (PointSpace M b s)) :
    mass (weight M b s A) U = ((A ∩ U.map (emb M b s)).card : ℝ) / A.card := by
  unfold mass weight
  rw [← sum_map U (emb M b s) (fun x => if x ∈ A then (A.card : ℝ)⁻¹ else 0), ← sum_filter]
  simp [filter_mem_eq_inter,inter_comm,div_eq_mul_inv]

def piece (A : Finset (X F d e)) (h : Peeling.Regular (system M b d e C) C A s) :
    Law (PointSpace M b s) where
  w := weight M b s A
  nonneg x := by unfold weight; split <;> positivity
  total := by
    change mass (weight M b s A) univ = _
    have hs : A ⊆ set M b s := h.2.1
    rw [weight_sum,full,inter_eq_left.mpr hs,div_self]
    exact_mod_cast h.1.card_ne_zero

theorem size : Fintype.card (PointSpace M b s) = (set M b s).card := by
  rw [← full,card_map,card_univ]

omit [Fintype F] in
lemma match_union (B D : Finset (Block n)) (x y : Form F d) :
    restrict M b (B ∪ D) x = restrict M b (B ∪ D) y ↔
    restrict M b B x = restrict M b B y ∧ restrict M b D x = restrict M b D y := by
  constructor
  · intro h
    exact ⟨funext fun u => congrFun h ⟨u.val,mem_union_left _ u.property⟩,
      funext fun u => congrFun h ⟨u.val,mem_union_right _ u.property⟩⟩
  · rintro ⟨h₁,h₂⟩
    funext u
    rcases mem_union.mp u.property with h|h
    · exact congrFun h₁ ⟨u.val,h⟩
    · exact congrFun h₂ ⟨u.val,h⟩

lemma match_cyl (S : Finset (PairBlock n)) (x y : PointSpace M b s)
    (z : (u : PairBlock n) → PairValue M b u)
    (hx : x ∈ Overlap.cyl (read M b s) z S) :
    y ∈ Overlap.cyl (read M b s) z S ↔
      restrict M b S.toLeft y.1.val = restrict M b S.toLeft x.1.val ∧
      restrict M b S.toRight y.2.val = restrict M b S.toRight x.2.val := by
  rw [Overlap.mem_cyl] at hx ⊢
  constructor
  · intro hy
    constructor
    · funext u
      have hu := mem_toLeft.mp u.property
      exact (hy _ hu).trans (hx _ hu).symm
    · funext u
      have hu := mem_toRight.mp u.property
      exact (hy _ hu).trans (hx _ hu).symm
  · rintro ⟨hl,hr⟩ (u|u) hu
    · exact (congrFun hl ⟨u,mem_toLeft.mpr hu⟩).trans (hx _ hu)
    · exact (congrFun hr ⟨u,mem_toRight.mpr hu⟩).trans (hx _ hu)

end
end OneWay.PrefixSystem

end
section
/- OneWay.SqrtPrefixCut -/

namespace OneWay.SqrtPrefix
open Finset Prune Overlap Communication Sampling
open scoped Classical
noncomputable section
variable {X B G : Type} [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
  [DecidableEq X] [DecidableEq B] {Y : B → Type}

theorem cut (read : X → (i : B) → Y i) (width : B → ℕ) (hw : ∀ i, 0 < width i)
    (C : Finset (Finset B)) (empty : ∅ ∈ C)
    (uni : ∀ S ∈ C, ∀ T ∈ C, (S ∪ T) ∈ C)
    (ins : ∀ S ∈ C, ∀ T ∈ C, (S ∩ T) ∈ C)
    (A : Finset X) (hn : A.Nonempty)
    (b ε K η : ℝ) (N n m : ℕ)
    (hb : 1<b) (hε : 0<ε) (hN : 1≤ε*b^N) (hk : b^n ≤ K)
    (P : G → Finset B) (hit : G → Finset B → Prop)
    (avoids : ∀ g S, ¬hit g S → Disjoint (P g) S)
    (rare : ∀ S ∈ C, bits width S ≤ N → mean (uniform G) (fun g => flag (hit g S)) ≤ η)
    (p : B → ℝ) (hp : ∀ i, 0 < p i)
    (flat : ∀ S ∈ C, bits width S ≤ N+n → Flat read (uniform X).w p S)
    (spread : ∀ S ∈ C, bits width S ≤ m → ∀ a, mass (onSet A hn).w (cyl read a S) ≤
        2^(bits width S) * mass (uniform X).w (cyl read a S)) :
    ∃ cut : G → Finset X,
      mean (uniform G) (fun g => mass (onSet A hn).w (cut g)) ≤
        ε * Fintype.card X / A.card + η ∧
      ∀ g L, L ∈ C → bits width L ≤ n → bits width (L \ P g) ≤ m → ∀ z,
        mass (onSet A hn).w (cyl read z L \ cut g) ≤
          K * 3^(bits width (L \ P g)) * mass (uniform X).w (cyl read z L) := by
  let key := Key (X := X) C
  let T := Chunk X key
  let D := keys read width C empty
  obtain ⟨I,hI,dis,rest⟩ := partition D b ε N hb hε hN A
  let U : T → Finset X := Prod.snd
  let H : T → Finset B := fun i => i.1.1.val
  let w := onSet A hn
  let v := uniform X
  let rem := A \ I.biUnion U
  let bad := fun g => I.filter (fun i => hit g (H i))
  let del := fun g => rem ∪ (bad g).biUnion U
  have hrem : mass w.w rem ≤ ε * Fintype.card X / A.card := by
    have hj : A ∩ rem = rem := inter_eq_right.mpr sdiff_subset
    change ((rem ∩ D.fiber D.root).card:ℝ) / (D.fiber D.root).card < ε at rest
    rw [D.total,inter_univ,card_univ] at rest
    rw [onSet_mass,hj]
    exact div_le_div_of_nonneg_right ((div_lt_iff₀ (by exact_mod_cast Fintype.card_pos)).mp rest).le
      (Nat.cast_nonneg _)
  have hη : 0 ≤ η := (sum_nonneg (fun g _ => mul_nonneg ((uniform G).nonneg g) (flag_nn (hit g ∅)))).trans (rare ∅ empty (by simp [bits]))
  have paid : (∑ i ∈ I, mass w.w (U i)) ≤ 1 := by
    rw [show (∑ i ∈ I, mass w.w (U i)) = mass w.w (I.biUnion U) by
      exact (sum_biUnion (fun i hi j hj hij => dis _ hi _ hj hij)).symm]
    exact (Prune.mono _ w.nonneg (subset_univ _)).trans_eq w.total
  refine ⟨del,?_,?_⟩
  · have loss (g : G) : mass w.w (del g) ≤ mass w.w rem +
        ∑ i ∈ I, flag (hit g (H i)) * mass w.w (U i) := by
      have bump : mass w.w (del g) ≤ mass w.w rem + mass w.w ((bad g).biUnion U) := by
        change mass w.w (rem ∪ (bad g).biUnion U) ≤ _
        rw [←sdiff_union_self_eq_union, mass, sum_union sdiff_disjoint]
        exact add_le_add_left (Prune.mono _ w.nonneg sdiff_subset) _
      apply bump.trans (add_le_add_right _ _)
      refine (union_bound _ w.nonneg U (bad g)).trans_eq ?_
      simp [bad,flag,sum_filter,ite_mul]
      apply sum_congr rfl
      intro i _
      by_cases h : hit g (H i) <;> simp [h]
    have cross : mean (uniform G) (fun g => ∑ i ∈ I, flag (hit g (H i))*mass w.w (U i)) =
        ∑ i ∈ I, mean (uniform G) (fun g => flag (hit g (H i))) * mass w.w (U i) := by
      simp only [mean,mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    calc
      _ ≤ _ := mean_mono (uniform G) loss
      _ = mass w.w rem + _ := by rw [mean_add,mean_const,cross]
      _ ≤ ε * Fintype.card X / A.card + ∑ i ∈ I, η * mass w.w (U i) := by
        apply add_le_add hrem
        exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
          (rare (H i) i.1.1.property (hI _ hi).2.2.small) (sum_nonneg fun x _ => w.nonneg x))
      _ ≤ _ := by
        rw [←mul_sum]
        exact add_le_add_right ((mul_le_mul_of_nonneg_left paid hη).trans_eq (mul_one η)) _
  · intro g L hL hsize hsmall z
    let J := cyl read z L
    let keep := I.filter (fun i => ¬hit g (H i) ∧ Agree z (read i.1.2) L (H i))
    let R := fun i : T => L ∩ H i
    let E := fun S => cyl read z S
    have hkeep (i) (hi : i ∈ keep) := (mem_filter.mp hi).2
    have hiI (i) (hi : i ∈ keep) : i ∈ I := (mem_filter.mp hi).1
    have label (i) (hi : i ∈ keep) : R i ⊆ L \ P g := by
      intro u hu
      obtain ⟨hL',hH'⟩ := mem_inter.mp hu
      exact mem_sdiff.mpr ⟨hL',fun hP => disjoint_left.mp (avoids _ _ (hkeep _ hi).1) hP hH'⟩
    have cover : mass w.w (J \ del g) ≤ ∑ i ∈ keep, mass w.w (U i ∩ J) := by
      change mass (onSet A hn).w _ ≤ _
      have restrict : mass (onSet A hn).w (J \ del g) = mass (onSet A hn).w (A ∩ (J \ del g)) := by
        simp only [onSet_mass,inter_self,←inter_assoc]
      rw [restrict]
      refine (Prune.mono _ w.nonneg (B := keep.biUnion fun i => U i ∩ J) ?_).trans
        (union_bound _ w.nonneg _ keep)
      intro x hx
      obtain ⟨hxA,hxJ,hnot⟩ := (show x ∈ A ∧ x ∈ J ∧ x ∉ del g by simpa only [mem_inter,mem_sdiff] using hx)
      have hxI : x ∈ I.biUnion U := by
        by_contra hx'
        exact hnot (mem_union_left _ (mem_sdiff.mpr ⟨hxA,hx'⟩))
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hxI
      have hxH := (hI i hi).2.2.sub hxi
      have hag : Agree z (read i.1.2) L (H i) := by
        intro a ha
        exact (((mem_cyl read z L x).mp hxJ) a (mem_inter.mp ha).1).symm.trans (((mem_cyl read (read i.1.2) (H i) x).mp hxH) a (mem_inter.mp ha).2)
      apply mem_biUnion.mpr
      exact ⟨i,mem_filter.mpr ⟨hi,fun e => hnot (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩,hxi⟩)),hag⟩,mem_inter.mpr ⟨hxi,hxJ⟩⟩
    have hk0 : 0 ≤ K := (pow_nonneg (by linarith) _).trans hk
    have h := group_cap width hw w v keep U (L \ P g) R E J K hk0 label
      (fun i hi j hj hij => dis i (hiI _ hi) j (hiI _ hj) hij)
      (fun i hi => ((hI i (hiI _ hi)).2.2.sub).trans (contains read z (read i.1.2) L (H i) (hkeep _ hi).2))
      (fun i hi => spread (R i) (ins _ hL _ i.1.1.property) ((bits_mono width (label _ hi)).trans hsmall) z)
      (fun i _ => by
        change 0 < mass (uniform X).w (cyl read z (R i))
        rw [flat _ (ins _ hL _ i.1.1.property) ((bits_mono width inter_subset_left).trans (by omega)) z]
        exact prod_pos fun _ _ => hp _)
      (fun i hi => by
        have hI' := (hI i (hiI _ hi)).2.2
        let H' := cyl read (read i.1.2) (H i)
        have prod := product read z (read i.1.2) L (H i) v.w p (hkeep _ hi).2
          (flat _ hL (by omega)) (flat _ i.1.1.property (hI'.small.trans (Nat.le_add_right _ _)))
          (flat _ (uni _ hL _ i.1.1.property) ((bits_union width _ _).trans (by
            have ss : bits width (H i) ≤ N := hI'.small
            omega)))
          (flat _ (ins _ hL _ i.1.1.property) ((bits_mono width inter_subset_left).trans (by omega)))
        change mass v.w (J ∩ H') * mass v.w (E (R i)) = mass v.w J * mass v.w H' at prod
        have Hpos : 0 < mass v.w H' := by
          rw [flat _ i.1.1.property (hI'.small.trans (Nat.le_add_right _ _)) _]
          exact prod_pos fun _ _ => hp _
        have e := piece_cap read width C empty b ε N hb.le A (U i) hn i.1 (hI _ (hiI _ hi)).2.1 hI'
          L z (uni _ i.1.1.property _ hL) K ((pow_le_pow_right₀ hb.le hsize).trans hk)
        change mass w.w (U i ∩ J)*mass v.w H' ≤ K * mass w.w (U i)*mass v.w (H' ∩ J) at e
        rw [inter_comm H' J] at e
        have nn : 0 ≤ mass v.w (E (R i)) := sum_nonneg (fun x _ => v.nonneg x)
        apply le_of_mul_le_mul_right _ Hpos
        calc
          _ = (mass w.w (U i ∩ J)*mass v.w H') * mass v.w (E (R i)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e nn
          _ = _ := by linear_combination (K*mass w.w (U i))*prod)
    exact cover.trans (h.trans_eq (by ring))

end
end OneWay.SqrtPrefix

end
section
/- OneWay.SqrtPrefixParam -/

namespace OneWay.SqrtPrefix
noncomputable section

def slope (C : ℕ) : ℝ := 1 + 1/(1024*C)
def tiny (C : ℕ) : ℝ := 1/2^(2*C)
def budget (C : ℕ) : ℕ := 2048*C^2

theorem slope_gt {C : ℕ} (hc : 0<C) : 1 < slope C := by
  unfold slope; linarith [show 0 < 1/(1024*(C:ℝ)) by positivity]

theorem enough {C : ℕ} (hc : 0<C) : 1 ≤ tiny C * (slope C)^(budget C) := by
  have h : 0 < (C:ℝ) := by exact_mod_cast hc
  let u : ℝ := 1/(1024*C)
  have hu : 0 < u := by dsimp [u]; positivity
  have eq : ((1024*C:ℕ):ℝ)*u=1 := by dsimp [u]; push_cast; field_simp
  have bern := one_add_mul_le_pow (show -2 ≤ u by linarith) (1024*C)
  rw [eq] at bern
  change 1 ≤ 1/(2:ℝ)^(2*C) * (1+u)^(budget C)
  rw [one_div_mul_eq_div,le_div_iff₀ (show 0<(2:ℝ)^(2*C) by positivity),one_mul]
  rw [show budget C = 1024*C*(2*C) by unfold budget; ring,pow_mul (1+u)]
  apply pow_le_pow_left₀ (by norm_num)
  norm_num at bern
  exact bern

theorem low_slope {C : ℕ} (hc : 0<C) : (slope C)^(3*C) ≤ 129/128 := by
  have h : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  let u : ℝ := 1/(1024*C)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := by dsimp [u]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have scale : ((3*C:ℕ):ℝ)*u=3/1024 := by dsimp [u]; push_cast; field_simp
  have bern := one_add_mul_le_pow (show -2 ≤ -u by linarith) (3*C)
  rw [mul_neg,scale] at bern
  have mm : ((1-u)*(1+u))^(3*C) ≤ (1:ℝ)^(3*C) :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg u]) _
  rw [mul_pow,one_pow] at mm
  have m := (mul_le_mul_of_nonneg_right bern (show 0≤(1+u)^(3*C) by positivity))
  change (1+u)^(3*C) ≤ _
  rw [←sub_eq_add_neg] at m
  linarith [m.trans mm]

end
end OneWay.SqrtPrefix

end
section
/- OneWay.PlaceMap -/

namespace OneWay.PlaceMap
open Polynomial Finset Identity Substitution Points
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (B : ℕ)

def eqn : Place F B → Polynomial F
  | none => 1
  | some i => (site F B i).val

def deg : Place F B → ℕ
  | none => 1
  | some i => (site F B i).val.natDegree

lemma mon (p : Place F B) : (eqn F B p).Monic := by
  cases p with
  | none => exact monic_one
  | some i => exact (site F B i).property.1

lemma small (p : Place F B) : (eqn F B p).natDegree ≤ deg F B p := by
  cases p <;> simp [eqn,deg]

lemma cheap (hB : 0 < B) (p : Place F B) : deg F B p ≤ B := by
  cases p with
  | none => exact hB
  | some i => exact (site F B i).property.2.2

omit [Fintype F] in
lemma pos_of_nonunit {q : Polynomial F} (hne : q ≠ 0) (hu : ¬ IsUnit q) :
    0 < q.natDegree := by
  by_contra! hh
  apply hu
  apply isUnit_iff_degree_eq_zero.mpr
  simp [degree_eq_natDegree hne, Nat.eq_zero_of_le_zero hh]

lemma positive (p : Place F B) : 0 < deg F B p := by
  cases p with
  | none => exact Nat.zero_lt_one
  | some i =>
    exact pos_of_nonunit F (site F B i).property.1.ne_zero
      (site F B i).property.2.1.not_isUnit

def Atom (d : ℕ) (p : Polynomial F) : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j → i+j=d → ∀ a b : Polynomial F,
    a.natDegree ≤ i → b.natDegree ≤ j → p ≠ a*b

lemma indiv (p : Place F B) : Atom F (deg F B p) (eqn F B p) := by
  intro i j hi hj hd a b ha hb he
  cases p with
  | none => simp only [deg] at hd; omega
  | some t =>
    have hp := (site F B t).property.2.1
    have h : (eqn F B (some t)).natDegree = i+j := hd.symm
    rw [he] at h
    have hh : (a*b).natDegree ≤ a.natDegree + b.natDegree := natDegree_mul_le
    rcases hp.isUnit_or_isUnit he with e | e <;>
      have := natDegree_eq_zero_of_isUnit e <;> omega

omit [Fintype F] in
lemma moved_atom (g : Orbit.GL F) {d : ℕ} {q : Polynomial F} (hq : q.natDegree ≤ d)
    (atom : Atom F d q) : Atom F d (act g.val d q) := by
  intro i j hi hj hd a b ha hb e
  have h := Substitution.undo g.val g.property q hq
  rw [e,← hd,Substitution.mul _ _ _ ha hb] at h
  exact atom i j hi hj hd _ _ (Substitution.deg _ _) (Substitution.deg _ _) h.symm

omit [Fintype F] in
lemma atom_irred {d : ℕ} {p : Polynomial F} (hd : 0 < d) (hp : p.natDegree = d)
    (ha : Atom F d p) : Irreducible p := by
  have hn : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
  refine irreducible_iff.mpr ⟨?_,?_⟩
  · intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  intro a b e
  by_contra! h
  have he : a*b ≠ 0 := e ▸ hn
  have h₁ := left_ne_zero_of_mul he
  have h₂ := right_ne_zero_of_mul he
  rw [e,natDegree_mul h₁ h₂] at hp
  exact ha _ _ (pos_of_nonunit F h₁ h.1) (pos_of_nonunit F h₂ h.2) hp a b le_rfl le_rfl e

lemma classify {d : ℕ} (hd : 0 < d) (hD : d ≤ B) (p : Polynomial F) (hp : p.natDegree ≤ d)
    (hn : p ≠ 0) (ha : Atom F d p) :
    ∃ t : Place F B, deg F B t = d ∧ ∃ a : F, a ≠ 0 ∧ p = C a * eqn F B t := by
  by_cases e : p.natDegree = d
  · let a := p.leadingCoeff
    have h₁ : a ≠ 0 := leadingCoeff_ne_zero.mpr hn
    let q := C a⁻¹ * p
    have hm : q.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ h₁)
    have hh : q.natDegree = d := (natDegree_C_mul (inv_ne_zero h₁)).trans e
    have he : p = C a * q := by simp [q,← mul_assoc,← map_mul,h₁]
    have hq : Atom F d q := by
      intro i j hi hj hij x y hx hy heq
      apply ha i j hi hj hij (C a*x) y ((natDegree_C_mul_le _ _).trans hx) hy
      rw [he,heq,mul_assoc]
    let t : Site F B := ⟨q,hm,atom_irred F hd hh hq,hh.le.trans hD⟩
    refine ⟨some ((site F B).symm t),?_,a,h₁,?_⟩
    · simpa [deg,t] using hh
    · simpa [eqn,t] using he
  · have he : d=1 := by
      by_contra hi
      exact ha 1 (d-1) (by omega) (by omega) (by omega) 1 p (by simp) (by omega) (one_mul _).symm
    have hz := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    refine ⟨none,he.symm,p.coeff 0,?_,by simpa [eqn] using hz⟩
    intro hc
    rw [hc,map_zero] at hz
    exact hn hz

lemma unique : Function.Injective (eqn F B) := by
  intro p q e
  cases p <;> cases q
  · rfl
  · rename_i i
    change 1 = (site F B i).val at e
    exact ((site F B i).property.2.1.not_isUnit (e ▸ isUnit_one)).elim
  · rename_i i
    change (site F B i).val = 1 at e
    exact ((site F B i).property.2.1.not_isUnit (e.symm ▸ isUnit_one)).elim
  · exact congrArg some ((site F B).injective (Subtype.ext e))

variable (hB : 0 < B) (g : Orbit.GL F)

include hB in
lemma exists_image (p : Place F B) :
    ∃ t : Place F B, deg F B t = deg F B p ∧
      ∃ a : F, a ≠ 0 ∧ act g.val (deg F B p) (eqn F B p) = C a * eqn F B t := by
  refine classify F B (positive F B p) (cheap F B hB p) _ (Substitution.deg _ _) ?_
    (moved_atom F g (small F B p) (indiv F B p))
  intro he
  have hh := undo g.val g.property _ (small F B p)
  rw [he,map_zero] at hh
  exact (mon F B p).ne_zero hh.symm

def image (p : Place F B) := Classical.choose (exists_image F B hB g p)

lemma injective : Function.Injective (image F B hB g) := by
  intro p q hd
  obtain ⟨hp,a,ha,ep⟩ := Classical.choose_spec (exists_image F B hB g p)
  obtain ⟨hq,b,hb,eq⟩ := Classical.choose_spec (exists_image F B hB g q)
  unfold image at hd
  rw [hd] at hp ep
  have de := hp.symm.trans hq
  have h₁ := undo g.val g.property _ (small F B p)
  have h₂ := undo g.val g.property _ (small F B q)
  rw [ep,← smul_eq_C_mul,map_smul,smul_eq_C_mul,de] at h₁
  rw [eq,← smul_eq_C_mul,map_smul,smul_eq_C_mul] at h₂
  have he : C b * eqn F B p = C a * eqn F B q := by
    conv_lhs => rw [← h₁]
    conv_rhs => rw [← h₂]
    ring
  have ee := congrArg leadingCoeff he
  simp only [leadingCoeff_mul,leadingCoeff_C,(mon F B p).leadingCoeff,
    (mon F B q).leadingCoeff,mul_one] at ee
  rw [ee] at he
  exact unique F B (mul_left_cancel₀ (C_ne_zero.mpr ha) he)

def pull : Equiv.Perm (Place F B) :=
  Equiv.ofBijective (image F B hB g) (injective F B hB g).bijective_of_finite

theorem deg_pull (p : Place F B) : deg F B (pull F B hB g p) = deg F B p :=
  (Classical.choose_spec (exists_image F B hB g p)).1

theorem eqn_pull (p : Place F B) : ∃ a : F, a ≠ 0 ∧
    act g.val (deg F B p) (eqn F B p) = C a * eqn F B (pull F B hB g p) :=
  (Classical.choose_spec (exists_image F B hB g p)).2

open Communication Sampling in
theorem atom (p q : Place F B) :
    mean (uniform (Orbit.GL F)) (fun g => flag (pull F B hB g p = q)) ≤
    (B:ℝ)/Fintype.card F := by
  by_cases h : deg F B q = deg F B p
  · let A := form (deg F B p) (eqn F B p)
    let T := form (deg F B p) (eqn F B q)
    have e : chart T = eqn F B q := chart_form _ ((small F B q).trans_eq h)
    have hn : T ≠ 0 := by
      intro hz
      simp [hz,chart] at e
      exact (mon F B q).ne_zero e.symm
    calc
      _ ≤ mean (uniform (Orbit.GL F)) (fun g => flag (Orbit.Hit A T g)) := by
        apply mean_mono
        intro j
        apply flag_mono
        intro hj
        obtain ⟨c,hc,he⟩ := eqn_pull F B hB j p
        rw [hj,← e] at he
        exact ⟨c,hc,he⟩
      _ ≤ (deg F B p:ℝ)/Fintype.card F := Orbit.bound A T (positive F B p) hn
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cheap F B hB p) (by positivity)
  · have he (j : Orbit.GL F) : pull F B hB j p ≠ q := by
      intro e
      exact h (e ▸ deg_pull F B hB j p)
    simp only [flag,he,if_false,mean_const]
    positivity

end
end OneWay.PlaceMap

end
section
/- OneWay.UniformOutput -/

namespace OneWay.UniformOutput
open Polynomial Identity PrefixDivisor Finset Communication
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {d e t : ℕ}

def coprime (D K : Polynomial F) (t m : ℕ) :=
  IsCoprime D K ∧ (D.natDegree < t → K ≠ 0 ∧ K.natDegree = m)

theorem cancel (D K Y : Polynomial F) (ht : t ≤ e) (he : e ≤ d)
    (hD : D ≠ 0) (hh : D.natDegree ≤ t)
    (hc : coprime D K t (d-e)) (hy : Y.natDegree ≤ e)
    (hk : Divides t D d (K*Y)) : Divides t D e Y := by
  obtain ⟨U,hu,eq⟩ := hk
  obtain ⟨W,hw⟩ := hc.1.dvd_of_dvd_mul_left (show D ∣ K*Y from ⟨U,eq⟩)
  refine ⟨W,?_,hw⟩
  by_cases hz : W = 0
  · simp [hz]
  have hdeg : Y.natDegree = D.natDegree+W.natDegree := by rw [hw,natDegree_mul hD hz]
  by_cases h : D.natDegree = t
  · omega
  obtain ⟨hkn,hkd⟩ := hc.2 (lt_of_le_of_ne hh h)
  have hyn : Y ≠ 0 := hw.symm ▸ mul_ne_zero hD hz
  have aux : (K*Y).natDegree ≤ D.natDegree+U.natDegree := by
    rw [eq]; exact natDegree_mul_le
  rw [natDegree_mul hkn hyn] at aux
  omega

abbrev Source (F : Type) (d e t : ℕ) := Form F (d-t) × Form F e
variable (I D K : Polynomial F)

def poly (w : Source F d e t) := I + D * chart w.1 + K * chart w.2

def split (d e t : ℕ) (w : Source F d e t) : Form F d × Form F (e-t) :=
  (Substitution.form d (poly I D K w), fun i => (chart w.2).coeff (D.natDegree+i.val))

variable (ht : t ≤ e) (he : e ≤ d) (hI : I.natDegree ≤ d) (hD : D ≠ 0)
    (hh : D.natDegree ≤ t) (hK : K.natDegree ≤ d-e) (hc : coprime D K t (d-e))

include ht he hI hh hK in
theorem chart_split (w : Source F d e t) : chart (split I D K d e t w).1 = poly I D K w := by
  apply Substitution.chart_form (poly I D K w)
  unfold poly
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le hI
    have := natDegree_mul_le (p := D) (q := chart w.1)
    have := chart_degree w.1
    omega
  · have := natDegree_mul_le (p := K) (q := chart w.2)
    have := chart_degree w.2
    omega

include ht he hI hD hh hK hc in
theorem injective : Function.Injective (split I D K d e t) := by
  intro x y h
  have hfst := congrArg Prod.fst h
  have hmid := congrArg Prod.snd h
  have eq := congrArg chart hfst
  rw [chart_split _ _ _ ht he hI hh hK, chart_split _ _ _ ht he hI hh hK] at eq
  let Y := chart x.2 - chart y.2
  have hy : Y.natDegree ≤ e := (natDegree_sub_le _ _).trans
    (max_le (chart_degree _) (chart_degree _))
  have hk : Divides t D d (K*Y) := by
    refine ⟨chart y.1 - chart x.1, (natDegree_sub_le _ _).trans
      (max_le (chart_degree _) (chart_degree _)),?_⟩
    unfold Y
    unfold poly at eq
    linear_combination eq
  obtain ⟨W,hw,eW⟩ := cancel D K Y ht he hD hh hc hy hk
  have hn : Y = 0 := by
    by_contra hn
    have hw' : W ≠ 0 := by rintro rfl; simp [eW] at hn
    have hdeg : Y.natDegree = D.natDegree+W.natDegree := by rw [eW,natDegree_mul hD hw']
    have ec := congrFun hmid ⟨W.natDegree,by omega⟩
    have hz : Y.coeff Y.natDegree = 0 := by
      rw [hdeg]
      change (chart x.2-chart y.2).coeff _ = 0
      rw [coeff_sub,sub_eq_zero]
      exact ec
    exact hn (leadingCoeff_eq_zero.mp hz)
  have hsnd : x.2 = y.2 := chart_injective (sub_eq_zero.mp hn)
  refine Prod.ext (chart_injective ?_) hsnd
  unfold poly at eq
  rw [hsnd] at eq
  exact mul_left_cancel₀ hD (add_left_cancel (add_right_cancel eq))

variable [Fintype F]

include ht he hI hD hh hK hc in
theorem bijective : Function.Bijective (split I D K d e t) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective I D K ht he hI hD hh hK hc,?_⟩
  simp only [Source,Form,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  congr 1
  omega

end
end OneWay.UniformOutput

end
section
/- OneWay.PrefixPruning -/

namespace OneWay.PrefixPruning
open Digits PrefixSystem Communication Sampling Finset Prune
open scoped Classical
noncomputable section
variable {F G : Type} [Field F] [Fintype F] {n d e C : ℕ}
variable (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)

abbrev Place (n : ℕ) := Point n ⊕ Point n

def point : PairBlock n → Place n := Sum.map Prod.fst Prod.fst

def touches (P : Finset (PairBlock n)) (p : Place n) := ∃ u ∈ P, point u = p

def box (n C : ℕ) : Finset (PairBlock n) :=
  let U := (univ : Finset (Point n)) ×ˢ range (4*C)
  U.disjSum U

variable (P : G → Finset (PairBlock n))

variable [Fintype G] [Nonempty G]

lemma touch_bound (S : Finset (PairBlock n)) (β : ℝ)
    (hrare : ∀ p, mean (uniform G) (fun h => flag (touches (P h) p)) ≤ β) :
    mean (uniform G) (fun h => flag (∃ u ∈ S, touches (P h) (point u))) ≤ S.card * β := by
  calc
    _ ≤ mean (uniform G) (fun h => ∑ u ∈ S, flag (touches (P h) (point u))) := by
      apply mean_mono
      intro h
      by_cases hh : ∃ u ∈ S, touches (P h) (point u)
      · obtain ⟨u,hu,hh'⟩ := hh
        exact (flag_mono (fun _ => hh')).trans (single_le_sum
          (f := fun v => flag (touches (P h) (point v))) (fun _ _ => flag_nn _) hu)
      · rw [flag,if_neg hh]
        exact sum_nonneg (fun _ _ => flag_nn _)
    _ = ∑ u ∈ S, mean (uniform G) (fun h => flag (touches (P h) (point u))) := by
      simp only [mean,mul_sum]
      exact sum_comm
    _ ≤ ∑ _u ∈ S, β := sum_le_sum fun u _ => hrare (point u)
    _ = _ := by simp

end
end OneWay.PrefixPruning

end
section
/- OneWay.SeedBias -/

namespace OneWay.SeedBias
open Finset Identity Communication FiberTest FiberAverage
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

def fraction (p : X → Prop) [DecidablePred p] := (Fintype.card {x // p x} : ℝ)/Fintype.card X

omit [Nonempty X] in
theorem restrict (p : X → Prop) [DecidablePred p] (u : X → ℝ) :
    U (fun x => if p x then u x else 0) = fraction p * U (fun x : {x // p x} => u x) := by
  unfold fraction
  rw [div_eq_inv_mul,mul_assoc,mass_U,U,← sum_filter]
  congr 1
  exact sum_subtype _ (fun _ => by simp) _

theorem discard (p : X → Prop) [DecidablePred p] (u : X → ℝ) (hu : ∀ x, u x ≤ 1)
    (δ ε : ℝ) (hd : 0 ≤ δ) (bad : mean (uniform X) (fun x => Sampling.flag (¬ p x)) ≤ ε)
    (good : U (fun x : {x // p x} => u x) ≤ δ) : U u ≤ δ + ε := by
  have hf : fraction p ≤ 1 := (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    (by exact_mod_cast Fintype.card_subtype_le p)
  have h0 : 0 ≤ fraction p := by unfold fraction; positivity
  have h := mono (show ∀ x, u x ≤ (if p x then u x else 0) + Sampling.flag (¬ p x) by
    intro x; by_cases hx : p x <;> simp [hx,Sampling.flag,hu x])
  rw [add,restrict,ue (fun x => Sampling.flag _)] at h
  linarith [mul_le_mul_of_nonneg_left good h0,mul_le_mul_of_nonneg_right hf hd]

theorem average (w : Law Y) (u : X → Y → ℝ) :
    mean w (fun y => U (fun x => u x y)) = U (fun x => mean w (u x)) := by
  simp only [ue]
  exact mean_swap _ _ _

variable {F : Type} [Field F] [Fintype F] {a n C : ℕ}

def seeds : Orbit.GL F × {l : Form F a // l ≠ 0} ≃ Target.Seed F a where
  toFun s := ⟨(s.1.val,s.2.val),s.1.property,s.2.property⟩
  invFun s := (⟨s.val.1,s.property.1⟩,⟨s.val.2,s.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def ratio (F : Type) [Field F] [Fintype F] (a : ℕ) := fraction (fun l : Form F a => l ≠ 0)

lemma ratio_half : 1/2 ≤ ratio F a := by
  have h : 2 ≤ Fintype.card (Form F a) := Fintype.one_lt_card
  have he : Fintype.card {l : Form F a // l ≠ 0} = Fintype.card (Form F a) - 1 := by
    rw [Fintype.card_subtype_compl];simp
  unfold ratio fraction
  rw [he,Nat.cast_sub (by omega)]
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
  have : (2:ℝ) ≤ Fintype.card (Form F a) := by exact_mod_cast h
  linarith

abbrev Test (F : Type) [Field F] (a : ℕ) := Orbit.GL F → Form F a → Form F (2*a) → ℝ

def lift (t : Target.Seed F a × Form F (2*a) → Bool) : Test F a :=
  fun g l z => if h : l ≠ 0 then bit (t (seeds (g,⟨l,h⟩),z)) else 0

def value (t : Test F a) (g : Orbit.GL F) (x : Alice F a) :=
  U (fun l => t g l (plant x g.val l))

def null (t : Test F a) (g : Orbit.GL F) := U (fun l => U (t g l))

theorem scale_bias (t : Target.Seed F a × Form F (2*a) → Bool) (x : Alice F a) :
    ratio F a * Regular.bias (Target.output F a) t x =
      U (fun g => value (lift t) g x - null (lift t) g) := by
  unfold Regular.bias
  rw [← ue,product,← equiv seeds,product,← scale]
  congr 1
  funext g
  simp only [sub,const]
  unfold value null
  rw [← sub,← sub]
  let u := fun l => lift t g l (plant x g.val l) - U (lift t g l)
  have he (l) : (if l ≠ 0 then u l else 0) = u l := by
    by_cases hl : l ≠ 0
    · simp [hl]
    · have hz : lift t g l = fun _ => 0 := by funext z; simp [lift,hl]
      simp [u,hz,hl,const]
  have h := restrict (fun l : Form F a => l ≠ 0) u
  simp only [he] at h
  change _ = U u
  rw [h]
  congr 2
  funext l
  have he' : lift t g l.val = fun z => bit (t (seeds (g,l),z)) := by
    funext z; simp [lift,l.property]
  simp only [u,he']
  rfl

variable (M : Residue.Moduli F n) (b : ℕ)
variable (s : PrefixSystem.State F n (2*a) a C) (A : Finset (Alice F a))
variable (h : Peeling.Regular (PrefixSystem.system M b (2*a) a C) C A s)

end
end OneWay.SeedBias

end
section
/- OneWay.SqrtFirst -/

namespace OneWay.SqrtFirst
open Digits Finset Identity Communication Prune PrefixSystem
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}
variable (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)

def system (d e C : ℕ) : Peeling.Prefixes (X F d e) (State F n d e C) where
  fiber := PrefixSystem.set M b
  cost s := Digits.cost M b s.l.val + Digits.cost M b s.r.val
  root := ⟨⟨∅,by simp [down]⟩,⟨∅,by simp [down]⟩,0⟩
  total := by
    ext x
    simp [PrefixSystem.set,funext_iff]
  zero := by simp [Digits.cost]
  inhabited s := ⟨s.u,by simp [PrefixSystem.set]⟩

def piece (A : Finset (X F d e)) (h : Peeling.Regular (system M b d e C) C A s) :
    Law (PointSpace M b s) where
  w := weight M b s A
  nonneg x := by unfold weight; split <;> positivity
  total := by
    change mass (weight M b s A) univ = _
    have hs : A ⊆ PrefixSystem.set M b s := h.2.1
    rw [weight_sum,full,inter_eq_left.mpr hs,div_self]
    exact_mod_cast h.1.card_ne_zero

theorem dominated (A : Finset (X F d e)) (h : Peeling.Regular (system M b d e C) C A s)
    (x : PointSpace M b s) :
    (piece M b s A h).w x ≤ 2^C * (uniform (PointSpace M b s)).w x := by
  have hA : (0:ℝ) < A.card := by exact_mod_cast h.1.card_pos
  have hX : (0:ℝ) < Fintype.card (PointSpace M b s) := by exact_mod_cast Fintype.card_pos
  have hs : A ⊆ PrefixSystem.set M b s := h.2.1
  have hd := h.2.2.2.1
  change 1/(2:ℝ)^C ≤ (A ∩ PrefixSystem.set M b s).card / (PrefixSystem.set M b s).card at hd
  rw [inter_eq_left.mpr hs,← size] at hd
  change weight M b s A x ≤ 2^C * (Fintype.card (PointSpace M b s) : ℝ)⁻¹
  unfold weight
  split
  · rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hA hX).mpr
    simpa only [mul_comm] using (div_le_div_iff₀ (by positivity) hX).mp hd
  · positivity

theorem subfiber (A : Finset (X F d e)) (h : Peeling.Regular (system M b d e C) C A s)
    (U : Finset (PointSpace M b s)) (t : State F n d e C) (j : ℕ)
    (hU : U.map (emb M b s) = PrefixSystem.set M b t)
    (hj : Digits.cost M b t.l.val + Digits.cost M b t.r.val = Digits.cost M b s.l.val + Digits.cost M b s.r.val+j) :
    mass (piece M b s A h).w U ≤ 2^j * mass (uniform (PointSpace M b s)).w U := by
  have hs : A ⊆ PrefixSystem.set M b s := h.2.1
  have ht : PrefixSystem.set M b t ⊆ PrefixSystem.set M b s := by
    rw [← hU,← full]
    exact map_subset_map.mpr (subset_univ _)
  have hd := h.2.2.2.2 t j ht hj
  change ((A ∩ PrefixSystem.set M b t).card : ℝ) / (PrefixSystem.set M b t).card ≤
    2^j * (((A ∩ PrefixSystem.set M b s).card : ℝ) / (PrefixSystem.set M b s).card) at hd
  rw [inter_eq_left.mpr hs,← size M b s,← hU,card_map,← mul_div_assoc] at hd
  have hA : (0:ℝ) < A.card := by exact_mod_cast h.1.card_pos
  have hX : (0:ℝ) < Fintype.card (PointSpace M b s) := by exact_mod_cast Fintype.card_pos
  have hX' : (0:ℝ) < U.card := by
    have hh : 0 < (PrefixSystem.set M b t).card := ((system M b d e C).inhabited t).card_pos
    rw [← hU, card_map] at hh
    exact_mod_cast hh
  change mass (weight M b s A) U ≤ _
  rw [weight_sum]
  simp only [mass,uniform,sum_const,nsmul_eq_mul,← div_eq_mul_inv,← mul_div_assoc]
  apply (div_le_div_iff₀ hA hX).mpr
  simpa only [mul_right_comm] using (div_le_div_iff₀ hX' hX).mp hd

def support (A : Finset (X F d e)) := univ.filter (fun x : PointSpace M b s => emb M b s x ∈ A)

theorem support_map (A : Finset (X F d e)) (hA : A ⊆ PrefixSystem.set M b s) :
    (support M b s A).map (emb M b s) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  · intro hx
    have hh := hA hx
    rw [← full M b s] at hh
    obtain ⟨y,_,rfl⟩ := mem_map.mp hh
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem support_card (A : Finset (X F d e)) (hA : A ⊆ PrefixSystem.set M b s) :
    (support M b s A).card = A.card := by simpa only [card_map] using congrArg Finset.card (support_map M b s A hA)

theorem support_nonempty (A : Finset (X F d e)) (h : Peeling.Regular (system M b d e C) C A s) :
    (support M b s A).Nonempty := card_pos.mp ((support_card M b s A h.2.1).symm ▸ h.1.card_pos)

theorem piece_apply (A : Finset (X F d e)) (h : Peeling.Regular (system M b d e C) C A s)
    (x : PointSpace M b s) : (piece M b s A h).w x =
    if x ∈ support M b s A then ((support M b s A).card:ℝ)⁻¹ else 0 := by
  rw [support_card M b s A h.2.1]
  simp [piece,weight,support]

end
end OneWay.SqrtFirst

end
section
/- OneWay.CapDensity -/

namespace OneWay.CapDensity
open Finset Classical Digits PrefixSystem Prune Communication
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}
    (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)
    (A : Finset (X F d e)) (cut : Finset (PointSpace M b s))
    (h : Peeling.Regular (system M b d e C) C A s)

end
end OneWay.CapDensity

end
section
/- OneWay.PrefixPartner -/

namespace OneWay.PrefixPartner
open Digits PrefixSystem PrefixPruning Communication Sampling Finset Prune Overlap
open scoped Classical
noncomputable section
variable {X V B : Type} [Fintype X] {Y : B → Type} [DecidableEq B]

def Represents (read : X → (b : B) → Y b) (S : Finset B) (r : X → V) :=
  ∀ x y, r x = r y ↔ ∀ b ∈ S, read x b = read y b

variable {F G : Type} [Field F] [Fintype F] [Fintype G] [Nonempty G] {n d e C : ℕ}
variable (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)
variable (P : G → Finset (PairBlock n))

abbrev Tag := Σ g : G, (u : P g) → PairValue M b u.val

def tag (g : G) (x : PointSpace M b s) : Tag M b P :=
  ⟨g,fun u => PrefixSystem.read M b s x u.val⟩

omit [Fintype G] [Nonempty G] [Fintype F] in
lemma represents (g : G) : Represents (PrefixSystem.read M b s) (P g) (tag M b s P g) := by
  intro x y
  simp only [tag,Sigma.mk.inj_iff,heq_eq_eq,true_and,funext_iff]
  exact ⟨fun h u hu => h ⟨u,hu⟩, fun h u => h u.val u.property⟩

end
end OneWay.PrefixPartner

end
section
/- OneWay.SqrtDensity -/

namespace OneWay.SqrtDensity
open Finset Classical Digits PrefixSystem Prune Communication
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}
    (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)
    (A : Finset (X F d e)) (cut : Finset (PointSpace M b s))
    (h : Peeling.Regular (SqrtFirst.system M b d e C) C A s)

def density (x : PointSpace M b s) : ℚ :=
  if x ∈ cut then 0 else
  if emb M b s x ∈ A then (Fintype.card (PointSpace M b s) : ℚ) / A.card else 0

theorem cast (x : PointSpace M b s) :
    (density M b s A cut x : ℝ) = Fintype.card (PointSpace M b s) *
      (if x ∈ cut then 0 else (SqrtFirst.piece M b s A h).w x) := by
  unfold density SqrtFirst.piece weight
  split <;> simp_all [div_eq_mul_inv]
  split <;> simp_all

include h in
theorem bounds (x : PointSpace M b s) :
    0 ≤ density M b s A cut x ∧ density M b s A cut x ≤ 2^C := by
  constructor
  · unfold density
    split
    · exact le_rfl
    · split <;> positivity
  · have hh := SqrtFirst.dominated M b s A h x
    have hn : (0:ℝ) < Fintype.card (PointSpace M b s) := Nat.cast_pos.mpr Fintype.card_pos
    have hh' : (density M b s A cut x : ℝ) ≤ 2^C := by
      rw [cast M b s A cut h]
      split
      · simp
      · rw [mul_comm]
        exact (le_div_iff₀ hn).mp (by simpa only [uniform,div_eq_mul_inv] using hh)
    exact_mod_cast hh'

theorem sum_density (U : Finset (PointSpace M b s)) :
    (∑ x ∈ U, (density M b s A cut x : ℝ)) =
      Fintype.card (PointSpace M b s) * mass (SqrtFirst.piece M b s A h).w (U \ cut) := by
  have eq : U \ cut = U.filter (fun x => x ∉ cut) := by ext; simp
  simp only [cast M b s A cut h,← mul_sum,mass,eq,sum_filter,ite_not]

theorem transfer {Y : Type} (j : Y ↪ PointSpace M b s) (V : Finset Y)
    (U : Finset (PointSpace M b s)) (he : V.map j = U) (B r : ℝ) (hr : 0 ≤ r)
    (cap : mass (SqrtFirst.piece M b s A h).w (U \ cut) ≤ B * mass (uniform (PointSpace M b s)).w U) :
    mass (fun y => r * (density M b s A cut (j y) : ℝ)) V ≤ B * mass (fun _ => r) V := by
  have hc : U.card = V.card := by rw [← he,card_map]
  have hn : (0:ℝ) < Fintype.card (PointSpace M b s) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ y ∈ V, (density M b s A cut (j y) : ℝ)) ≤ B * V.card := by
    rw [← sum_map V j (fun x => (density M b s A cut x : ℝ)), he, sum_density M b s A cut h]
    refine (mul_le_mul_of_nonneg_left cap hn.le).trans_eq ?_
    simp only [mass,uniform,sum_const,nsmul_eq_mul,hc]
    field_simp
  unfold mass
  rw [← mul_sum,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum hr).trans_eq (by ring)

end
end OneWay.SqrtDensity

end
section
/- OneWay.PartnerMap -/

namespace OneWay.PartnerMap
open Digits PrefixSystem PrefixPruning Communication Sampling Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (R T : Finset (Block n))
abbrev Perm (n : ℕ) := Equiv.Perm (Point n)

def perm (ρ : Perm n) : Equiv.Perm (Block n) := ρ.prodCongr (Equiv.refl ℕ)
def move (ρ : Perm n) (S : Finset (Block n)) := S.map (perm ρ).toEmbedding
def partners (ρ : Perm n) : Finset (PairBlock n) :=
  (move ρ.symm T).disjSum (move ρ R)

def good (ρ : Perm n) := ∀ u ∈ R, ∀ v ∈ T, ρ u.1 ≠ v.1

variable (ρ : Perm n)

lemma good_symm (h : good R T ρ) : good T R ρ.symm := by
  intro v hv u hu he
  exact h u hu v hv ((ρ.symm_apply_eq.mp he).symm)

lemma mem_move (p : Point n) (j : ℕ) : (p,j) ∈ move ρ R ↔ (ρ.symm p,j) ∈ R := by
  unfold move
  rw [mem_map]
  constructor
  · rintro ⟨⟨q,k⟩,hk,h⟩
    change (ρ q,k) = (p,j) at h
    cases h
    simpa using hk
  · intro h
    exact ⟨_,h,by simp [perm]⟩

lemma closed_move (hR : down R) (hT : down T) (h : good R T ρ) :
    Footprints.Closed (needs T) (move ρ R) := by
  apply (closed_iff T _ hT).mpr
  constructor
  · refine disjoint_left.mpr ?_
    rintro ⟨p,j⟩ hj hk
    exact h _ ((mem_move R ρ _ _).mp hk) _ hj (ρ.apply_symm_apply p)
  · intro p j hj k hk
    rcases mem_union.mp hj with hj|hj
    · exact mem_union_left _ (hT p j hj k hk)
    · exact mem_union_right _ ((mem_move R ρ _ _).mpr
        (hR _ j ((mem_move R ρ _ _).mp hj) k hk))

theorem closed (hR : down R) (hT : down T) (h : good R T ρ) :
    Footprints.Closed (pairNeeds R T) (partners R T ρ) := by
  rintro (u|u) hu (v|v) hv
  · exact inl_mem_disjSum.mpr (closed_move T R ρ.symm hT hR
      (good_symm R T ρ h) _ (inl_mem_disjSum.mp hu) _ hv)
  · exact hv.elim
  · exact hv.elim
  · exact inr_mem_disjSum.mpr (closed_move R T ρ hR hT h _ (inr_mem_disjSum.mp hu) _ hv)

variable {G : Type} [Fintype G] [Nonempty G]

lemma union_bound {U : Type} (S : Finset U) (f : G → U → Prop) (ε : ℝ)
    (hf : ∀ u ∈ S, mean (uniform G) (fun g => flag (f g u)) ≤ ε) :
    mean (uniform G) (fun g => flag (∃ u ∈ S, f g u)) ≤ S.card * ε := by
  calc
    _ ≤ mean (uniform G) (fun g => ∑ u ∈ S, flag (f g u)) := by
      apply mean_mono
      intro g
      by_cases hh : ∃ u ∈ S, f g u
      · obtain ⟨u,hu,h⟩ := hh
        exact (flag_mono (fun _ => h)).trans (single_le_sum
          (f := fun v => flag (f g v)) (fun _ _ => flag_nn _) hu)
      · rw [flag,if_neg hh]
        exact sum_nonneg (fun _ _ => flag_nn _)
    _ = ∑ u ∈ S, mean (uniform G) (fun g => flag (f g u)) := by
      simp only [mean,mul_sum]
      exact sum_comm
    _ ≤ ∑ _u ∈ S, ε := sum_le_sum hf
    _ = _ := by simp

variable (π : G → Perm n) (ε : ℝ)

def atom := ∀ p q, mean (uniform G) (fun g => flag (π g p = q)) ≤ ε

theorem excluded (h : atom π ε) :
    mean (uniform G) (fun g => flag (¬ good R T (π g))) ≤ R.card*T.card*ε := by
  let f := fun g (z : Block n × Block n) => π g z.1.1 = z.2.1
  have hlow := union_bound (R ×ˢ T) f ε (fun u _ => h u.1.1 u.2.1)
  rw [card_product,Nat.cast_mul] at hlow
  refine (mean_mono _ (fun g => flag_mono ?_)).trans hlow
  intro hn
  unfold good at hn
  push Not at hn
  obtain ⟨u,hu,v,hv,he⟩ := hn
  exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,he⟩

theorem touch (h : atom π ε) (hε : 0 ≤ ε) (p : Place n) :
    mean (uniform G) (fun g => flag (touches (partners R T (π g)) p)) ≤
      ((R.card+T.card:ℕ):ℝ)*ε := by
  rcases p with p|p
  · have hs := union_bound T (fun g v => π g p = v.1) ε (fun v _ => h p v.1)
    refine ((mean_mono _ (fun g => flag_mono ?_)).trans hs).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left T.card R.card) hε)
    rintro ⟨(⟨q,j⟩|⟨q,j⟩),hj,he⟩
    · cases he
      exact ⟨_,(mem_move T _ _ _).mp (inl_mem_disjSum.mp hj),rfl⟩
    · cases he
  · have hs := union_bound R (fun g u => π g u.1 = p) ε (fun u _ => h u.1 p)
    refine ((mean_mono _ (fun g => flag_mono ?_)).trans hs).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right R.card T.card) hε)
    rintro ⟨(⟨q,j⟩|⟨q,j⟩),hj,he⟩
    · cases he
    · cases he
      exact ⟨_,(mem_move R _ _ _).mp (inr_mem_disjSum.mp hj),(π g).apply_symm_apply _⟩

lemma half (Q : G → Prop) (hs : mean (uniform G) (fun g => flag (¬Q g)) ≤ 1/2) :
    (Fintype.card G : ℝ) ≤ 2*Fintype.card {g // Q g} := by
  have he (g : G) : flag (¬Q g) = 1 - flag (Q g) := by
    by_cases h : Q g <;> simp [flag,h]
  simp_rw [he] at hs
  rw [mean_sub,mean_const] at hs
  have avg : mean (uniform G) (fun g => flag (Q g)) =
      (Fintype.card {g // Q g} : ℝ) / Fintype.card G := by
    rw [Fintype.card_subtype]
    simp [mean,uniform,flag,mul_ite,← sum_filter,div_eq_mul_inv]
  rw [avg] at hs
  have hp : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have := (le_div_iff₀ hp).mp (show (1:ℝ)/2 ≤ Fintype.card {g // Q g} / Fintype.card G by linarith)
  linarith

lemma conditioning (Q : G → Prop) [Nonempty {g // Q g}]
    (hs : mean (uniform G) (fun g => flag (¬Q g)) ≤ 1/2)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    mean (uniform {g // Q g}) (fun g => f g.val) ≤ 2*mean (uniform G) f := by
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hQ : (0:ℝ) < Fintype.card {g // Q g} := by exact_mod_cast Fintype.card_pos
  have inv : (Fintype.card {g // Q g} : ℝ)⁻¹ ≤ 2*(Fintype.card G : ℝ)⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hQ hG,one_mul]
    exact half Q hs
  have hm : (∑ g : {g // Q g}, f g.val) ≤ ∑ g, f g := by
    rw [← sum_subtype (univ.filter Q) (by simp) f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  simp only [mean,uniform,← mul_sum,← mul_assoc]
  exact mul_le_mul inv hm (sum_nonneg (fun g _ => hf g.val)) (by positivity)

abbrev Admissible := {g : G // good R T (π g)}
def lists (g : Admissible R T π) := partners R T (π g.val)

theorem inhabited (h : atom π ε) (hsmall : (R.card:ℝ)*T.card*ε ≤ 1/2) :
    Nonempty (Admissible R T π) := by
  apply Fintype.card_pos_iff.mp
  have hl := half (fun g => good R T (π g)) ((excluded R T π ε h).trans hsmall)
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have : (0:ℝ) < Fintype.card (Admissible R T π) := by unfold Admissible; linarith
  exact_mod_cast this

theorem rare [Nonempty (Admissible R T π)] (h : atom π ε) (hε : 0 ≤ ε)
    (hsmall : (R.card:ℝ)*T.card*ε ≤ 1/2) (p : Place n) :
    mean (uniform (Admissible R T π)) (fun g => flag (touches (lists R T π g) p)) ≤
      2*((R.card+T.card:ℕ):ℝ)*ε := by
  rw [mul_assoc]
  exact (conditioning (fun g => good R T (π g)) ((excluded R T π ε h).trans hsmall)
    (fun g => flag (touches (partners R T (π g)) p)) (fun _ => flag_nn _)).trans
    (mul_le_mul_of_nonneg_left (touch R T π ε h hε p) (by norm_num))

variable {F : Type} [Field F] [Fintype F] {d e C : ℕ}
variable (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)

end
end OneWay.PartnerMap

end
section
/- OneWay.PlaceTransport -/

namespace OneWay.PlaceTransport
open Polynomial Finset Digits Identity Substitution Points PlaceMap PrefixDivisor
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (B : ℕ)
variable (hB : 0 < B) (g : Orbit.GL F) (R : Finset (Block (N F B)))

theorem down_move {n : ℕ} (ρ : PartnerMap.Perm n) (R : Finset (Block n)) (hR : down R) :
    down (PartnerMap.move ρ R) := by
  intro p j hj k hk
  rw [PartnerMap.mem_move] at hj ⊢
  exact hR _ _ hj _ hk

omit [Fintype F] in
lemma forward (k : Mat F) {t d : ℕ} {D E Q : Polynomial F} (ht : t ≤ d)
    (hD : D.natDegree ≤ t) (a : F) (e : act k t D = C a * E)
    (h : Divides t D d Q) : Divides t E d (act k d Q) := by
  obtain ⟨W,hW,rfl⟩ := h
  refine ⟨C a * act k (d-t) W,(natDegree_C_mul_le _ _).trans (Substitution.deg _ _),?_⟩
  have he := Substitution.mul k D W hD hW
  rw [Nat.add_sub_of_le ht,e] at he
  rw [he]
  ring

omit [Fintype F] in
theorem divides_iff {t d : ℕ} {D E Q : Polynomial F} (ht : t ≤ d)
    (hD : D.natDegree ≤ t) (hE : E.natDegree ≤ t) (hQ : Q.natDegree ≤ d)
    (a : F) (ha : a ≠ 0) (e : act g.val t D = C a * E) :
    Divides t E d (act g.val d Q) ↔ Divides t D d Q := by
  refine ⟨?_, forward F g.val ht hD a e⟩
  intro h
  have he := undo g.val g.property _ hD
  rw [e,← smul_eq_C_mul,map_smul,smul_eq_C_mul] at he
  have he' : act (inv g.val) t E = C a⁻¹ * D := by
    rw [← he,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  have hh := forward F (inv g.val) ht hE a⁻¹ he' h
  rwa [undo _ g.property Q hQ] at hh

end
end OneWay.PlaceTransport

end
section
/- OneWay.Aligned -/

namespace OneWay.Aligned
open Polynomial Identity Finset Communication Sampling
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (C : ℕ) (hC : 0 < C)

def forward (g : Orbit.GL F) := (PlaceMap.pull F C hC g).symm

abbrev State (a : ℕ) := PrefixSystem.State F (Points.N F C) (2*a) a C

variable {F C} {a : ℕ} (s : State F C a)

abbrev Good := PartnerMap.Admissible s.l.val s.r.val (forward F C hC)
abbrev X := PrefixSystem.PointSpace (Points.M F C) C s
abbrev P := PartnerMap.lists s.l.val s.r.val (forward F C hC)
abbrev tag := PrefixPartner.tag (Points.M F C) C s (P hC s)

variable (g : Good hC s)

def L := s.l.val ∪ (P hC s g).toLeft

abbrev cost := Digits.cost (Points.M F C) C (L hC s g)

def actor (g : Orbit.GL F) (a : ℕ) : Form F a ≃ Form F a where
  toFun x := Substitution.form a (moved g.val x)
  invFun x := Substitution.form a (moved (Substitution.inv g.val) x)
  left_inv x := by
    simp only [← Substitution.on_chart,Substitution.chart_form _ (Substitution.deg _ _),
      Substitution.undo _ g.property _ (chart_degree _),Substitution.form_chart]
  right_inv x := by
    simp only [← Substitution.on_chart,Substitution.chart_form _ (Substitution.deg _ _),
      Substitution.redo _ g.property _ (chart_degree _),Substitution.form_chart]

omit [Fintype F] in
lemma chart_actor (g : Orbit.GL F) (x : Form F a) : chart (actor g a x) = moved g.val x :=
  Substitution.chart_form _ (moved_degree _ _)

abbrev Cell (x₀ : X s) := {x : X s // tag hC s g x = tag hC s g x₀}

variable (ht : cost hC s g ≤ a) (x₀ : X s)

end
end OneWay.Aligned

end
section
/- OneWay.Multiplier -/

namespace OneWay.Multiplier
open Polynomial Finset Identity Digits Points PrefixDivisor Communication Sampling
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (B : ℕ) {d e : ℕ}

def vanishes (L : Form F e) : Points.Place F B → Prop
  | none => L (Fin.last e) = 0
  | some i => (site F B i).val ∣ chart L

def bad (R : Finset (Block (N F B))) (L : Form F e) :=
  ∃ u ∈ R, vanishes F B L u.1

omit [Fintype F] in
lemma constant (L : Form F e) (a b : F) :
    chart (Function.update L 0 a) - chart (Function.update L 0 b) = C (a-b) := by
  unfold chart
  rw [← sum_sub_distrib,sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

lemma at_most_one (L : Form F e) (p : Points.Place F B) :
    let i := if p = none then Fin.last e else 0
    (univ.filter fun a => vanishes F B (Function.update L i a) p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have h₁ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp hb).2
  cases p with
  | none =>
    simp [vanishes] at h₁ h₂
    exact h₁.trans h₂.symm
  | some j =>
    simp [vanishes] at h₁ h₂
    by_contra he
    have hh := dvd_sub h₁ h₂
    rw [constant] at hh
    have ht := natDegree_le_of_dvd hh (C_ne_zero.mpr (sub_ne_zero.mpr he))
    rw [natDegree_C] at ht
    exact (not_le_of_gt (PlaceMap.positive F B (some j))) ht

lemma point (p : Points.Place F B) :
    mean (uniform (Form F e)) (fun L => flag (vanishes F B L p)) ≤ 1/(Fintype.card F:ℝ) := by
  let i := if p = none then Fin.last e else 0
  have h (L : Form F e) : mean (uniform F)
      (fun a => flag (vanishes F B (Function.update L i a) p)) ≤ 1/(Fintype.card F:ℝ) := by
    simp only [mean,uniform,flag,← mul_sum,sum_boole]
    rw [inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast at_most_one F B L p
  have he := mean_mono (uniform (Form F e)) h
  rw [mean_const] at he
  rw [replace_coordinate i]
  exact he

variable (R : Finset (Block (N F B)))

theorem bound : mean (uniform (Form F e)) (fun L => flag (bad F B R L)) ≤
    (R.card:ℝ)/(Fintype.card F:ℝ) := by
  have h := PartnerMap.union_bound R (fun (L : Form F e) u => vanishes F B L u.1) _
    (fun u _ => point F B (e := e) u.1)
  simpa only [mul_one_div,bad] using h

end
end OneWay.Multiplier

end
section
/- OneWay.ProductMoment -/
namespace OneWay.ProductMoment
open Finset SoS
noncomputable section
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def avg (P : FinProb Ω) (f : (ι → Ω) → ℝ) : ℝ :=
  ∑ x, (∏ i, P.μ (x i)) * f x

def op (k : ι → Ω → Ω → ℝ) (f : (ι → Ω) → ℝ) (x : ι → Ω) : ℝ :=
  ∑ y, (∏ i, k i (x i) (y i)) * f y

lemma avg_nn (P : FinProb Ω) (f : (ι → Ω) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg P f :=
  sum_nonneg (fun x _ => mul_nonneg (prod_nonneg (fun i _ => P.nonneg (x i))) (hf x))

lemma avg_mono (P : FinProb Ω) {f g : (ι → Ω) → ℝ} (h : ∀ x, f x ≤ g x) :
    avg P f ≤ avg P g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg (fun i _ => P.nonneg (x i))))

lemma avg_scale (P : FinProb Ω) (a : ℝ) (f : (ι → Ω) → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  simp only [avg,mul_left_comm,mul_sum]

variable [DecidableEq Ω]

def noise (P : FinProb Ω) (ρ : ℝ) (f : (ι → Ω) → ℝ) :=
  op (fun _ => P.kT ρ) f

def deriv (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) :=
  op (fun i => if i ∈ S then P.kL else FinProb.kId) f

def derivSq (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) (z : ι → Ω) :=
  avg P (fun y => deriv P S f (S.piecewise z y)^2)

lemma derivSq_nn (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) (z : ι → Ω) :
    0 ≤ derivSq P S f z := avg_nn _ _ (fun _ => sq_nonneg _)

lemma deriv_empty (P : FinProb Ω) (f : (ι → Ω) → ℝ) (x : ι → Ω) :
    deriv P ∅ f x = f x := by
  simp only [deriv, notMem_empty, if_false, op, FinProb.kId, Finset.prod_boole]
  rw [sum_eq_single x]
  · simp
  · intro w _ hw
    have h : ¬ ∀ i ∈ univ, x i = w i := fun h ↦ hw (funext fun i ↦ (h i (mem_univ i)).symm)
    simp only [if_neg h, zero_mul]
  · simp
theorem pure_of_eigen (P : FinProb Ω) (s : ℕ) (hs : 2 ≤ s) (level : ℕ)
    (f : (ι → Ω) → ℝ) (Γ : ℝ)
    (eig : ∀ ρ x, noise P ρ f x = ρ^level * f x)
    (cap : ∀ S z, derivSq P S f z ≤ Γ^2) :
    avg P (fun x => f x ^ (2*s)) ≤ ((16*(s:ℝ))^level * Γ)^(2*s) := by
  exact one_way_pure_level_product_moment P.μ P.nonneg P.sum_eq_one s hs level f Γ eig cap
end
end OneWay.ProductMoment
end
section
/- OneWay.LevelInduction -/

namespace OneWay.LevelInduction
open Finset LevelTransfer ProductMoment
noncomputable section
variable {X J Ω A : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω]

structure Data (X J Ω A : Type) [Fintype X] [Fintype J] [DecidableEq J] [Fintype Ω] where
  P : SoS.FinProb Ω
  w : A → X → ℝ
  f : X → ℝ
  M : A → ℝ
  valid : A → ℕ → Prop
  I : A → ℕ → Type
  fin : ∀ a d, Fintype (I a d)
  e : ∀ a d, I a d → X → ℝ
  h : ∀ a d, I a d → (J → Ω) → ℝ

attribute [instance] Data.fin
variable (T : Data X J Ω A)

def c (a : A) (d : ℕ) := coeff (T.w a) T.f (T.e a d)
def energy (a : A) (d : ℕ) := ∑ i, c T a d i ^ 2
def table (a : A) (d : ℕ) := poly (c T a d) (T.h a d)
def slice (a : A) (d : ℕ) (S : Finset J) (z y : J → Ω) :=
  deriv T.P S (table T a d) (S.piecewise z y)
def size (a : A) (d : ℕ) (S : Finset J) (z : J → Ω) :=
  avg T.P (fun y => slice T a d S z y ^ 2)

structure Rules (s : ℕ) (L : ℝ) : Prop where
  hf : ∀ x, 0 ≤ T.f x ∧ T.f x ≤ 2^(2*s)
  hw : ∀ a d, T.valid a d → ∀ x, 0 ≤ T.w a x
  hm : ∀ a d, T.valid a d → 1 ≤ T.M a ∧ dot (T.w a) T.f ≤ T.M a
  base : ∀ a, T.valid a 0 → energy T a 0 ≤ (T.M a)^2
  constant : ∀ a S z, S.Nonempty → size T a 0 S z = 0
  empty : ∀ a d z, size T a d ∅ z = energy T a d
  eigen : ∀ a d ρ x, noise T.P ρ (table T a d) x = ρ^d * table T a d x
  matching : ∀ a d, T.valid a d → ∀ t : Fin (2*s) → T.I a d,
    dot (T.w a) (fun x => ∏ j, T.e a d (t j) x) =
    avg T.P (fun y => ∏ j, T.h a d (t j) y)
  recurse : ∀ a d S z, T.valid a (d+1) → S.Nonempty →
    size T a (d+1) S z = 0 ∨
    ∃ u v S', T.valid u d ∧ T.valid v d ∧ T.M u = L*T.M a ∧ T.M v = T.M a ∧
      ∀ y, slice T a (d+1) S z y = slice T u d S' z y - slice T v d S' z y

omit [DecidableEq Ω] in
private theorem diff (P : SoS.FinProb Ω) (g h : (J → Ω) → ℝ) (L R : ℝ) (hl : 0 < L)
    (hg : avg P (fun y => g y ^ 2) ≤ (L*R)^2) (hh : avg P (fun y => h y ^ 2) ≤ R^2) :
    avg P (fun y => (g y-h y)^2) ≤ ((1+L)*R)^2 := by
  have a := avg_mono P (f := fun y => L*(g y-h y)^2)
    (g := fun y => (1+L)*(g y)^2 + L*(1+L)*(h y)^2)
    (fun y => by nlinarith only [sq_nonneg (g y + L*h y)])
  have add (u v : (J → Ω) → ℝ) : avg P (fun y => u y + v y) = avg P u + avg P v := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [add,avg_scale,avg_scale,avg_scale] at a
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [a, mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+L by linarith),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ L*(1+L) by positivity)]

theorem bound (s : ℕ) (hs : 2 ≤ s) (L B : ℝ) (hl : 1 ≤ L)
    (hB : 1+L ≤ B) (hp : 64*(s:ℝ) ≤ B) (r : Rules T s L)
    (d : ℕ) (a : A) (ok : T.valid a d) :
    energy T a d ≤ (T.M a * B^d)^2 ∧ ∀ S z, size T a d S z ≤ (T.M a * B^d)^2 := by
  have hb : 0 < B := by linarith
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  induction d generalizing a with
  | zero =>
    simp only [pow_zero,mul_one]
    refine ⟨r.base a ok,fun S z => ?_⟩
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,r.empty]; exact r.base a ok
    · rw [r.constant a S z he]; exact sq_nonneg _
  | succ d ih =>
    have hm := r.hm _ _ ok
    have hma : 0 ≤ T.M a := le_trans (by norm_num) hm.1
    have nonempty (S : Finset J) (z : J → Ω) (ne : S.Nonempty) :
        size T a (d+1) S z ≤ (T.M a * B^(d+1))^2 := by
      rcases r.recurse a d S z ok ne with he | ⟨u,v,U,hu,hv,mu,mv,rec⟩
      · rw [he]; exact sq_nonneg _
      have a1 := (ih u hu).2 U z
      have a2 := (ih v hv).2 U z
      rw [mu,mul_assoc] at a1
      rw [mv] at a2
      unfold size
      simp only [rec]
      refine (diff T.P _ _ L (T.M a * B^d) (by linarith) a1 a2).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hB (show 0 ≤ T.M a * B^d by positivity)]
    have cap (Γ : ℝ) (hΓ : T.M a * B^(d+1) ≤ Γ) (he : energy T a (d+1) ≤ Γ^2)
        (S : Finset J) (z : J → Ω) : size T a (d+1) S z ≤ Γ^2 := by
      rcases S.eq_empty_or_nonempty with he'|he'
      · rwa [he',r.empty]
      · exact (nonempty S z he').trans (pow_le_pow_left₀ (by positivity) hΓ 2)
    have scale : 4*(16*(s:ℝ))^(d+1) ≤ B^(d+1) := by
      rw [pow_succ,pow_succ]
      have hpow := pow_le_pow_left₀ (show 0 ≤ 16*(s:ℝ) by positivity)
        (show 16*(s:ℝ) ≤ B by linarith) d
      nlinarith only [mul_le_mul hpow hp (by positivity) (pow_nonneg hb.le d)]
    have main : energy T a (d+1) ≤ (T.M a * B^(d+1))^2 := by
      apply bootstrap (T.w a) T.f (T.e a (d+1)) (2*s) ⟨s,by omega⟩ (by omega)
        (r.hw _ _ ok) r.hf _ _ _ hm.1 (by positivity) scale hm.2
      intro Γ hΓ he
      rw [transfer (T.w a) (fun y => ∏ j, T.P.μ (y j)) _ (T.h a (d+1)) _ _ (r.matching _ _ ok)]
      exact pure_of_eigen T.P s hs (d+1) _ Γ (r.eigen _ _) (cap Γ hΓ he)
    exact ⟨main,cap _ le_rfl main⟩

end
end OneWay.LevelInduction

end
section
/- OneWay.ProductCharacters -/

namespace OneWay.ProductCharacters
open ProductMoment Finset SoS
noncomputable section
variable {ι Ω : Type} [Fintype ι] {Λ : ι → Type}

def char (χ : (i : ι) → Λ i → Ω → ℝ) (ξ : (i : ι) → Λ i) (x : ι → Ω) : ℝ :=
  ∏ i, χ i (ξ i) (x i)

def poly (χ : (i : ι) → Λ i → Ω → ℝ) (F : Finset ((i : ι) → Λ i))
    (c : ((i : ι) → Λ i) → ℝ) (x : ι → Ω) : ℝ :=
  ∑ ξ ∈ F, c ξ * char χ ξ x

variable [DecidableEq ι] [Fintype Ω]

lemma op_char (k : ι → Ω → Ω → ℝ) (χ : (i : ι) → Λ i → Ω → ℝ)
    (ξ : (i : ι) → Λ i) (x : ι → Ω) :
    op k (char χ ξ) x = ∏ i, ∑ a, k i (x i) a * χ i (ξ i) a := by
  rw [Fintype.prod_sum]
  simp only [op,char,prod_mul_distrib]

lemma op_poly (k : ι → Ω → Ω → ℝ) (χ : (i : ι) → Λ i → Ω → ℝ)
    (F : Finset ((i : ι) → Λ i)) (c : ((i : ι) → Λ i) → ℝ) (x : ι → Ω) :
    op k (poly χ F c) x = ∑ ξ ∈ F, c ξ * op k (char χ ξ) x := by
  simp only [op,poly,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

variable [∀ i, DecidableEq (Λ i)] (P : FinProb Ω) (χ : (i : ι) → Λ i → Ω → ℝ)
variable (orth : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)

include orth in
theorem pair (ξ η : (i : ι) → Λ i) :
    avg P (fun x => char χ ξ x * char χ η x) = if ξ = η then 1 else 0 := by
  have h := Fintype.prod_sum (fun i a => P.μ a * χ i (ξ i) a * χ i (η i) a)
  simp only [orth,prod_mul_distrib] at h
  simp only [mul_assoc] at h
  unfold avg char
  rw [← h]
  by_cases he : ξ = η
  · simp [he]
  · rw [if_neg he]
    have : ∃ i, ξ i ≠ η i := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (if_neg hi)

include orth in
theorem parseval (F : Finset ((i : ι) → Λ i)) (c : ((i : ι) → Λ i) → ℝ) :
    avg P (fun x => poly χ F c x ^ 2) = ∑ ξ ∈ F, c ξ ^ 2 := by
  have hp (ξ η : (i : ι) → Λ i) :
      (∑ x, (∏ i, P.μ (x i)) * ((c ξ * char χ ξ x) * (c η * char χ η x))) =
      c ξ * c η * (if ξ = η then 1 else 0) := by
    rw [← pair P χ orth]
    unfold avg
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [avg,poly,pow_two,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [sum_comm]
  simp only [hp,mul_ite,mul_one,mul_zero,sum_ite_eq,hξ,↓reduceIte]

variable [∀ i, Zero (Λ i)]
def supp (ξ : (i : ι) → Λ i) := univ.filter (fun i => ξ i ≠ 0)

variable [DecidableEq Ω]
variable (zero : ∀ i a, χ i 0 a = 1)
variable (orth' : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)

omit [DecidableEq ι] [Fintype ι] [∀ i, Zero (Λ i)] [∀ i, DecidableEq (Λ i)] in
lemma id_char (i : ι) (v : Λ i) (b : Ω) :
    (∑ a, FinProb.kId b a * χ i v a) = χ i v b := by
  simp [FinProb.kId,ite_mul]

omit [DecidableEq ι] [Fintype ι] in
include zero orth' in
lemma diff_char (i : ι) (v : Λ i) (b : Ω) :
    (∑ a, P.kL b a * χ i v a) = if v = 0 then 0 else χ i v b := by
  have hh := orth' i v 0
  simp only [zero,mul_one] at hh
  simp only [FinProb.kL,sub_mul,sum_sub_distrib,id_char,hh]
  by_cases h : v=0 <;> simp [h,zero]

include zero orth' in
theorem noise_char (ξ : (i : ι) → Λ i) (ρ : ℝ) (x : ι → Ω) :
    noise P ρ (char χ ξ) x = ρ^(supp ξ).card * char χ ξ x := by
  have h (i : ι) : (∑ a, P.kT ρ (x i) a * χ i (ξ i) a) =
      (if ξ i ≠ 0 then ρ else 1) * χ i (ξ i) (x i) := by
    have hh := orth' i (ξ i) 0
    simp only [zero,mul_one] at hh
    simp only [FinProb.kT,FinProb.kAvg,add_mul,mul_assoc,sum_add_distrib,
      ← mul_sum,hh,diff_char P χ zero orth']
    by_cases he : ξ i = 0 <;> simp [he,zero]
  unfold noise
  rw [op_char]
  simp only [h,prod_mul_distrib,prod_ite, prod_const, one_pow,mul_one,char,supp]

include zero orth' in
theorem deriv_char (ξ : (i : ι) → Λ i) (S : Finset ι) (x : ι → Ω) :
    deriv P S (char χ ξ) x = if S ⊆ supp ξ then char χ ξ x else 0 := by
  unfold deriv
  rw [op_char]
  by_cases h : S ⊆ supp ξ
  · rw [if_pos h]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · have he := (mem_filter.mp (h hi)).2
      simp only [if_pos hi,diff_char P χ zero orth', if_neg he]
    · simp only [if_neg hi,id_char]
  · rw [if_neg h]
    obtain ⟨i,hi,hz⟩ := not_subset.mp h
    have he : ξ i = 0 := by simpa [supp] using hz
    apply prod_eq_zero (mem_univ i)
    simp only [if_pos hi,diff_char P χ zero orth', if_pos he]

include zero orth' in
theorem noise_poly (F : Finset ((i : ι) → Λ i)) (c : ((i : ι) → Λ i) → ℝ)
    (level : ℕ) (hl : ∀ ξ ∈ F, (supp ξ).card = level) (ρ : ℝ) (x : ι → Ω) :
    noise P ρ (poly χ F c) x = ρ^level * poly χ F c x := by
  unfold noise
  rw [op_poly,poly,mul_sum]
  apply sum_congr rfl
  intro ξ hξ
  change c ξ * noise P ρ (char χ ξ) x = _
  rw [noise_char P χ zero orth',hl ξ hξ]
  ring

include zero orth' in
theorem deriv_poly (F : Finset ((i : ι) → Λ i)) (c : ((i : ι) → Λ i) → ℝ)
    (S : Finset ι) (x : ι → Ω) :
    deriv P S (poly χ F c) x = poly χ (F.filter fun ξ => S ⊆ supp ξ) c x := by
  unfold deriv
  rw [op_poly,poly,sum_filter]
  apply sum_congr rfl
  intro ξ _
  change c ξ * deriv P S (char χ ξ) x = _
  rw [deriv_char P χ zero orth',mul_ite,mul_zero]

omit [∀ i, Zero (Λ i)] in
include orth' in
theorem derivSq_empty (F : Finset ((i : ι) → Λ i)) (c : ((i : ι) → Λ i) → ℝ)
    (x : ι → Ω) :
    derivSq P ∅ (poly χ F c) x = ∑ ξ ∈ F, c ξ ^ 2 := by
  simpa [derivSq,deriv_empty] using parseval P χ orth' F c

end
end OneWay.ProductCharacters

end
section
/- OneWay.BlockBasis -/

namespace OneWay.BlockBasis
open Finset Phase
open scoped Classical
noncomputable section
variable {I S F : Type} [Field F]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : SoS.FinProb Ω where
  μ _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by simp

abbrev Coords (block : I → S) (s : S) := {i : I // block i = s}
abbrev Λ (block : I → S) (s : S) := Coords block s → F

def proj (block : I → S) (s : S) (a : I → F) : Λ (F := F) block s :=
  fun i => a i.val

variable [Fintype I] [DecidableEq S]

def blockChar (χ : Sign F) (block : I → S) (s : S) (u : Λ (F := F) block s)
    (a : I → F) : ℝ := χ.value (∑ i, u i * proj block s a i)

lemma sign_sum (χ : Sign F) (L : Finset S) (f : S → F) :
    χ.value (∑ s ∈ L, f s) = ∏ s ∈ L, χ.value (f s) := by
  induction L using Finset.induction_on with
  | empty => simp [χ.zero]
  | insert _ _ h ih => rw [sum_insert h,prod_insert h,χ.add,ih]

lemma sign_sub (χ : Sign F) (x y : F) : χ.value (x-y) = χ.value x * χ.value y := by
  have e := χ.add (x-y) y
  rw [sub_add_cancel] at e
  rw [e,mul_assoc,← pow_two,χ.square,mul_one]

lemma delta {A J : Type} [AddCommGroup A] [Fintype A] [Fintype J]
    (χ : Sign F) (p : A → J → F) (hm : ∀ x y, p (x+y) = p x + p y)
    (hs : Function.Surjective p) (u v : J → F) :
    (∑ a, (χ.value (∑ i, u i * p a i) : ℝ) * (χ.value (∑ i, v i * p a i) : ℝ)) =
      if u = v then (Fintype.card A : ℝ) else 0 := by
  let z := fun a => χ.value (∑ i, (u i-v i) * p a i)
  have hz (a : A) : χ.value (∑ i, u i*p a i) * χ.value (∑ i, v i*p a i) = z a := by
    simp only [z,sub_mul,sum_sub_distrib,sign_sub]
  simp_rw [← Rat.cast_mul,hz]
  by_cases h : u = v
  · simp [h,z,χ.zero]
  rw [if_neg h]
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by simpa [funext_iff] using h
  obtain ⟨w,hw⟩ := χ.nontrivial
  obtain ⟨b,hb⟩ := hs (Pi.single j (w / (u j-v j)))
  have e : z b = -1 := by
    unfold z
    simp only [hb,Pi.single_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hj),hw]
  have flip (a : A) : z (a+b) = -z a := by
    change χ.value _ = _
    simp only [hm,Pi.add_apply,mul_add,sum_add_distrib,χ.add]
    change z a * z b = _
    rw [e,mul_neg_one]
  have he := Equiv.sum_comp (Equiv.addRight b) z
  change (∑ a, z (a+b)) = ∑ a, z a at he
  simp only [flip,sum_neg_distrib] at he
  rw [← Rat.cast_sum,show ∑ a, z a = 0 by linarith, Rat.cast_zero]

variable [Fintype F] [DecidableEq I]

end
end OneWay.BlockBasis

end
section
/- OneWay.LevelWeights -/

namespace OneWay.LevelWeights
open Finset
noncomputable section
variable {ι Ω X : Type} {Λ : ι → Type} [∀ i, Fintype (Λ i)]
variable (χ : (i : ι) → Λ i → Ω → ℝ) (read : X → ι → Ω) (w : X → ℝ)

def kernel (i : ι) (b a : Ω) := ∑ u, χ i u b * χ i u a

def weight (R : Finset ι) (z : ι → Ω) (x : X) :=
  w x * ∏ i ∈ R, kernel χ i (z i) (read x i)

theorem extend [DecidableEq ι] (R : Finset ι) (z : ι → Ω) (x : X) (i : ι) (hi : i ∉ R) (b : Ω) :
    weight χ read w (insert i R) (Function.update z i b) x =
    weight χ read w R z x * kernel χ i b (read x i) := by
  unfold weight
  rw [prod_insert hi,Function.update_self]
  have he : (∏ j ∈ R, kernel χ j (Function.update z i b j) (read x j)) =
      ∏ j ∈ R, kernel χ j (z j) (read x j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  rw [he]
  ring
end
end OneWay.LevelWeights

end
section
/- OneWay.Slices -/

namespace OneWay.Slices
open Finset ProductCharacters Function
noncomputable section
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]

def freqs (H : Finset ι) (d : ℕ) : Finset (∀ i, Λ i) :=
  univ.filter (fun ξ => supp ξ ⊆ H ∧ (supp ξ).card = d)

def selected (H S : Finset ι) (d : ℕ) : Finset (∀ i, Λ i) :=
  (freqs H d).filter (fun ξ => S ⊆ supp ξ)

@[simp] theorem mem_selected (H S : Finset ι) (d : ℕ) (ξ : ∀ i, Λ i) :
    ξ ∈ selected H S d ↔ (supp ξ ⊆ H ∧ (supp ξ).card = d) ∧ S ⊆ supp ξ := by
  simp [selected, freqs]

omit [∀ i, Fintype (Λ i)] in
lemma supp_zero (ξ : ∀ i, Λ i) (i : ι) : supp (update ξ i 0) = (supp ξ).erase i := by
  ext j
  by_cases h : j = i <;> simp [supp, h]

omit [∀ i, Fintype (Λ i)] in
lemma supp_nonzero (ξ : ∀ i, Λ i) (i : ι) (u : Λ i) (hu : u ≠ 0) :
    supp (update ξ i u) = insert i (supp ξ) := by
  ext j
  by_cases h : j = i <;> simp [supp, h, hu]

lemma excludes (H S : Finset ι) (d : ℕ) (i : ι) (ξ : ∀ i, Λ i)
    (h : ξ ∈ selected (H.erase i) S d) : ξ i = 0 := by
  by_contra hn
  exact notMem_erase i H ((mem_selected _ _ _ _).mp h |>.1.1 (by simp [supp,hn]))

theorem reindex (H S : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ S) (hiH : i ∈ H)
    (f : (∀ i, Λ i) → ℝ) :
    (∑ ξ ∈ selected H S (d+1), f ξ) =
      ∑ ξ ∈ selected (H.erase i) (S.erase i) d, ∑ u ∈ univ.erase (0 : Λ i),
        f (update ξ i u) := by
  let E := selected (Λ := Λ) (H.erase i) (S.erase i) d
  let U := univ.erase (0 : Λ i)
  let W := selected (Λ := Λ) H S (d+1)
  let put := fun p : (∀ i, Λ i) × Λ i => update p.1 i p.2
  let rm := fun ξ : (∀ i, Λ i) => (update ξ i 0, ξ i)
  have hput (p) (hp : p ∈ E ×ˢ U) : put p ∈ W := by
    obtain ⟨hx,hu⟩ := mem_product.mp hp
    have hx' := (mem_selected _ _ _ _).mp hx
    have hn : i ∉ supp p.1 := fun h => notMem_erase i H (hx'.1.1 h)
    rw [show W = selected H S (d+1) from rfl, mem_selected,
      show supp (put p) = insert i (supp p.1) from supp_nonzero _ _ _ (ne_of_mem_erase hu)]
    refine ⟨⟨insert_subset hiH (hx'.1.1.trans (erase_subset _ _)),?_⟩,?_⟩
    · rw [card_insert_of_notMem hn, hx'.1.2]
    · rw [← insert_erase hi]
      exact insert_subset_insert i hx'.2
  have hrm (ξ) (hξ : ξ ∈ W) : rm ξ ∈ E ×ˢ U := by
    have hh := (mem_selected _ _ _ _).mp hξ
    have him := hh.2 hi
    change (update ξ i 0, ξ i) ∈ E ×ˢ U
    rw [mem_product]
    refine ⟨?_,mem_erase.mpr ⟨(mem_filter.mp him).2,mem_univ _⟩⟩
    simp only [E,mem_selected,supp_zero]
    refine ⟨⟨erase_subset_erase _ hh.1.1,?_⟩,erase_subset_erase _ hh.2⟩
    rw [card_erase_of_mem him,hh.1.2,Nat.add_sub_cancel]
  have left (p) (hp : p ∈ E ×ˢ U) : rm (put p) = p := by
    have hx := excludes _ _ _ _ _ (mem_product.mp hp).1
    simp [put,rm,← hx]
  have right (ξ) : put (rm ξ) = ξ := by simp [put,rm]
  change (∑ ξ ∈ W, f ξ) = ∑ ξ ∈ E, ∑ u ∈ U, f (put (ξ,u))
  rw [← sum_product E U (fun p => f (put p))]
  symm
  exact sum_bij' (fun p _ => put p) (fun ξ _ => rm ξ) hput hrm left
    (fun ξ _ => right ξ) (fun _ _ => rfl)

variable (χ : (i : ι) → Λ i → Ω → ℝ) (zero : ∀ i a, χ i 0 a = 1)
  (read : X → ι → Ω) (w : X → ℝ)

def coeff (ξ : ∀ i, Λ i) := ∑ t, w t * char χ ξ (read t)

def cond (i : ι) (b : Ω) (t : X) :=
  w t * ∑ u, χ i u b * χ i u (read t i)

include zero
omit [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] in
lemma update_char (ξ : ∀ i, Λ i) (i : ι) (u : Λ i) (hn : ξ i = 0)
    (x x' : ι → Ω) (he : ∀ j, j ≠ i → x j = x' j) :
    char χ (update ξ i u) x = χ i u (x i) * char χ ξ x' := by
  unfold char
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i),
    update_self, hn, zero, one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [update_of_ne (ne_of_mem_erase hj),he j (ne_of_mem_erase hj)]

lemma cond_coeff (ξ : ∀ i, Λ i) (i : ι) (b : Ω) (hn : ξ i = 0) :
    (∑ u ∈ univ.erase (0 : Λ i), coeff χ read w (update ξ i u) * χ i u b) =
      coeff χ read (cond χ read w i b) ξ - coeff χ read w ξ := by
  have hall : (∑ u, coeff χ read w (update ξ i u) * χ i u b) =
      coeff χ read (cond χ read w i b) ξ := by
    unfold coeff cond
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro u _
    rw [update_char χ zero ξ i u hn (read t) (read t) (fun _ _ => rfl)]
    ring
  rw [← hall, ← add_sum_erase univ _ (mem_univ (0 : Λ i)),
    show update ξ i 0 = ξ by rw [← hn, update_eq_self],zero,mul_one,add_sub_cancel_left]

end
end OneWay.Slices

namespace OneWay.Slices
open Finset ProductCharacters ProductMoment
noncomputable section
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Ω] [DecidableEq Ω]
    {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]
    (P : SoS.FinProb Ω) (χ : (i : ι) → Λ i → Ω → ℝ)
    (zero : ∀ i a, χ i 0 a = 1)
    (orth : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)
    (read : X → ι → Ω) (w : X → ℝ)
include zero orth

end
end OneWay.Slices

end
section
/- OneWay.LocalProducts -/

namespace OneWay.LocalProducts
open LevelTransfer ProductCharacters LevelWeights ProductMoment Finset SoS
noncomputable section
variable {ι Ω X : Type} {Y : ι → Type} [Fintype Ω] [Fintype X]

variable [Fintype ι] [DecidableEq ι] (P : FinProb Ω) (w : X → ℝ) (read : X → ι → Ω)
    (proj : (i : ι) → Ω → Y i)

lemma iid (u : ι → Ω → ℝ) :
    avg P (fun x => ∏ i, u i (x i)) = ∏ i, ∑ a, P.μ a * u i a := by
  rw [Fintype.prod_sum]
  simp only [avg,prod_mul_distrib]

variable {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]
    (χ : (i : ι) → Λ i → Ω → ℝ)
    (zero : ∀ i a, χ i 0 a = 1)
    (orth : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)
    (respects : ∀ i u a b, proj i a = proj i b → χ i u a = χ i u b)

omit [Fintype ι] [DecidableEq ι] in
include zero orth in
lemma normalized (i : ι) (b : Ω) : (∑ a, P.μ a * kernel χ i b a) = 1 := by
  have h (u : Λ i) := orth i u 0
  simp only [zero,mul_one] at h
  simp only [kernel,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (P.μ _),← mul_sum,h,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte,zero]

end
end OneWay.LocalProducts

end
section
/- OneWay.SqrtMixSlice -/

namespace OneWay.SqrtMixSlice
open Finset ProductCharacters Function Slices
noncomputable section
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]

variable (A : Finset ι → Prop) [DecidablePred A] (Q : Finset ι)

def face (H : Finset ι) (d : ℕ) : Finset (∀ i, Λ i) :=
  (Slices.freqs H d).filter (fun ξ => A (Q ∪ supp ξ))

def sel (H S : Finset ι) (d : ℕ) : Finset (∀ i, Λ i) :=
  (face A Q H d).filter (fun ξ => S ⊆ supp ξ)

lemma sel_eq (H S : Finset ι) (d : ℕ) :
    sel (Λ := Λ) A Q H S d = (Slices.selected H S d).filter (fun ξ => A (Q ∪ supp ξ)) := by
  ext ξ
  simp [sel, face, Slices.selected, and_comm, and_left_comm]

theorem reindex (H S : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ S) (hiH : i ∈ H)
    (f : (∀ i, Λ i) → ℝ) :
    (∑ ξ ∈ sel A Q H S (d+1), f ξ) =
      ∑ ξ ∈ sel A (insert i Q) (H.erase i) (S.erase i) d, ∑ u ∈ univ.erase (0 : Λ i),
        f (update ξ i u) := by
  rw [sel_eq, sel_eq, sum_filter, sum_filter, Slices.reindex H S d i hi hiH]
  refine sum_congr rfl fun ξ _ => ?_
  by_cases ha : A (insert i Q ∪ supp ξ)
  · rw [if_pos ha]
    refine sum_congr rfl fun u hu => ?_
    rw [Slices.supp_nonzero _ _ _ (ne_of_mem_erase hu), union_insert, ← insert_union, if_pos ha]
  · rw [if_neg ha]
    refine sum_eq_zero fun u hu => ?_
    rw [Slices.supp_nonzero _ _ _ (ne_of_mem_erase hu), union_insert, ← insert_union, if_neg ha]

variable (χ : (i : ι) → Λ i → Ω → ℝ) (zero : ∀ i a, χ i 0 a = 1)
  (read : X → ι → Ω) (w : X → ℝ)

def fg (H : Finset ι) (d : ℕ) := poly χ (face A Q H d) (Slices.coeff χ read w)

include zero in
theorem poly_slice (H S : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ S) (hiH : i ∈ H)
    (x x' : ι → Ω) (he : ∀ j, j ≠ i → x j = x' j) :
    poly χ (sel A Q H S (d+1)) (coeff χ read w) x =
      poly χ (sel A (insert i Q) (H.erase i) (S.erase i) d) (coeff χ read (cond χ read w i (x i))) x' -
      poly χ (sel A (insert i Q) (H.erase i) (S.erase i) d) (coeff χ read w) x' := by
  unfold poly
  rw [reindex A Q H S d i hi hiH, ← sum_sub_distrib]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [sel_eq] at hξ
  have hn := excludes H _ d i ξ (mem_filter.mp hξ).1
  rw [← sub_mul, ← cond_coeff χ zero read w ξ i _ hn, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [update_char χ zero ξ i u hn x x' he, mul_assoc]

end
end OneWay.SqrtMixSlice

namespace OneWay.SqrtMixSlice
open Finset ProductCharacters ProductMoment Slices
noncomputable section
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Ω] [DecidableEq Ω]
    {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]
    (P : SoS.FinProb Ω) (χ : (i : ι) → Λ i → Ω → ℝ)
    (zero : ∀ i a, χ i 0 a = 1)
    (orth : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)
    (read : X → ι → Ω) (w : X → ℝ)
include zero orth

variable (A : Finset ι → Prop) [DecidablePred A] (Q : Finset ι)

theorem deriv_f (H S : Finset ι) (d : ℕ) (x : ι → Ω) :
    deriv P S (fg A Q χ read w H d) x = poly χ (sel A Q H S d) (coeff χ read w) x :=
  deriv_poly P χ zero orth _ _ S x

theorem slice_eval (H S : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ S) (hiH : i ∈ H) (z y : ι → Ω) :
    deriv P S (fg A Q χ read w H (d+1)) (S.piecewise z y) =
      deriv P (S.erase i) (fg A (insert i Q) χ read (cond χ read w i (z i)) (H.erase i) d)
        ((S.erase i).piecewise z y) -
      deriv P (S.erase i) (fg A (insert i Q) χ read w (H.erase i) d) ((S.erase i).piecewise z y) := by
  simp only [deriv_f P χ zero orth]
  have e := poly_slice A Q χ zero read w H S d i hi hiH (S.piecewise z y)
    ((S.erase i).piecewise z y) (by intro j hj; simp [Finset.piecewise,hj])
  simpa only [Finset.piecewise, if_pos hi] using e

theorem deriv_zero (H S : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ S) (hiH : i ∉ H)
    (x : ι → Ω) : deriv P S (fg A Q χ read w H d) x = 0 := by
  rw [deriv_f P χ zero orth, poly]
  refine sum_eq_zero fun ξ hξ => ?_
  rw [sel_eq] at hξ
  have h := (mem_selected _ _ _ _).mp (mem_filter.mp hξ).1
  exact (hiH (h.1.1 (h.2 hi))).elim

theorem deriv_zero_level (H S : Finset ι) (hS : S.Nonempty) (x : ι → Ω) :
    deriv P S (fg A Q χ read w H 0) x = 0 := by
  rw [deriv_f P χ zero orth, poly]
  refine sum_eq_zero fun ξ hξ => ?_
  rw [sel_eq] at hξ
  have h := (mem_selected _ _ _ _).mp (mem_filter.mp hξ).1
  have := (card_pos.mpr hS).trans_le (card_le_card h.2)
  omega

theorem deriv_bad (H S : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ S)
    (mono : ∀ {a b}, a ⊆ b → A b → A a) (hiQ : ¬ A (insert i Q))
    (x : ι → Ω) : deriv P S (fg A Q χ read w H d) x = 0 := by
  rw [deriv_f P χ zero orth, poly]
  refine sum_eq_zero fun ξ hξ => ?_
  rw [sel_eq] at hξ
  have h := mem_filter.mp hξ
  exact (hiQ (mono (insert_subset (mem_union_right Q (((mem_selected _ _ _ _).mp h.1).2 hi))
    (subset_union_left ..)) h.2)).elim

end
end OneWay.SqrtMixSlice

end
section
/- OneWay.FlatFactors -/

namespace OneWay.LocalProducts
open LevelTransfer Finset SoS
noncomputable section
open scoped Classical
variable {ι Ω X : Type} {Y : ι → Type} [Fintype X] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

lemma push {B : Type} [Fintype B] [DecidableEq B] (v : X → ℝ) (f : X → B) (g : B → ℝ) :
    dot v (fun x => g (f x)) = ∑ b, (∑ x with f x = b, v x) * g b := by
  unfold dot
  rw [← sum_fiberwise univ f]
  apply sum_congr rfl
  intro b _
  rw [sum_mul]
  exact sum_congr rfl (fun x hx => by simp only [(mem_filter.mp hx).2])

theorem integrate (read : X → (i : ι) → Y i) (w : X → ℝ) (p : ι → ℝ)
    (S : Finset ι) (h : Overlap.Flat read w p S) (u : (i : ι) → Y i → ℝ) :
    dot w (fun x => ∏ i ∈ S, u i (read x i)) = ∏ i ∈ S, ∑ a, p i * u i a := by
  let r := fun (x : X) (i : S) => read x i
  let g := fun (b : (i : S) → Y i) => ∏ i : S, u i (b i)
  have he (x : X) : (∏ i ∈ S, u i (read x i)) = g (r x) := (prod_coe_sort S _).symm
  have mass (b : (i : S) → Y i) : (∑ x with r x = b, w x) = ∏ i : S, p i := by
    let a := fun i => if hi : i ∈ S then b ⟨i,hi⟩ else Classical.choice (inferInstance : Nonempty (Y i))
    have hh : (univ.filter fun x => r x = b) = Overlap.cyl read a S := by
      ext x
      simp only [mem_filter,mem_univ,true_and,Overlap.mem_cyl]
      constructor
      · intro e i hi
        simpa [a,hi,r] using congrFun e ⟨i,hi⟩
      · intro e
        funext i
        simpa [r,a,i.property] using e i i.property
    rw [hh,prod_coe_sort]
    exact h a
  simp only [he]
  rw [push w r g,← prod_coe_sort S, Fintype.prod_sum]
  simp only [mass,g,prod_mul_distrib]

variable [Fintype Ω]

end
end OneWay.LocalProducts

end
section
/- OneWay.FourierLevel -/

namespace OneWay.FourierLevel
open Finset ProductMoment ProductCharacters LevelWeights LevelInduction
noncomputable section
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [Fintype X]
    {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]
variable (P : SoS.FinProb Ω) (χ : (i : ι) → Λ i → Ω → ℝ)
  (zero : ∀ i a, χ i 0 a = 1)
  (orth : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)
  (read : X → ι → Ω) (w f : X → ℝ)

structure State (ι Ω : Type) where
  R : Finset ι
  z : ι → Ω
  H : Finset ι

def model (D : ℕ) (L : ℝ) : Data X ι Ω (State ι Ω) where
  P := P
  w a := weight χ read w a.R a.z
  f := f
  M a := L^a.R.card
  valid a d := Disjoint a.R a.H ∧ a.R.card+d ≤ D
  I a d := ↥(Slices.freqs (Λ := Λ) a.H d)
  fin _ _ := inferInstance
  e _ _ i x := char χ i.val (read x)
  h _ _ i := char χ i.val

def source (a : State ι Ω) (x : X) := weight χ read w a.R a.z x * f x

variable (D : ℕ) (L : ℝ)
local notation "T" => model P χ read w f D L
local notation "src" => source χ read w f

lemma level0 (H : Finset ι) : Slices.freqs (Λ := Λ) H 0 = {0} := by
  ext ξ
  simp only [Slices.freqs,mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
  constructor
  · intro h
    funext i
    by_contra hn
    have hi : i ∈ supp ξ := by simpa [supp] using hn
    simp [h.2] at hi
  · rintro rfl
    simp [supp]

end
end OneWay.FourierLevel

end
section
/- OneWay.BlockEnergy -/

namespace OneWay.BlockEnergy
open Finset Classical Identity Phase Mixing Energy
noncomputable section

variable {F I S : Type} [Field F] [Fintype F] [Fintype I] [Fintype S] {d e : ℕ}

def uniform (_ : Space F d e) : ℝ :=
  1 / ((size F d : ℝ) * (size F (d+e) : ℝ))

def normalized (f : Form F (d+e) → Form F d → ℚ) (A : ℚ) (x : Space F d e) : ℝ :=
  (f x.1 x.2 : ℝ) / (A : ℝ)

theorem uniform_pos (x : Space F d e) : 0 < uniform x := by
  unfold uniform size
  positivity

variable {Ω : Type} {Λ : S → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]
    [∀ i, Zero (Λ i)]
    (f : Form F (d+e) → Form F d → ℚ) (A : ℚ)
    (ψ : (I → F) → Form F (d+e) → Form F d → ℚ)
    (C : (i : S) → Λ i → Ω → ℝ) (read : Space F d e → S → Ω)
    (split : (I → F) ≃ (∀ j, Λ j))

omit [Field F] [Fintype I] [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)] in
theorem coeff_eq
    (waves : ∀ ξ x y, (ψ ξ x y : ℝ) = ProductCharacters.char C (split ξ) (read (x,y)))
    (ξ : I → F) :
    (Energy.coefficient f A ψ ξ : ℝ) =
      Slices.coeff C read (fun x => uniform x * normalized f A x) (split ξ) := by
  unfold Energy.coefficient Slices.coeff
  rw [Fintype.sum_prod_type]
  push_cast
  rw [sum_comm]
  simp only [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [waves]
  unfold uniform normalized
  ring

end
end OneWay.BlockEnergy

namespace OneWay.BlockEnergy
open Finset Classical LevelWeights LevelTransfer
noncomputable section
variable {X S Ω : Type} [Fintype X] [Fintype Ω] {Y Λ : S → Type}
    [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]
    (P : SoS.FinProb Ω) (χ : (i : S) → Λ i → Ω → ℝ)
    (w f : X → ℝ) (read : X → S → Ω) (proj : (i : S) → Ω → Y i)

end
end OneWay.BlockEnergy

namespace OneWay.BlockEnergy
open Finset Classical Identity Phase Mixing Energy
noncomputable section
variable {F I S : Type} [Field F] [Fintype F] [Fintype I] [Fintype S] {d e : ℕ}
    (block : I → S) (L : I → Space F d e →ₗ[F] F) (offset : I → F)
    (χ : Sign F) (f : Form F (d+e) → Form F d → ℚ)

def read (v : Space F d e) (_ : S) (i : I) := L i v + offset i

local notation "R" => read (S := S) L offset
local notation "P" => BlockBasis.uniform (I → F)
local notation "pr" => BlockBasis.proj (F := F) block
local notation "hχ" => BlockBasis.blockChar χ block

def blocks (v : Space F d e) (s : S) := pr s (R v s)

end
end OneWay.BlockEnergy

end
section
/- OneWay.SqrtMixLevel -/

namespace OneWay.SqrtMixLevel
open Finset ProductMoment ProductCharacters LevelWeights LevelInduction
noncomputable section
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [Fintype X]
    {Λ : ι → Type} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)] [∀ i, Zero (Λ i)]
variable (P : SoS.FinProb Ω) (χ : (i : ι) → Λ i → Ω → ℝ)
  (zero : ∀ i a, χ i 0 a = 1)
  (orth : ∀ i u v, ∑ a, P.μ a * χ i u a * χ i v a = if u = v then 1 else 0)
  (read : X → ι → Ω) (w f : X → ℝ)

structure State (ι Ω : Type) where
  Q : Finset ι
  R : Finset ι
  z : ι → Ω
  H : Finset ι

variable (A : Finset ι → Prop) [DecidablePred A]
def model (K : ℝ) : Data X ι Ω (State ι Ω) where
  P := P
  w a := weight χ read w a.R a.z
  f := f
  M _ := K
  valid a _ := Disjoint a.Q a.H ∧ a.R ⊆ a.Q ∧ A a.Q
  I a d := ↥(SqrtMixSlice.face (Λ := Λ) A a.Q a.H d)
  fin _ _ := inferInstance
  e _ _ i x := char χ i.val (read x)
  h _ _ i := char χ i.val

def source (a : State ι Ω) (x : X) := weight χ read w a.R a.z x * f x

variable (K : ℝ)
local notation "T" => model P χ read w f A K
local notation "src" => source χ read w f

omit [DecidableEq Ω] in
lemma tab (a : State ι Ω) (d : ℕ) : table T a d = SqrtMixSlice.fg A a.Q χ read (src a) a.H d := by
  funext y
  exact sum_coe_sort (SqrtMixSlice.face A a.Q a.H d) (fun ξ => Slices.coeff χ read (src a) ξ * char χ ξ y)

omit [DecidableEq Ω] in
lemma en (a : State ι Ω) (d : ℕ) :
    energy T a d = ∑ ξ ∈ SqrtMixSlice.face A a.Q a.H d, Slices.coeff χ read (src a) ξ ^ 2 :=
  sum_coe_sort (SqrtMixSlice.face A a.Q a.H d) (fun ξ => Slices.coeff χ read (src a) ξ ^ 2)

omit [Fintype Ω] [DecidableEq Ω] in
lemma level0 (a : State ι Ω) (ha : A a.Q) :
    SqrtMixSlice.face (Λ := Λ) A a.Q a.H 0 = {0} := by
  simp [SqrtMixSlice.face, FourierLevel.level0, ProductCharacters.supp, ha]

include zero orth in
theorem rules (s : ℕ) (hl : 1 ≤ K)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2^(2*s)) (hw : ∀ x, 0 ≤ w x)
    (hk : ∀ i b a, 0 ≤ kernel χ i b a)
    (mono : ∀ {a b}, a ⊆ b → A b → A a)
    (mass : ∀ R : Finset ι, A R → ∀ z, LevelTransfer.dot (weight χ read w R z) f ≤ K)
    (matching : ∀ R : Finset ι, A R → ∀ z (t : Fin (2*s) → (∀ i, Λ i)),
      (∀ j, Disjoint R (supp (t j))) → (∀ j, A (R ∪ supp (t j))) →
      LevelTransfer.dot (weight χ read w R z) (fun x => ∏ j, char χ (t j) (read x)) =
        avg P (fun y => ∏ j, char χ (t j) y)) : Rules T s 1 := by
  have nn (a : State ι Ω) (x : X) : 0 ≤ weight χ read w a.R a.z x :=
    mul_nonneg (hw x) (prod_nonneg (fun i _ => hk i _ _))
  have eh (a : State ι Ω) (d : ℕ) (S : Finset ι) (z : ι → Ω) :
      size T a d S z = derivSq P S (SqrtMixSlice.fg A a.Q χ read (src a) a.H d) z := by
    unfold size slice
    rw [tab]
    rfl
  refine ⟨hf, fun a _ _ => nn a, ?_,?_,?_,?_,?_,?_,?_⟩
  · intro a d ha
    exact ⟨hl, mass _ (mono ha.2.1 ha.2.2) _⟩
  · intro a ha
    rw [en,level0 A a ha.2.2,sum_singleton]
    simp only [Slices.coeff,char,Pi.zero_apply,zero,prod_const_one,mul_one]
    apply pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (nn a x) (hf x).1)
    exact mass _ (mono ha.2.1 ha.2.2) _
  · intro a S z hS
    rw [eh]
    simp [derivSq,avg,SqrtMixSlice.deriv_zero_level P χ zero orth read _ A a.Q _ _ hS]
  · intro a d z
    rw [eh,en]
    exact derivSq_empty P χ orth _ _ z
  · intro a d ρ x
    rw [tab]
    exact noise_poly P χ zero orth _ _ d (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2) ρ x
  · intro a d ha t
    change Fin (2*s) → ↥(SqrtMixSlice.face (Λ := Λ) A a.Q a.H d) at t
    refine matching a.R (mono ha.2.1 ha.2.2) a.z (fun j => (t j).val) ?_ ?_
    · intro j
      exact (ha.1.mono_left ha.2.1).mono_right (mem_filter.mp (mem_filter.mp (t j).property).1).2.1
    · intro j
      exact mono (union_subset_union ha.2.1 (Subset.refl _)) (mem_filter.mp (t j).property).2
  · intro a d S z ha hS
    obtain ⟨i,hi⟩ := hS
    by_cases hiH : i ∈ a.H
    · by_cases hiQ : A (insert i a.Q)
      · right
        have hq : i ∉ a.Q := fun h => disjoint_left.mp ha.1 h hiH
        have hn : i ∉ a.R := fun h => hq (ha.2.1 h)
        let u : State ι Ω := ⟨insert i a.Q,insert i a.R, Function.update a.z i (z i), a.H.erase i⟩
        let v : State ι Ω := ⟨insert i a.Q,a.R,a.z,a.H.erase i⟩
        have dis := disjoint_insert_left.mpr ⟨notMem_erase _ _,ha.1.mono_right (erase_subset i a.H)⟩
        refine ⟨u,v,S.erase i,⟨dis,insert_subset_insert _ ha.2.1,hiQ⟩,
          ⟨dis,ha.2.1.trans (subset_insert _ _),hiQ⟩,?_,rfl,?_⟩
        · change K = 1*K
          ring
        · have es : src u = Slices.cond χ read (src a) i (z i) := by
            funext x
            simp only [source,u,LevelWeights.extend χ read w _ _ _ i hn,Slices.cond,kernel]
            ring
          intro y
          unfold slice
          rw [tab,tab,tab,es]
          exact SqrtMixSlice.slice_eval P χ zero orth read (src a) A a.Q _ _ _ _ hi hiH z y
      · left
        rw [eh]
        simp [derivSq,avg,SqrtMixSlice.deriv_bad P χ zero orth read _ A a.Q _ _ _ _ hi mono hiQ]
    · left
      rw [eh]
      simp [derivSq,avg,SqrtMixSlice.deriv_zero P χ zero orth read _ A a.Q _ _ _ i hi hiH]

include zero orth in
theorem bound (s : ℕ) (hs : 2 ≤ s) (B : ℝ) (hB : 2 ≤ B) (hp : 64*(s:ℝ) ≤ B)
    (hl : 1 ≤ K) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2^(2*s)) (hw : ∀ x, 0 ≤ w x)
    (hk : ∀ i b a, 0 ≤ kernel χ i b a) (mono : ∀ {a b}, a ⊆ b → A b → A a)
    (empty : A ∅)
    (mass : ∀ R : Finset ι, A R → ∀ z, LevelTransfer.dot (weight χ read w R z) f ≤ K)
    (matching : ∀ R : Finset ι, A R → ∀ z (t : Fin (2*s) → (∀ i, Λ i)),
      (∀ j, Disjoint R (supp (t j))) → (∀ j, A (R ∪ supp (t j))) →
      LevelTransfer.dot (weight χ read w R z) (fun x => ∏ j, char χ (t j) (read x)) =
        avg P (fun y => ∏ j, char χ (t j) y)) (d : ℕ) :
    (∑ ξ ∈ SqrtMixSlice.face (Λ := Λ) A ∅ univ d,
      Slices.coeff χ read (fun x => w x*f x) ξ ^ 2) ≤ (K * B^d)^2 := by
  have ne : Nonempty Ω := by
    by_contra! he
    have := P.sum_eq_one
    simp at this
  let a : State ι Ω := ⟨∅,∅,fun _ => Classical.choice ne,univ⟩
  have rr := rules P χ zero orth read w f A K s hl hf hw hk mono mass matching
  have h := (LevelInduction.bound (model P χ read w f A K) s hs 1 B le_rfl (by linarith) hp rr d a
    (by simp [model,a,empty])).1
  rw [en] at h
  have ee : source χ read w f a = fun x => w x * f x := by
    funext x
    simp [source,weight,a]
  rw [ee] at h
  exact h

end
end OneWay.SqrtMixLevel

end
section
/- OneWay.Parameters -/

namespace OneWay.Parameters

end OneWay.Parameters

end
section
/- OneWay.ResidualMixing -/

namespace OneWay.ResidualMixing
open Classical Finset Identity Points BlockEnergy
noncomputable section

theorem flat_of_additive {X S : Type} [Fintype X] [AddCommGroup X] [DecidableEq S]
    {Y : S → Type} [∀ i, Fintype (Y i)] [∀ i, AddCommGroup (Y i)]
    (p : X → (i : S) → Y i) (T : Finset S) (add : ∀ x y, p (x+y) = p x + p y)
    (onto : ∀ a : (i : S) → Y i, ∃ x, ∀ i ∈ T, p x i = a i) :
    Overlap.Flat p (fun _ => (Nat.card X : ℝ)⁻¹) (fun i => (Nat.card (Y i) : ℝ)⁻¹) T := by
  simp only [Nat.card_eq_fintype_card]
  let q : X →+ ((i : T) → Y i) := AddMonoidHom.mk' (fun x i => p x i)
    (fun x y => funext fun i => congrFun (add x y) i.val)
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x,hx⟩ := onto (fun i => if hi : i ∈ T then a ⟨i,hi⟩ else 0)
    refine ⟨x,funext fun i => ?_⟩
    change p x i.val = a i
    simpa using hx i.val i.property
  choose s hs using hq
  let K := {x // q x = 0}
  let : Nonempty K := ⟨⟨0,map_zero q⟩⟩
  let E : X ≃ ((i : T) → Y i) × K :=
    { toFun x := (q x,⟨x - s (q x),by rw [map_sub,hs,sub_self]⟩)
      invFun y := y.2.val + s y.1
      left_inv x := sub_add_cancel _ _
      right_inv y := by
        have he : q (y.2.val + s y.1) = y.1 := by rw [map_add,y.2.property,hs,zero_add]
        exact Prod.ext he (Subtype.ext (by simp [he])) }
  exact Overlap.flat_of_split p T E (fun _ _ => rfl)

variable (F : Type) [Field F] [Fintype F] (C : ℕ)

def tag : Index F C → Label F C := Sigma.fst

variable (d e : ℕ)
local notation "rd" => blocks (tag F C) (Points.read F C d e) 0

omit [Field F] in
theorem uniform_eq : (uniform : Energy.Space F d e → ℝ) =
    fun _ => (Fintype.card (Energy.Space F d e) : ℝ)⁻¹ := by
  funext x
  simp [uniform,Mixing.size,mul_comm]

end
end OneWay.ResidualMixing

end
section
/- OneWay.Assembly -/

namespace OneWay.Assembly
open Finset Communication FiberTest FiberAverage
open scoped Classical
noncomputable section
variable {X V G : Type} [Fintype X] [Nonempty X] [Fintype V] [Fintype G] [Nonempty G]

end
end OneWay.Assembly

end
section
/- OneWay.CapTransport -/

namespace OneWay.CapTransport
open Finset Classical Digits PrefixDivisor Identity
noncomputable section
variable {F : Type} [Field F] {n d e t : ℕ}
  (M : Residue.Moduli F n) (b : ℕ) (R : Finset (Block n))

def pointD : Point n → Polynomial F
  | none => 1
  | some i => M i

theorem D_prod : D M R = ∏ u ∈ R, pointD M u.1 := by
  rw [← prod_fiberwise R Prod.fst]
  have he (p : Point n) : (∏ u ∈ R with u.1 = p, pointD M u.1) =
      pointD M p ^ lengthAt R p := by
    rw [lengthAt,← prod_const]
    exact prod_congr rfl (fun u hu => congrArg (pointD M) (mem_filter.mp hu).2)
  simp_rw [he]
  rw [Fintype.prod_option]
  simp only [pointD,one_pow,one_mul,D,powers]

variable (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
include hm hc

end
end OneWay.CapTransport

namespace OneWay.CapTransport
open Finset Classical Digits PrefixSystem PrefixPruning
noncomputable section
variable {F : Type} {n d e C : ℕ} (s : State F n d e C) (P : Finset (PairBlock n))

end
end OneWay.CapTransport

namespace OneWay.CapTransport
open Finset Classical Digits PrefixSystem PrefixPruning Prune Overlap
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}
    (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)
    (A : Finset (X F d e)) (cut : Finset (PointSpace M b s))
    (h : Peeling.Regular (system M b d e C) C A s) (P : Finset (PairBlock n))
local notation "X₀" => PointSpace M b s
local notation "rd" => PrefixSystem.read M b s

end
end OneWay.CapTransport

namespace OneWay.CapTransport
open Finset Classical Digits Points PartnerMap PlaceMap PlaceTransport Identity
noncomputable section

variable (F : Type) [Field F] [Fintype F] (C : ℕ) (hC : 0 < C)
    (g : Orbit.GL F) (R : Finset (Block (N F C))) {d : ℕ}
local notation "ρ" => PlaceMap.pull F C hC g
local notation "rot" => fun z : Form F d => Substitution.form d (moved g.val z)
local notation "m" => M F C

end
end OneWay.CapTransport

end
section
/- OneWay.SqrtDigit -/

namespace OneWay.SqrtDigit
open Polynomial Finset Identity
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (C : ℕ)

def M (i : Fin (Points.N F C)) : Polynomial F := (Points.site F C i).val

theorem monic (i : Fin (Points.N F C)) : (M F C i).Monic := (Points.site F C i).property.1

theorem coprime (i j : Fin (Points.N F C)) (hij : i ≠ j) :
    IsCoprime (M F C i) (M F C j) := by
  let u := Points.site F C i
  let v := Points.site F C j
  rcases u.property.2.1.isCoprime_or_dvd v.val with h|h
  · exact h
  · exact (hij ((Points.site F C).injective (Subtype.ext
      (eq_of_monic_of_associated u.property.1 v.property.1
        (u.property.2.1.associated_of_dvd v.property.2.1 h))))).elim

theorem width_eq (p : Points.Place F C) :
    Digits.width (M F C) 1 p = PlaceMap.deg F C p := by cases p <;> rfl

abbrev SideCoord (N : ℕ) := Σ p : Points.Place F C, Fin N × Fin (Digits.width (M F C) 1 p)
abbrev Coord (N : ℕ) := SideCoord F C N ⊕ SideCoord F C N

def sideRead (d N : ℕ) (i : SideCoord F C N) : Form F d →ₗ[F] F :=
  (LinearMap.proj i.2.2).comp (Digits.blockMap (M F C) (monic F C) 1 (i.1,i.2.1.val))

def read (d e N : ℕ) (i : Coord F C N) : Energy.Space F d e →ₗ[F] F :=
  match i with
  | .inl j => (sideRead F C (d+e) N j).comp (LinearMap.fst F _ _)
  | .inr j => (sideRead F C d N j).comp (LinearMap.snd F _ _)

variable {F C} {N : ℕ}

def SideClosed (T : Finset (SideCoord F C N)) : Prop :=
  ∀ (p : Points.Place F C) (j : Fin N) (i : Fin (Digits.width (M F C) 1 p)),
    (⟨p,j,i⟩ : SideCoord F C N) ∈ T →
    ∀ (k : Fin N), k ≤ j → ∀ l, (⟨p,k,l⟩ : SideCoord F C N) ∈ T

def Closed (T : Finset (Coord F C N)) : Prop := SideClosed T.toLeft ∧ SideClosed T.toRight

def Admits (budget : ℕ) (T : Finset (Coord F C N)) : Prop :=
  ∃ U, T ⊆ U ∧ Closed U ∧ U.card ≤ budget

theorem sideClosed_union {S T : Finset (SideCoord F C N)}
    (h : SideClosed S) (h' : SideClosed T) : SideClosed (S ∪ T) := by
  intro p j i hz k hk l
  exact (mem_union.mp hz).elim (fun e => mem_union_left _ (h p j i e k hk l))
    (fun e => mem_union_right _ (h' p j i e k hk l))

theorem closed_union {S T : Finset (Coord F C N)}
    (h : Closed S) (h' : Closed T) : Closed (S ∪ T) := by
  simpa only [Closed,Finset.toLeft_union,Finset.toRight_union] using
    And.intro (sideClosed_union h.1 h'.1) (sideClosed_union h.2 h'.2)

theorem admits_union {S T : Finset (Coord F C N)} {a b : ℕ}
    (h : Admits a S) (h' : Admits b T) : Admits (a+b) (S ∪ T) := by
  obtain ⟨U,hU,hu,ht⟩ := h
  obtain ⟨V,hV,hv,ht'⟩ := h'
  exact ⟨U ∪ V, union_subset_union hU hV,closed_union hu hv,
    (card_union_le _ _).trans (Nat.add_le_add ht ht')⟩

end
end OneWay.SqrtDigit

end
section
/- OneWay.SqrtAssembly -/

namespace OneWay.SqrtAssembly
open Finset Identity Communication FiberTest FiberAverage SeedBias
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {a n C : ℕ}
variable (M : Residue.Moduli F n) (b : ℕ)
variable (s : PrefixSystem.State F n (2*a) a C) (A : Finset (Alice F a))
variable (h : Peeling.Regular (SqrtFirst.system M b (2*a) a C) C A s)

theorem piece_mean (v : Alice F a → ℝ) :
    mean (SqrtFirst.piece M b s A h) (fun y => v (PrefixSystem.emb M b s y)) =
      (A.card:ℝ)⁻¹ * ∑ x ∈ A, v x := by
  unfold mean SqrtFirst.piece PrefixSystem.weight
  simp only [ite_mul,zero_mul]
  rw [← sum_map univ (PrefixSystem.emb M b s) (fun x => if x ∈ A then (A.card:ℝ)⁻¹*v x else 0),
    PrefixSystem.full,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show A ⊆ PrefixSystem.set M b s from h.2.1),← mul_sum]

theorem piece_bound (t : Target.Seed F a × Form F (2*a) → Bool)
    (ht : U (fun g => mean (SqrtFirst.piece M b s A h)
        (fun y => value (lift t) g (PrefixSystem.emb M b s y)) - null (lift t) g) ≤ 1/24) :
    (∑ x ∈ A, Regular.bias (Target.output F a) t x) ≤ A.card * (1/12:ℝ) := by
  let w := SqrtFirst.piece M b s A h
  let emb := PrefixSystem.emb M b s
  let v := Regular.bias (Target.output F a) t
  have he : mean w (fun y => ratio F a * v (emb y)) =
      U (fun g => mean w (fun y => value (lift t) g (emb y)) - null (lift t) g) := by
    simp only [v,scale_bias,average,mean_sub,mean_const]
  have small := he.trans_le ht
  rw [piece_mean M b s A h (fun x => ratio F a * v x),← mul_sum] at small
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h.1
  have ht' := (inv_mul_le_iff₀ ha).mp small
  have hh := ratio_half (F:=F) (a:=a)
  change (∑ x ∈ A, v x) ≤ _
  by_contra! hx
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (∑ x ∈ A, v x) by linarith)]

section
variable {X V G : Type} [Fintype X] [Nonempty X] [Fintype V] [Fintype G] [Nonempty G]

theorem kept_bound (w : Law X) (cut : Finset X) (r : X → V)
    (u : X → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (δ κ : ℝ) (hk : 0 ≤ κ)
    (tagCap : ∀ x, center r (kept w cut) (r x) ≤ 1+κ)
    (cov : ∀ x, center r (fun y => kept w cut y*u y) (r x) -
      center r (kept w cut) (r x)*center r u (r x) ≤ δ) :
    mean w u - U u ≤ δ + κ + Prune.mass w.w cut := by
  have localBound : ∀ b, (Fintype.card (Part r b):ℝ) * center r (fun y => kept w cut y*u y) b ≤
      Fintype.card (Part r b) * (center r u b + δ + κ) := by
    intro b
    rcases isEmpty_or_nonempty (Part r b) with hem|hn
    · simp
    obtain ⟨x,hx⟩ := Classical.choice hn
    have hc := cov x
    have cap := tagCap x
    rw [hx] at hc cap
    have hh := range_U _ (fun y : Part r b => hu y)
    change 0 ≤ center r u b ∧ center r u b ≤ 1 at hh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hc,mul_le_mul_of_nonneg_right cap hh.1,
      mul_le_mul_of_nonneg_left hh.2 hk]
  have bound : U (fun y => kept w cut y*u y) ≤ U u + δ + κ := by
    rw [← const (X:=X) δ,← const (X:=X) κ,← add,← add]
    unfold U
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [split r,split r (fun x => u x + δ + κ)]
    apply sum_le_sum
    intro b _
    rcases isEmpty_or_nonempty (Part r b) with hem|hn
    · simp
    · simpa only [center,add,const] using localBound b
  have decomp : mean w u ≤ U (fun y => kept w cut y*u y) + Prune.mass w.w cut := by
    simp only [kept,mul_assoc,scale,mass_U]
    have he : Prune.mass w.w cut = ∑ y, if y ∈ cut then w.w y else 0 := by simp [Prune.mass]
    unfold mean
    rw [he,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases h : x∈cut
    · simp only [h,if_true,zero_mul,zero_add]
      simpa using mul_le_mul_of_nonneg_left (hu x).2 (w.nonneg x)
    · simp [h]
  linarith

theorem combine (good : G → Prop) [DecidablePred good] [Nonempty {g // good g}]
    (w : Law X) (test : G → X → ℝ) (null : G → ℝ)
    (ht : ∀ g x, 0 ≤ test g x ∧ test g x ≤ 1) (hn : ∀ g, 0 ≤ null g)
    (cut : {g // good g} → Finset X) (r : {g // good g} → X → V)
    (bad : mean (uniform G) (fun g => Sampling.flag (¬ good g)) ≤ 1/256)
    (loss : U (fun g => Prune.mass w.w (cut g)) ≤ 1/128)
    (ref : ∀ g : {g // good g}, U (test g) - null g ≤ 1/256)
    (cap : ∀ g x, center (r g) (kept w (cut g)) (r g x) ≤ 1+1/128)
    (cov : ∀ g x, center (r g) (fun y => kept w (cut g) y * test g y) (r g x) -
      center (r g) (kept w (cut g)) (r g x) * center (r g) (test g) (r g x) ≤ 1/128) :
    U (fun g => mean w (test g) - null g) ≤ 1/24 := by
  have hb (g : G) : mean w (test g) - null g ≤ 1 := by
    have h := (mean_mono w fun x => (ht g x).2).trans_eq (mean_const w 1)
    linarith [hn g]
  have h (g : {g // good g}) :
      mean w (test g) - null g ≤ (5/256:ℝ) + Prune.mass w.w (cut g) := by
    have h := kept_bound w (cut g) (r g) (test g) (ht g) (1/128) (1/128) (by norm_num) (cap g) (cov g)
    linarith [ref g]
  have hh := mono h
  rw [add,const] at hh
  have hh' := SeedBias.discard good _ hb (7/256) _ (by norm_num) bad (by linarith : U (fun g : {g // good g} => mean w (test g) - null g) ≤ 7/256)
  linarith
end

end
end OneWay.SqrtAssembly

end
section
/- OneWay.AlignedCap -/

namespace OneWay.AlignedCap
open Classical Finset Aligned Identity CapTransport
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C a : ℕ}
    (hC : 0 < C) (s : State F C a) (g : Good hC s) (x₀ : X s)
local notation "M" => Points.M F C
local notation "t" => cost hC s g
local notation "W" => Energy.Space F (a-t) a
local notation "rd" => PrefixSystem.read M C s
local notation "P₀" => P hC s g
variable (E : Energy.Space F (a-cost hC s g) a ≃ Cell hC s g x₀)

def embed : W ↪ X s where
  toFun z := (E z).val
  inj' := by intro x y h; exact E.injective (Subtype.ext h)

def relabel : Points.Label F C → Points.Label F C :=
  Sum.map id (forward F C hC g.val)

local notation "j" => embed hC s g x₀ E
local notation "ρ" => relabel hC s g

variable (A : Finset (PrefixSystem.X F (2*a) a)) (cut : Finset (X s))
    (h : Peeling.Regular (PrefixSystem.system (Points.M F C) C (2*a) a C) C A s)

variable (ht : cost hC s g ≤ a)

end
end OneWay.AlignedCap

end
section
/- OneWay.SqrtDigitFlat -/

namespace OneWay.SqrtDigit
open Finset Digits Identity
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C N : ℕ}

theorem sideClosed_empty : SideClosed (∅ : Finset (SideCoord F C N)) := by simp [SideClosed]

def digitOf (u : SideCoord F C N) : Block (Points.N F C) := (u.1,u.2.1.val)
def blocks (T : Finset (SideCoord F C N)) := T.image digitOf

theorem down_blocks {T : Finset (SideCoord F C N)} (h : SideClosed T) : down (blocks T) := by
  intro p j hj k hk
  obtain ⟨⟨q,t,i⟩,hs,eq⟩ := mem_image.mp hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  let z : Fin N := ⟨k,hk.trans t.isLt⟩
  exact mem_image.mpr ⟨⟨q,z,i⟩,h q t i hs z hk.le i,rfl⟩

theorem cost_blocks {T : Finset (SideCoord F C N)} (h : SideClosed T) :
    cost (M F C) 1 (blocks T) = T.card := by
  unfold cost
  conv_rhs => rw [card_eq_sum_card_fiberwise (fun x (hx : x ∈ T) => mem_image_of_mem digitOf hx)]
  apply sum_congr rfl
  rintro b hb
  obtain ⟨⟨p,t,i⟩,hi,rfl⟩ := mem_image.mp hb
  let f : (k : ℕ) → k < width (M F C) 1 p → SideCoord F C N :=
    fun k hk => ⟨p,t,⟨k,hk⟩⟩
  symm
  apply card_eq_of_bijective f
  · rintro ⟨q,l,v⟩ hw
    obtain ⟨_,eq⟩ := mem_filter.mp hw
    obtain ⟨rfl,hl⟩ := Prod.mk.inj eq
    obtain rfl := Fin.ext hl
    exact ⟨v.val,v.isLt,rfl⟩
  · intro j hj
    exact mem_filter.mpr ⟨h p t i hi t le_rfl ⟨j,hj⟩,rfl⟩
  · intro i j hi hj he
    exact congrArg (fun u : SideCoord F C N => u.2.2.val) he

theorem depth_lt {T : Finset (SideCoord F C N)} {b} (hb : b ∈ blocks T) : b.2 < N := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  exact u.2.1.isLt

theorem realize_side (d : ℕ) {T : Finset (SideCoord F C N)} (h : SideClosed T)
    (ht : T.card ≤ d+1) (a : SideCoord F C N → F) :
    ∃ x : Form F d, ∀ i ∈ T, sideRead F C d N i x = a i := by
  have hc := (cost_blocks h).le.trans ht
  have onto := (bijective (M F C) 1 (blocks T) (down_blocks h) (monic F C) (coprime F C) hc).2
  let a' : Data (M F C) 1 (blocks T) := fun i k => a ⟨i.val.1,⟨i.val.2,depth_lt i.property⟩,k⟩
  obtain ⟨x,hx⟩ := onto (a',0)
  refine ⟨x,fun i hi => ?_⟩
  exact congrFun (congrFun (congrArg Prod.fst hx) ⟨digitOf i,mem_image_of_mem digitOf hi⟩) i.2.2

theorem realize (d e : ℕ) {T : Finset (Coord F C N)} (h : Admits (d+1) T)
    (a : Coord F C N → F) : ∃ w, ∀ i ∈ T, read F C d e N i w = a i := by
  obtain ⟨U,inc,hU,size⟩ := h
  obtain ⟨x,hx⟩ := realize_side (d+e) hU.1 ((card_toLeft_le.trans size).trans (by omega)) (a ∘ Sum.inl)
  obtain ⟨y,hy⟩ := realize_side d hU.2 (card_toRight_le.trans size) (a ∘ Sum.inr)
  refine ⟨(x,y),?_⟩
  rintro (i|i) hi
  · exact hx i (mem_toLeft.mpr (inc hi))
  · exact hy i (mem_toRight.mpr (inc hi))

theorem flat (d e : ℕ) {T : Finset (Coord F C N)} (h : Admits (d+1) T) :
    Overlap.Flat (fun w i => read F C d e N i w)
      (fun _ => (Nat.card (Energy.Space F d e) : ℝ)⁻¹) (fun _ => (Nat.card F : ℝ)⁻¹) T := by
  apply ResidualMixing.flat_of_additive _ _ _ (realize d e h)
  exact fun x y => funext fun i => map_add _ x y

end
end OneWay.SqrtDigit

end
section
/- OneWay.SqrtDigitTransport -/

namespace OneWay.SqrtDigitTransport
open Polynomial Finset Digits Identity Substitution Points PlaceMap PrefixDivisor
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (B : ℕ)
variable (hB : 0 < B) (g : Orbit.GL F) (R : Finset (Block (N F B)))

theorem down_move {n : ℕ} (ρ : PartnerMap.Perm n) (R : Finset (Block n)) (hR : down R) :
    down (PartnerMap.move ρ R) := by
  intro p j hj k hk
  rw [PartnerMap.mem_move] at hj ⊢
  exact hR _ _ hj _ hk

theorem cost_move :
    cost (SqrtDigit.M F B) 1 (PartnerMap.move (pull F B hB g) R) = cost (SqrtDigit.M F B) 1 R := by
  unfold cost PartnerMap.move
  rw [sum_map]
  exact sum_congr rfl (fun u _ => (SqrtDigit.width_eq F B _).trans ((deg_pull F B hB g u.1).trans (SqrtDigit.width_eq F B _).symm))

theorem blocks : D (SqrtDigit.M F B) R = ∏ u ∈ R, eqn F B u.1 := by
  rw [← prod_fiberwise R Prod.fst]
  have he (p : Points.Place F B) : (∏ u ∈ R with u.1 = p, eqn F B u.1) =
      eqn F B p ^ lengthAt R p := by
    unfold lengthAt
    rw [← prod_const]
    exact prod_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
  simp only [he]
  simp only [Fintype.prod_option,eqn,SqrtDigit.M,one_pow,one_mul,D,powers]

lemma D_le : (D (SqrtDigit.M F B) R).natDegree ≤ cost (SqrtDigit.M F B) 1 R := by
  have := PrefixDivisor.degree (SqrtDigit.M F B) 1 R (SqrtDigit.monic F B)
  omega

lemma modulus_le (p : Points.Place F B) : (eqn F B p).natDegree ≤ Digits.width (SqrtDigit.M F B) 1 p := by
  rw [SqrtDigit.width_eq]; exact PlaceMap.small F B p

theorem D_move : ∃ a : F, a ≠ 0 ∧
    act g.val (cost (SqrtDigit.M F B) 1 R) (D (SqrtDigit.M F B) R) =
      C a * D (SqrtDigit.M F B) (PartnerMap.move (pull F B hB g) R) := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,?_⟩
    simp only [blocks,PartnerMap.move,cost,prod_empty,map_empty,sum_empty,map_one,mul_one]
    simpa using Substitution.pow g.val (1 : Polynomial F) (d := 0) (by simp) 0
  | @insert u R hu ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hh⟩ := eqn_pull F B hB g u.1
    refine ⟨b*a,mul_ne_zero hb ha,?_⟩
    have e : D (SqrtDigit.M F B) (insert u R) = eqn F B u.1 * D (SqrtDigit.M F B) R := by
      rw [blocks,prod_insert hu,blocks]
    have e' : D (SqrtDigit.M F B) (PartnerMap.move (pull F B hB g) (insert u R)) =
        eqn F B (pull F B hB g u.1) * D (SqrtDigit.M F B) (PartnerMap.move (pull F B hB g) R) := by
      rw [blocks,blocks]
      unfold PartnerMap.move
      rw [prod_map,prod_map,prod_insert hu]
      rfl
    have hcost : cost (SqrtDigit.M F B) 1 (insert u R) = Digits.width (SqrtDigit.M F B) 1 u.1 + cost (SqrtDigit.M F B) 1 R :=
      sum_insert hu
    rw [← SqrtDigit.width_eq F B u.1] at hh
    rw [e,e',hcost,Substitution.mul _ _ _ (modulus_le F B _) (D_le F B R),he,hh,map_mul]
    ring

theorem agreement {d : ℕ} (hR : down R) (ht : cost (SqrtDigit.M F B) 1 R ≤ d) (x y : Form F d) :
    restrict (SqrtDigit.M F B) 1 (PartnerMap.move (pull F B hB g) R) (form d (moved g.val x)) =
      restrict (SqrtDigit.M F B) 1 (PartnerMap.move (pull F B hB g) R) (form d (moved g.val y)) ↔
    restrict (SqrtDigit.M F B) 1 R x = restrict (SqrtDigit.M F B) 1 R y := by
  let T := PartnerMap.move (pull F B hB g) R
  have e := cost_move F B hB g R
  have hm := SqrtDigit.monic F B
  have hc := SqrtDigit.coprime F B
  rw [PrefixDivisor.agreement _ _ _ (down_move _ _ hR) hm hc (e.le.trans ht),
      PrefixDivisor.agreement _ _ _ hR hm hc ht,e,chart_form _ (moved_degree _ _),
      chart_form _ (moved_degree _ _),← on_chart,← on_chart,← map_sub]
  obtain ⟨a,ha,he⟩ := D_move F B hB g R
  exact PlaceTransport.divides_iff F g ht (D_le F B R) ((D_le F B T).trans_eq e)
    ((natDegree_sub_le _ _).trans (max_le (chart_degree _) (chart_degree _))) a ha he

end
end OneWay.SqrtDigitTransport

end
section
/- OneWay.CellTest -/

namespace OneWay.CellTest
open Aligned Identity FiberTest FiberAverage Communication
open scoped Classical
noncomputable section

lemma pull {V W Z : Type} [Fintype W] [Fintype Z]
    (r : W → V) (b : V) (E : Z ≃ Part r b) (f : W → ℝ) :
    center r f b = U (fun z => f (E z).val) :=
  (FiberTest.equiv E (fun x => f x.val)).symm

variable {F : Type} [Field F] [Fintype F] {C a : ℕ}
    (hC : 0 < C) (s : State F C a) (g : Good hC s)
    (ht : cost hC s g ≤ a) (x₀ : X s) (t : SeedBias.Test F a)

local notation "M" => Points.M F C
variable (A : Finset (PrefixSystem.X F (2*a) a)) (cut : Finset (X s))
  (h : Peeling.Regular (PrefixSystem.system (Points.M F C) C (2*a) a C) C A s)
local notation "w₀" => PrefixSystem.piece M C s A h

end
end OneWay.CellTest

end
section
/- OneWay.SqrtDigitRank -/

namespace OneWay.SqrtDigit
open Polynomial Finset Identity Energy
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (C N : ℕ)

def segment (p : Points.Place F C) (t : ℕ) (ht : t ≤ N) : Finset (SideCoord F C N) :=
  univ.map (⟨fun u : Fin t × Fin (Digits.width (M F C) 1 p) => ⟨p,u.1.castLE ht,u.2⟩, by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have := congrArg (fun v : SideCoord F C N => v.2.1.val) h
    have := congrArg (fun v : SideCoord F C N => v.2.2.val) h
    exact Prod.ext (Fin.ext ‹i.val = i'.val›) (Fin.ext ‹j.val = j'.val›)⟩)

lemma mem_segment (p t ht) (u : SideCoord F C N) :
    u ∈ segment F C N p t ht ↔ u.1 = p ∧ u.2.1.val < t := by
  constructor
  · rintro h
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp h
    exact ⟨rfl,i.isLt⟩
  · rcases u with ⟨q,k,l⟩
    rintro ⟨rfl,hl⟩
    exact mem_map.mpr ⟨(⟨k.val,hl⟩,l), mem_univ _,rfl⟩

lemma card_segment (p t ht) :
    (segment F C N p t ht).card = t * Digits.width (M F C) 1 p := by simp [segment]

lemma closed_segment (p t ht) : SideClosed (segment F C N p t ht) := by
  intro q j i h l hl w
  obtain ⟨he,hj⟩ := (mem_segment F C N _ _ _ _).1 h
  exact (mem_segment F C N _ _ _ _).2 ⟨he,lt_of_le_of_lt hl hj⟩

lemma power_vanish (p : Fin (Points.N F C)) (t : ℕ) (ht : t ≤ N)
    {d : ℕ} (x : Form F d) (h : ∀ u ∈ segment F C N (some p) t ht,
      sideRead F C d N u x = 0) : (M F C p)^t ∣ chart x := by
  have hmon := monic F C p
  have := (Digits.congruent _ hmon t (chart x) 0).1 (by
    intro j hj
    have hz : Digits.digit (M F C p) j 0 = 0 := (Digits.digitMap _ hmon j).map_zero
    rw [hz]
    ext i
    rw [coeff_zero]
    by_cases hi : i < (M F C p).natDegree
    · let u : SideCoord F C N := ⟨some p,⟨j,hj.trans_le ht⟩,⟨i,hi⟩⟩
      exact h u ((mem_segment F C N _ _ _ _).2 ⟨rfl,hj⟩)
    · exact (degree_lt_iff_coeff_zero _ _).mp (Digits.short _ hmon _ _) _ (Nat.le_of_not_gt hi))
  simpa using this

theorem polynomial_cover (p : Polynomial F) (hp : p ≠ 0)
    (hc : p.natDegree ≤ C) (hn : p.natDegree ≤ N) :
    ∃ T : Finset (SideCoord F C N), SideClosed T ∧ T.card ≤ p.natDegree ∧
      ∀ d (x : Form F d), (∀ i ∈ T, sideRead F C d N i x = 0) → p ∣ chart x := by
  by_cases hu : IsUnit p
  · exact ⟨∅,sideClosed_empty,by simp, fun _ _ _ => hu.dvd⟩
  obtain ⟨P,hm,hir,hdiv⟩ := exists_monic_irreducible_factor p hu
  have ht := finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hir) hm hp
  let b := multiplicity P p
  have hb : 0 < b := multiplicity_pos_of_dvd hdiv
  obtain ⟨q,he,hnd⟩ := ht.exists_eq_pow_mul_and_not_dvd
  change p = P^b*q at he
  have hq : q ≠ 0 := fun hz => hp (by rw [he,hz,mul_zero])
  have hs : p.natDegree = b*P.natDegree + q.natDegree := by
    rw [he,natDegree_mul (pow_ne_zero _ hm.ne_zero) hq,natDegree_pow]
  have hP := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hir)
  have hdP : P.natDegree ≤ b*P.natDegree := Nat.le_mul_of_pos_left _ hb
  have hbn : b ≤ N := (Nat.le_mul_of_pos_right b hP).trans (by omega)
  let i := (Points.site F C).symm ⟨P,hm,hir,by omega⟩
  have hi : M F C i = P := by simp [i,M]
  let V := segment F C N (some i) b hbn
  have hV : V.card = b*P.natDegree := by rw [card_segment]; simp [Digits.width,hi]
  obtain ⟨U,hU,sz,van⟩ := polynomial_cover q hq (by omega) (by omega)
  refine ⟨V ∪ U,sideClosed_union (closed_segment F C N _ _ _) hU,
    (card_union_le _ _).trans ?_,?_⟩
  · omega
  · intro d x h
    have hh := power_vanish F C N i b hbn x (fun z hz => h z (mem_union_left U hz))
    rw [hi] at hh
    rw [he]
    exact ((hir.isCoprime_or_dvd q).resolve_right hnd).pow_left.mul_dvd hh
      (van d x (fun z hz => h z (mem_union_right V hz)))
termination_by p.natDegree
decreasing_by omega

theorem homogeneous_cover {r : ℕ} (hc : r ≤ C) (hn : r ≤ N) (D : Form F r) (hD : D ≠ 0) :
    ∃ T : Finset (SideCoord F C N), SideClosed T ∧ T.card ≤ r ∧
      ∀ d (x : Form F d), r ≤ d → (∀ i ∈ T, sideRead F C d N i x = 0) → Multiple D x := by
  have hd := chart_degree D
  obtain ⟨T,hT,size,van⟩ := polynomial_cover F C N (chart D) (chart_nonzero D hD)
    (hd.trans hc) (hd.trans hn)
  let b := r-(chart D).natDegree
  have hb : b ≤ N := (Nat.sub_le ..).trans hn
  let U := segment F C N none b hb
  have hU : U.card = b := by rw [card_segment]; simp [Digits.width]
  refine ⟨T ∪ U,sideClosed_union hT (closed_segment F C N _ _ _),
    (card_union_le _ _).trans ?_,?_⟩
  · dsimp [b] at *; omega
  · intro d x hr h
    apply multiple_of_residue D hD x hr
    refine ⟨van d x (fun i hi => h i (mem_union_left U hi)),?_⟩
    intro j hj
    let i : SideCoord F C N := ⟨none,⟨j,hj.trans_le hb⟩,⟨0,Nat.zero_lt_one⟩⟩
    have hz := h i (mem_union_right T ((mem_segment F C N _ _ _ _).2 ⟨rfl,hj⟩))
    simpa only [sideRead,LinearMap.comp_apply,LinearMap.proj_apply,Digits.blockMap,
      LinearMap.coe_mk,AddHom.coe_mk,Digits.block,i,mul_one,Fin.val_zero,add_zero] using hz

theorem covers {d e r : ℕ} (hc : r ≤ C) (hn : r ≤ N) (hr : r ≤ d)
    (D : Form F r) (hd : D ≠ 0) :
    ∃ T : Finset (Coord F C N), Closed T ∧ T.card ≤ 2*r ∧
      ∀ w, (∀ i ∈ T, read F C d e N i w = 0) → Multiple D w.1 ∧ Multiple D w.2 := by
  obtain ⟨U,hu,hs,hv⟩ := homogeneous_cover F C N hc hn D hd
  refine ⟨U.disjSum U,by simp only [Closed,toLeft_disjSum,toRight_disjSum]; exact ⟨hu,hu⟩,
    by rw [card_disjSum]; omega,?_⟩
  intro w h
  exact ⟨hv (d+e) w.1 (by omega) (fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi)),
    hv d w.2 hr (fun i hi => h (.inr i) (inr_mem_disjSum.mpr hi))⟩

theorem pullback {d e r : ℕ} (hc : r ≤ C) (hn : r ≤ N) (hr : r ≤ d)
    (χ : Phase.Sign F) (hde : d ≤ e) (p : Energy.Pair F d e) (hp : p ∈ pairs hde r) :
    ∃ ξ : Coord F C N → F, Admits (2*r) (univ.filter (fun i => ξ i ≠ 0)) ∧
      ∀ x y, localWave χ (read F C d e N) 0 ξ x y = wave χ p x y := by
  obtain ⟨D,hD,hvan⟩ := vanishes hde r hr p hp
  obtain ⟨T,closed,card,hT⟩ := covers F C N hc hn hr D hD (e := e)
  let L := fun i => if i ∈ T then read F C d e N i else 0
  have hk : (⨅ i, (L i).ker) ≤ (functional p).ker := by
    intro w hw
    have hz (i) (hi : i ∈ T) : read F C d e N i w = 0 := by
      have : w ∈ (L i).ker := (iInf_le (fun j => (L j).ker) i) hw
      simpa only [L,if_pos hi,LinearMap.mem_ker] using this
    exact hvan w (hT w hz).1 (hT w hz).2
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (mem_span_of_iInf_ker_le_ker hk)
  let ξ := fun i => if i ∈ T then c i else 0
  refine ⟨ξ,⟨T,?_,closed,card⟩,?_⟩
  · intro i hi
    by_contra hh
    exact (mem_filter.mp hi).2 (if_neg hh)
  · have eq (w) : (∑ i, ξ i * read F C d e N i w) = functional p w := by
      rw [← he,LinearMap.sum_apply]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> simp [ξ,L,hi,smul_eq_mul]
    intro x y
    simp only [localWave,Pi.zero_apply,add_zero,eq,wave,functional,LinearMap.coe_mk,
      AddHom.coe_mk,χ.add,Mixing.character]
end
end OneWay.SqrtDigit

end
section
/- OneWay.SqrtDigitTransfer -/

namespace OneWay.SqrtDigitTransfer
open Finset Polynomial Digits Identity PrefixDivisor
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {n d e : ℕ} (R U : Finset (Block n))

def shift : Block n ↪ Block n where
  toFun u := (u.1, lengthAt R u.1 + u.2)
  inj' := by
    rintro ⟨p,j⟩ ⟨q,k⟩ h
    obtain ⟨rfl,hh⟩ := Prod.mk.inj h
    simp_all

def extend := R ∪ U.map (shift R)

theorem disj (hr : down R) : Disjoint R (U.map (shift R)) := by
  apply disjoint_left.mpr
  intro b hb hv
  obtain ⟨⟨p,j⟩,_,rfl⟩ := mem_map.mp hv
  have := (mem_prefix hr p (lengthAt R p + j)).mp hb
  omega

theorem down_extend (hr : down R) (hu : down U) : down (extend R U) := by
  intro p j hj k hk
  rcases mem_union.mp hj with h|h
  · exact mem_union_left _ (hr p j h k hk)
  obtain ⟨⟨q,l⟩,hv,eq⟩ := mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  by_cases h₀ : k < lengthAt R q
  · exact mem_union_left _ ((mem_prefix hr _ _).mpr h₀)
  · have h₁ : k-lengthAt R q < l := by change k < lengthAt R q + l at hk; omega
    exact mem_union_right _ (mem_map.mpr ⟨(q,k-lengthAt R q),hu q l hv _ h₁,
      Prod.ext rfl (by change lengthAt R q + (k-lengthAt R q) = k; omega)⟩)

variable (M : Residue.Moduli F n) (b : ℕ)

theorem cost_extend (hr : down R) :
    cost M b (extend R U) = cost M b R + cost M b U := by
  unfold extend cost
  rw [sum_union (disj R U hr),sum_map]
  rfl

theorem divisor_extend (hr : down R) : D M (extend R U) = D M R * D M U := by
  simp only [CapTransport.D_prod,extend,prod_union (disj R U hr),prod_map]
  rfl

theorem affine_ext (hr : down R) (hu : down U)
    (sz : cost M b U ≤ d) (he : e = cost M b R + d)
    (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    (x y : Form F d) (X Y : Form F e)
    (diff : chart X - chart Y = D M R * (chart x - chart y)) :
    restrict M b (extend R U) X = restrict M b (extend R U) Y ↔
      restrict M b U x = restrict M b U y := by
  have E := cost_extend R U M b hr
  rw [agreement M b _ (down_extend R U hr hu) hm hc (by omega),
    agreement M b U hu hm hc sz,E,divisor_extend R U M hr,diff]
  unfold Divides
  rw [show e - (cost M b R + cost M b U) = d - cost M b U by omega]
  have hn := (PrefixDivisor.monic M R hm).ne_zero
  simp only [mul_assoc,mul_right_inj' hn]

theorem same_blocks {C N d : ℕ} [Fintype F] {T : Finset (SqrtDigit.SideCoord F C N)}
    (h : SqrtDigit.SideClosed T) (x y : Form F d) :
    restrict (SqrtDigit.M F C) 1 (SqrtDigit.blocks T) x =
    restrict (SqrtDigit.M F C) 1 (SqrtDigit.blocks T) y ↔
    ∀ i ∈ T, SqrtDigit.sideRead F C d N i x = SqrtDigit.sideRead F C d N i y := by
  constructor
  · intro he i hi
    exact congrFun (congrFun he ⟨SqrtDigit.digitOf i,mem_image_of_mem _ hi⟩) i.2.2
  · intro he
    funext ⟨u,hu⟩ j
    obtain ⟨⟨p,l,i⟩,hz,rfl⟩ := mem_image.mp hu
    exact he ⟨p,l,j⟩ (h p l i hz l le_rfl j)

end
end OneWay.SqrtDigitTransfer

end
section
/- OneWay.SqrtMixProbability -/

namespace OneWay.SqrtMixProbability
open Finset ProductMoment ProductCharacters LevelWeights LevelTransfer
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {I X : Type} [Fintype I] [Fintype X]

def scalar (χ : Phase.Sign F) (_ : I) (u a : F) : ℝ := χ.value (u*a)

omit [Fintype F] [Fintype I] in
theorem zero (χ : Phase.Sign F) (i : I) (a : F) : scalar χ i 0 a = 1 := by
  simp [scalar,χ.zero]

omit [Fintype I] in
theorem delta (χ : Phase.Sign F) (u v : F) :
    (∑ a, (χ.value (u*a):ℝ) * (χ.value (v*a):ℝ)) =
       if u=v then (Fintype.card F : ℝ) else 0 := by
  let p : F → Unit → F := fun a _ => a
  have onto : Function.Surjective p := fun z => ⟨z (),funext fun i => by cases i; rfl⟩
  have h := BlockBasis.delta χ p (fun _ _ => rfl) onto (fun _ => u) (fun _ => v)
  simpa [p,funext_iff] using h

omit [Fintype I] in
theorem orth (χ : Phase.Sign F) (i : I) (u v : F) :
    (∑ a, (BlockBasis.uniform F).μ a * scalar χ i u a * scalar χ i v a) =
      if u=v then 1 else 0 := by
  simp only [BlockBasis.uniform,scalar,mul_assoc,← mul_sum,delta]
  split <;> simp

omit [Fintype I] in
theorem kr (χ : Phase.Sign F) (i : I) (u v : F) :
    kernel (scalar χ) i u v = if u=v then (Fintype.card F : ℝ) else 0 := by
  simpa only [kernel,scalar,mul_comm] using delta χ u v

variable {C N : ℕ} (d e : ℕ)
local notation "I₀" => SqrtDigit.Coord F C N
local notation "X₀" => Energy.Space F d e
local notation "u₀" => (BlockEnergy.uniform : X₀ → ℝ)
local notation "rd" => (fun (x : X₀) (i : I₀) => SqrtDigit.read F C d e N i x)
local notation "P₀" => BlockBasis.uniform F

theorem flat {T : Finset I₀} (h : SqrtDigit.Admits (d+1) T) :
    Overlap.Flat rd u₀ (fun _ => (P₀).μ (0:F)) T := by
  simpa only [BlockBasis.uniform,Nat.card_eq_fintype_card, ResidualMixing.uniform_eq] using
    SqrtDigit.flat (F := F) d e h

theorem include_union {α : Type} [Fintype α] (t : α → Finset I₀) (b : ℕ)
    (ht : ∀ i, SqrtDigit.Admits b (t i)) :
    SqrtDigit.Admits (Fintype.card α*b) (univ.biUnion t) := by
  suffices hh : ∀ U : Finset α, SqrtDigit.Admits (U.card*b) (U.biUnion t) by simpa using hh univ
  intro U
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp,?_,by simp⟩
    simp [SqrtDigit.Closed,SqrtDigit.SideClosed]
  | insert i U hi ih =>
    simpa [biUnion_insert,hi,Nat.add_mul,Nat.add_comm b] using SqrtDigit.admits_union (ht i) ih

theorem factors_on (T : Finset I₀) (h : SqrtDigit.Admits (d+1) T)
    (u : I₀ → F → ℝ) (outside : ∀ i, i ∉ T → ∀ a, u i a = 1) :
    dot u₀ (fun x => ∏ i, u i (rd x i)) = ∏ i, ∑ a, (P₀).μ a * u i a := by
  have h₁ (x : X₀) : (∏ i, u i (rd x i)) = ∏ i ∈ T, u i (rd x i) :=
    (prod_subset (subset_univ T) (fun i _ hi => outside i hi _)).symm
  simp only [h₁]
  rw [LocalProducts.integrate rd u₀ _ T (flat d e h) u]
  apply prod_subset (subset_univ T)
  intro i _ hi
  simp [outside i hi, BlockBasis.uniform]

theorem matching (χ : Phase.Sign F) (s b : ℕ) (hb : (2*s+1)*b ≤ d+1)
    (R : Finset I₀) (hR : SqrtDigit.Admits b R) (z : I₀ → F)
    (t : Fin (2*s) → I₀ → F) (disj : ∀ j, Disjoint R (supp (t j)))
    (width : ∀ j, SqrtDigit.Admits b (R ∪ supp (t j))) :
    dot (weight (scalar χ) rd u₀ R z) (fun x => ∏ j, char (scalar χ) (t j) (rd x)) =
       avg P₀ (fun y => ∏ j, char (scalar χ) (t j) y) := by
  let L := univ.biUnion (fun j => supp (t j))
  let S := R ∪ L
  have hS : SqrtDigit.Admits (d+1) S := by
    have h := SqrtDigit.admits_union hR (include_union (fun j => supp (t j)) b (fun j => by
      obtain ⟨T,h,ht,hb⟩ := width j
      exact ⟨T,(subset_union_right).trans h,ht,hb⟩))
    obtain ⟨T,hi,cl,sz⟩ := h
    refine ⟨T,hi,cl,sz.trans ?_⟩
    simpa [Nat.add_mul,Nat.add_comm] using hb
  let u := fun i a => ∏ j, scalar χ i (t j i) a
  let v := fun i a => (if i ∈ R then kernel (scalar χ) i (z i) a else 1) * u i a
  have hp (y : I₀ → F) : (∏ j, char (scalar χ) (t j) y) = ∏ i, u i (y i) := by
    unfold char u
    rw [prod_comm]
  have hu (i : I₀) (hi : i ∉ L) (a : F) : u i a = 1 := by
    apply prod_eq_one
    intro j _
    have hj : i ∉ supp (t j) := fun e => hi (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)
    have hz : t j i = 0 := by simpa [supp] using hj
    rw [hz,zero]
  have ho (i : I₀) (hi : i ∉ S) (a : F) : v i a = 1 := by
    have h₁ : i ∉ R := fun e => hi (mem_union_left _ e)
    have h₂ : i ∉ L := fun e => hi (mem_union_right _ e)
    simp only [v,if_neg h₁,hu i h₂,mul_one]
  have hav (i : I₀) : (∑ a, (P₀).μ a * v i a) = ∑ a, (P₀).μ a * u i a := by
    by_cases hi : i ∈ R
    · have h₁ : i ∉ L := by
        intro e
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp e
        exact disjoint_left.mp (disj j) hi hj
      simp only [v,if_pos hi,hu i h₁,mul_one,LocalProducts.normalized P₀ _ (zero χ) (orth χ),(P₀).sum_eq_one]
    · simp only [v,if_neg hi,one_mul]
  simp only [hp,LocalProducts.iid]
  calc
    _ = dot u₀ (fun x => ∏ i, v i (rd x i)) := by
      unfold dot weight v
      simp only [prod_mul_distrib,prod_ite_mem,univ_inter,mul_assoc]
    _ = ∏ i, ∑ a, (P₀).μ a * v i a := factors_on d e S hS v ho
    _ = _ := by simp only [hav]

end
end OneWay.SqrtMixProbability

end
section
/- OneWay.SqrtAligned -/

namespace OneWay.SqrtAligned
open Polynomial Identity Finset Communication Sampling
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (C : ℕ) (hC : 0 < C)

def forward (g : Orbit.GL F) := (PlaceMap.pull F C hC g).symm

theorem atom : PartnerMap.atom (forward F C hC) ((C:ℝ)/Fintype.card F) := by
  intro p q
  refine (mean_mono _ (fun g => flag_mono ?_)).trans (PlaceMap.atom F C hC q p)
  exact fun h => ((PlaceMap.pull F C hC g).symm_apply_eq.mp h).symm

abbrev State (a : ℕ) := PrefixSystem.State F (Points.N F C) (2*a) a C

variable {F C} {a : ℕ} (s : State F C a)

abbrev Good := PartnerMap.Admissible s.l.val s.r.val (forward F C hC)
abbrev X := PrefixSystem.PointSpace (SqrtDigit.M F C) 1 s
abbrev P := PartnerMap.lists s.l.val s.r.val (forward F C hC)
abbrev tag := PrefixPartner.tag (SqrtDigit.M F C) 1 s (P hC s)

variable (g : Good hC s)

def L := s.l.val ∪ (P hC s g).toLeft
def R := s.r.val ∪ (P hC s g).toRight
abbrev cost := Digits.cost (SqrtDigit.M F C) 1 (L hC s g)
abbrev D := PrefixDivisor.D (SqrtDigit.M F C) (L hC s g)

theorem left_eq : L hC s g = s.l.val ∪ PartnerMap.move (PlaceMap.pull F C hC g.val) s.r.val := by
  simp [L,P,PartnerMap.lists,PartnerMap.partners,forward]

theorem right_eq : R hC s g = s.r.val ∪ PartnerMap.move (forward F C hC g.val) s.l.val := by
  simp [R,P,PartnerMap.lists,PartnerMap.partners]

theorem move_eq : PartnerMap.move (PlaceMap.pull F C hC g.val) (R hC s g) = L hC s g := by
  ext ⟨p,j⟩
  rw [right_eq,left_eq,PartnerMap.mem_move,mem_union,mem_union,
    PartnerMap.mem_move,PartnerMap.mem_move]
  simp [forward,or_comm]

theorem closed : Footprints.Closed (Digits.pairNeeds s.l.val s.r.val) (P hC s g) :=
  PartnerMap.closed _ _ _ s.l.property.1 s.r.property.1 g.property

theorem downL : Digits.down (L hC s g) := ((Digits.closed_iff _ _ s.l.property.1).mp
  (fun u hu v hv => mem_toLeft.mpr ((closed hC s g) (.inl u) (mem_toLeft.mp hu) (.inl v) hv))).2

theorem downR : Digits.down (R hC s g) := ((Digits.closed_iff _ _ s.r.property.1).mp
  (fun u hu v hv => mem_toRight.mpr ((closed hC s g) (.inr u) (mem_toRight.mp hu) (.inr v) hv))).2

theorem small (hs : Digits.cost (SqrtDigit.M F C) 1 s.l.val +
    Digits.cost (SqrtDigit.M F C) 1 s.r.val ≤ C) : cost hC s g ≤ C := by
  unfold cost
  rw [left_eq]
  refine le_trans ?_ hs
  rw [← SqrtDigitTransport.cost_move F C hC g.val s.r.val]
  unfold Digits.cost
  have he := Finset.sum_union_inter (s₁ := s.l.val) (s₂ := PartnerMap.move (PlaceMap.pull F C hC g.val) s.r.val) (f := fun u => Digits.width (SqrtDigit.M F C) 1 u.1)
  omega

open Aligned (actor chart_actor)

abbrev Cell (x₀ : X s) := {x : X s // tag hC s g x = tag hC s g x₀}

theorem same (x y : X s) :
    tag hC s g x = tag hC s g y ↔
      Digits.restrict (SqrtDigit.M F C) 1 (L hC s g) x.1.val = Digits.restrict (SqrtDigit.M F C) 1 (L hC s g) y.1.val ∧
      Digits.restrict (SqrtDigit.M F C) 1 (R hC s g) x.2.val = Digits.restrict (SqrtDigit.M F C) 1 (R hC s g) y.2.val := by
  rw [L,R,PrefixSystem.match_union,PrefixSystem.match_union,x.1.property,y.1.property,x.2.property,y.2.property]
  simp only [true_and]
  let r := PrefixSystem.read (SqrtDigit.M F C) 1 s
  let p := P hC s g
  have hx : y ∈ Overlap.cyl r (r y) p := (Overlap.mem_cyl _ _ _ _).mpr (fun _ _ => rfl)
  exact (PrefixPartner.represents _ _ _ _ _ x y).trans
    ((Overlap.mem_cyl r (r y) p x).symm.trans (PrefixSystem.match_cyl _ _ _ _ y x _ hx))

theorem costR : Digits.cost (SqrtDigit.M F C) 1 (R hC s g) = cost hC s g := by
  unfold cost
  rw [← move_eq,SqrtDigitTransport.cost_move]

variable (ht : cost hC s g ≤ a) (x₀ : X s)

include ht in
theorem aligned (x y : Form F a) :
    Digits.restrict (SqrtDigit.M F C) 1 (L hC s g) (actor g.val a x) =
        Digits.restrict (SqrtDigit.M F C) 1 (L hC s g) (actor g.val a y) ↔
    Digits.restrict (SqrtDigit.M F C) 1 (R hC s g) x =
        Digits.restrict (SqrtDigit.M F C) 1 (R hC s g) y := by
  rw [← move_eq]
  exact SqrtDigitTransport.agreement F C hC g.val _ (downR hC s g) (by rw [costR]; exact ht) x y

abbrev Left := Digits.Fiber (SqrtDigit.M F C) 1 (2*a) (L hC s g)
    (Digits.restrict (SqrtDigit.M F C) 1 (L hC s g) x₀.1.val)

abbrev Right := Digits.Fiber (SqrtDigit.M F C) 1 a (L hC s g)
    (Digits.restrict (SqrtDigit.M F C) 1 (L hC s g) (actor g.val a x₀.2.val))

def cells : Cell hC s g x₀ ≃ Left hC s g x₀ × Right hC s g x₀ := by
  let f : Cell hC s g x₀ → Left hC s g x₀ × Right hC s g x₀ := fun w =>
    (⟨w.val.1.val, ((same hC s g _ _).mp w.property).1⟩,
     ⟨actor g.val a w.val.2.val, (aligned hC s g ht _ _).mpr ((same hC s g _ _).mp w.property).2⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have hl := congrArg Subtype.val (congrArg Prod.fst h)
    have hr := congrArg Subtype.val (congrArg Prod.snd h)
    exact Subtype.ext (Prod.ext (Subtype.ext hl) (Subtype.ext ((actor g.val a).injective hr)))
  · rintro ⟨u,v⟩
    let y := (actor g.val a).symm v.val
    have he : actor g.val a y = v.val := (actor g.val a).apply_symm_apply _
    have hl := u.property
    have hr := (aligned hC s g ht y x₀.2.val).mp (by rw [he]; exact v.property)
    have hx := ((PrefixSystem.match_union _ _ _ _ _ _).mp hl).1.trans x₀.1.property
    have hy := ((PrefixSystem.match_union _ _ _ _ _ _).mp hr).1.trans x₀.2.property
    let w : X s := (⟨u.val,hx⟩,⟨y,hy⟩)
    refine ⟨⟨w,(same hC s g w x₀).mpr ⟨hl,hr⟩⟩,?_⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext he)

def resize {i j : ℕ} (h : i=j) : Form F i ≃ Form F j := by subst j; exact Equiv.refl _

omit [Fintype F] in
theorem chart_resize {i j : ℕ} (h : i=j) (z : Form F i) : chart (resize h z) = chart z := by
  cases h
  rfl

def px : Form F ((a-cost hC s g)+a) ≃ Left hC s g x₀ :=
  (resize (show (a-cost hC s g)+a = 2*a-cost hC s g by omega)).trans
    (PrefixDivisor.param _ _ _ (downL hC s g) (SqrtDigit.monic F C) (SqrtDigit.coprime F C)
      (ht.trans (by omega)) x₀.1.val)

def py : Form F (a-cost hC s g) ≃ Right hC s g x₀ :=
  PrefixDivisor.param _ _ _ (downL hC s g) (SqrtDigit.monic F C) (SqrtDigit.coprime F C)
    ht (actor g.val a x₀.2.val)

def param : Energy.Space F (a-cost hC s g) a ≃ Cell hC s g x₀ :=
  ((px hC s g ht x₀).prodCongr (py hC s g ht x₀)).trans (cells hC s g ht x₀).symm

theorem charts (w : Energy.Space F (a-cost hC s g) a) :
    let x := (param hC s g ht x₀ w).val
    chart x.1.val = chart x₀.1.val + D hC s g * chart w.1 ∧
    moved g.val.val x.2.val = moved g.val.val x₀.2.val + D hC s g * chart w.2 := by
  have hh : cells hC s g ht x₀ (param hC s g ht x₀ w) =
      (px hC s g ht x₀ w.1,py hC s g ht x₀ w.2) :=
    (cells hC s g ht x₀).apply_symm_apply _
  let x := (param hC s g ht x₀ w).val
  have hx : x.1.val = (px hC s g ht x₀ w.1).val := congrArg Subtype.val (congrArg Prod.fst hh)
  have hy : actor g.val a x.2.val = (py hC s g ht x₀ w.2).val := congrArg Subtype.val (congrArg Prod.snd hh)
  change chart x.1.val = _ ∧ moved g.val.val x.2.val = _
  constructor
  · rw [hx,px,Equiv.trans_apply,PrefixDivisor.param_chart,chart_resize]
  · rw [← chart_actor,hy,py,PrefixDivisor.param_chart,chart_actor]

end
end OneWay.SqrtAligned

end
section
/- OneWay.SqrtMultiplier -/

namespace OneWay.SqrtMultiplier
open Polynomial Finset Identity Digits Points PrefixDivisor Communication Sampling
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] (B : ℕ) {d e : ℕ}

open Multiplier (vanishes bad)
variable (R : Finset (Block (N F B)))

lemma coprime (L : Form F e) (good : ¬bad F B R L) : IsCoprime (D (SqrtDigit.M F B) R) (chart L) := by
  rw [SqrtDigitTransport.blocks]
  apply IsCoprime.prod_left
  intro u hu
  have hn : ¬vanishes F B L u.1 := fun h => good ⟨u,hu,h⟩
  rcases u with ⟨_|i,j⟩
  · exact isCoprime_one_left
  · exact ((site F B i).property.2.1.isCoprime_or_dvd (chart L)).resolve_right hn 

lemma full (L : Form F e) (good : ¬bad F B R L) :
    (D (SqrtDigit.M F B) R).natDegree = cost (SqrtDigit.M F B) 1 R ∨ ((chart L).natDegree = e ∧ chart L ≠ 0) := by
  by_cases h : lengthAt R none = 0
  · left
    simpa [h] using degree (SqrtDigit.M F B) 1 R (SqrtDigit.monic F B)
  right
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hr,he⟩ := mem_filter.mp hu
  have hc : (chart L).coeff e ≠ 0 := by
    intro hz
    apply good
    refine ⟨u,hr,?_⟩
    rw [he]
    exact (chart_coeff L (Fin.last e)).symm.trans hz
  exact ⟨le_antisymm (chart_degree L) (le_natDegree_of_ne_zero hc), by intro hz; simp [hz] at hc⟩

lemma different (p q : Points.Place F B) (h : p ≠ q) :
    IsCoprime (PlaceMap.eqn F B p) (PlaceMap.eqn F B q) := by
  cases p with
  | none => exact isCoprime_one_left
  | some i =>
    cases q with
    | none => exact isCoprime_one_right
    | some j => exact SqrtDigit.coprime F B i j (fun e => h (congrArg some e))

theorem coprime_pair (T : Finset (Block (N F B))) (L : Form F e) (good : ¬bad F B R L)
    (apart : ∀ u ∈ R, ∀ v ∈ T, u.1 ≠ v.1) :
    UniformOutput.coprime (D (SqrtDigit.M F B) R) (chart L * D (SqrtDigit.M F B) T)
      (cost (SqrtDigit.M F B) 1 R) (e + cost (SqrtDigit.M F B) 1 T) := by
  constructor
  · apply (coprime F B R L good).mul_right
    rw [SqrtDigitTransport.blocks,SqrtDigitTransport.blocks]
    exact IsCoprime.prod_left (fun u hu => IsCoprime.prod_right
      (fun v hv => different F B _ _ (apart u hu v hv)))
  intro h
  obtain ⟨hdeg,hn⟩ := (full F B R L good).resolve_left h.ne
  have hinf : lengthAt R none ≠ 0 := by
    intro he
    have := degree (SqrtDigit.M F B) 1 R (SqrtDigit.monic F B)
    rw [he,zero_mul,add_zero] at this
    exact h.ne this
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hinf)
  obtain ⟨hr,he⟩ := mem_filter.mp hu
  have hout : lengthAt T none = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun v hv e => apart u hr v hv (he.trans e.symm)
  have hf := degree (SqrtDigit.M F B) 1 T (SqrtDigit.monic F B)
  rw [hout,zero_mul,add_zero] at hf
  have hD := (PrefixDivisor.monic (SqrtDigit.M F B) T (SqrtDigit.monic F B)).ne_zero
  exact ⟨mul_ne_zero hn hD, by rw [natDegree_mul hn hD,hdeg,hf]⟩

end
end OneWay.SqrtMultiplier

end
section
/- OneWay.SqrtMixCaps -/

namespace OneWay.SqrtMixCaps
open Finset ProductMoment ProductCharacters LevelWeights LevelTransfer
open scoped Classical
noncomputable section
variable {I X F : Type} [Fintype X] [Fintype F] [Zero F]

theorem weaken (read : X → I → F) (v w : X → ℝ) (K : ℝ)
    (R T : Finset I) (hRT : R ⊆ T)
    (h : ∀ z, Prune.mass v (Overlap.cyl read z T) ≤ K * Prune.mass w (Overlap.cyl read z T))
    (z : I → F) : Prune.mass v (Overlap.cyl read z R) ≤ K * Prune.mass w (Overlap.cyl read z R) := by
  let key (x : X) (i : T) := read x i
  let ext (b : T → F) (i : I) := if h : i ∈ T then b ⟨i,h⟩ else 0
  have eq (b : T → F) : (Overlap.cyl read z R).filter (fun x => key x = b) =
      if ∀ i (hi : i ∈ R), b ⟨i,hRT hi⟩ = z i then Overlap.cyl read (ext b) T else ∅ := by
    ext x
    by_cases hb : ∀ i (hi : i ∈ R), b ⟨i,hRT hi⟩ = z i
    · simp only [if_pos hb,mem_filter,Overlap.mem_cyl]
      constructor
      · rintro ⟨_,hk⟩ i hi
        simpa [key,ext,hi] using congrFun hk ⟨i,hi⟩
      · intro hx
        refine ⟨fun i hi => ?_,funext fun i => ?_⟩
        · simpa only [ext,dif_pos (hRT hi),hb i hi] using hx i (hRT hi)
        · simpa [key,ext,i.property] using hx i i.property
    · simp only [if_neg hb,mem_filter,Overlap.mem_cyl,notMem_empty,iff_false]
      rintro ⟨hx,hk⟩
      apply hb
      intro i hi
      exact (congrFun hk ⟨i,hRT hi⟩).symm.trans (hx i hi)
  unfold Prune.mass
  rw [← sum_fiberwise (Overlap.cyl read z R) key v,← sum_fiberwise (Overlap.cyl read z R) key w,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [eq]
  split
  · exact h _
  · simp

variable {F : Type} [Field F] [Fintype F] {C N : ℕ} (d e : ℕ)
local notation "I₀" => SqrtDigit.Coord F C N
local notation "X₀" => Energy.Space F d e
local notation "u₀" => (BlockEnergy.uniform : X₀ → ℝ)
local notation "rd" => (fun (x : X₀) (i : I₀) => SqrtDigit.read F C d e N i x)
local notation "P₀" => BlockBasis.uniform F

def Capped (f : Identity.Form F (d+e) → Identity.Form F d → ℚ) :=
  ∀ T : Finset I₀, SqrtDigit.Closed T → T.card ≤ 2*C → ∀ a,
  Prune.mass (fun v : X₀ => u₀ v * (f v.1 v.2 : ℝ)) (Overlap.cyl rd a T) ≤
       2 * (3:ℝ)^T.card * Prune.mass u₀ (Overlap.cyl rd a T)

theorem mass (χ : Phase.Sign F) (f : Identity.Form F (d+e) → Identity.Form F d → ℚ)
    (caps : Capped (C := C) (N := N) d e f) (b : ℕ) (hb : b ≤ 2*C) (hd : b ≤ d+1)
    (R : Finset I₀) (hr : SqrtDigit.Admits b R) (z : I₀ → F) :
    dot (weight (SqrtMixProbability.scalar χ) rd u₀ R z) (fun v => (f v.1 v.2 : ℝ)) ≤ 2 * 3^b := by
  obtain ⟨T,inc,cl,sz⟩ := hr
  have hz := weaken rd _ _ _ R T inc (caps T cl (sz.trans hb)) z
  let q : ℝ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh (x : X₀) : weight (SqrtMixProbability.scalar χ) rd u₀ R z x =
      if x ∈ Overlap.cyl rd z R then q^R.card*u₀ x else 0 := by
    rw [weight]
    split
    · rename_i h
      have eq (i) (hi : i ∈ R) := (Overlap.mem_cyl _ _ _ _).mp h i hi
      rw [show (∏ i ∈ R, kernel (SqrtMixProbability.scalar χ) i (z i) (rd x i)) =
        ∏ _ ∈ R, q from prod_congr rfl fun i hi => by rw [SqrtMixProbability.kr,if_pos (eq i hi).symm]]
      simp [mul_comm]
    · rename_i h
      have hx : ∃ i ∈ R, rd x i ≠ z i := by simpa only [Overlap.mem_cyl,not_forall,exists_prop] using h
      obtain ⟨i,hi,ne⟩ := hx
      rw [prod_eq_zero hi (by rw [SqrtMixProbability.kr,if_neg (Ne.symm ne)]), mul_zero]
  have fl := SqrtMixProbability.flat (F := F) d e (T := R) ⟨T,inc,cl,sz.trans hd⟩ z
  change Prune.mass u₀ (Overlap.cyl rd z R) = ∏ _ ∈ R, q⁻¹ at fl
  rw [prod_const] at fl
  unfold dot
  simp only [hh,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,mul_assoc,← mul_sum]
  have hm := mul_le_mul_of_nonneg_left hz (show 0 ≤ q^R.card by positivity)
  change q^R.card * Prune.mass _ _ ≤ _
  refine hm.trans ?_
  rw [fl,inv_pow,← mul_assoc,mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hq),one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) sz) (by norm_num)

end
end OneWay.SqrtMixCaps

end
section
/- OneWay.SqrtCellTest -/

namespace OneWay.SqrtCellTest
open SqrtAligned Identity FiberTest FiberAverage Communication
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {C a : ℕ}
    (hC : 0 < C) (s : State F C a) (g : Good hC s)
    (ht : cost hC s g ≤ a) (x₀ : X s) (t : SeedBias.Test F a)

abbrev emb := PrefixSystem.emb (SqrtDigit.M F C) 1 s
def u (x : X s) := SeedBias.value t g.val (emb s x)

def test (l : Form F a) (z : Form F ((a-cost hC s g)+a)) :=
  t g.val l (Substitution.form (2*a)
    (target (emb s x₀) g.val.val l + D hC s g * chart z))

theorem test_eq (z : Energy.Space F (a-cost hC s g) a) :
    u hC s g t (param hC s g ht x₀ z).val = FiberTest.test (test hC s g x₀ t) z := by
  let x := (param hC s g ht x₀ z).val
  have hx := charts hC s g ht x₀ z
  have hh (l : Form F a) : target (emb s x) g.val.val l =
      target (emb s x₀) g.val.val l + D hC s g * chart (z.1 + Mixing.product l z.2) := by
    change chart x.1.val + chart l * moved g.val.val x.2.val =
      chart x₀.1.val + chart l * moved g.val.val x₀.2.val + D hC s g * chart _
    have h1 : chart x.1.val = _ := hx.1
    have h2 : moved g.val.val x.2.val = _ := hx.2
    have add : chart (z.1 + Mixing.product l z.2) = chart z.1 + chart (Mixing.product l z.2) :=
      map_add Digits.chartMap _ _
    rw [h1,h2,add,Mixing.product_chart]
    ring
  change U (fun l => t g.val l (plant (emb s x) g.val.val l)) = _
  unfold FiberTest.test test
  simp only [← hh]
  rfl

theorem covariance (w : Law (X s)) (cut : Finset (X s))
    (f : Form F ((a-cost hC s g)+a) → Form F (a-cost hC s g) → ℚ)
    (testgood : ∀ l z, 0 ≤ t g.val l z ∧ t g.val l z ≤ 1)
    (fagree : ∀ z, (f z.1 z.2 : ℝ) = kept w cut (param hC s g ht x₀ z).val)
    (ftv : LowRank.tv f ≤ 1/128) :
    center (tag hC s g) (fun y => kept w cut y * u hC s g t y) (tag hC s g x₀) -
      center (tag hC s g) (kept w cut) (tag hC s g x₀) *
      center (tag hC s g) (u hC s g t) (tag hC s g x₀) ≤ 1/128 := by
  have h := FiberTest.covariance f (test hC s g x₀ t) (fun l _ => testgood l _)
  have cast : (LowRank.tv f : ℝ) ≤ 1/128 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr ftv
  simp_rw [CellTest.pull _ _ (param hC s g ht x₀),← fagree,test_eq]
  exact h.trans cast

variable (A : Finset (PrefixSystem.X F (2*a) a))
    (cut : Finset (X s))

def weight (z : Energy.Space F (a-cost hC s g) a) :=
  SqrtDensity.density (SqrtDigit.M F C) 1 s A cut (param hC s g ht x₀ z).val

theorem agree (h : Peeling.Regular (SqrtFirst.system (SqrtDigit.M F C) 1 (2*a) a C) C A s) (z : Energy.Space F (a-cost hC s g) a) :
    (weight hC s g ht x₀ A cut z : ℝ) =
       kept (SqrtFirst.piece (SqrtDigit.M F C) 1 s A h) cut (param hC s g ht x₀ z).val := by
  let x := (param hC s g ht x₀ z).val
  change (SqrtDensity.density _ 1 s A cut x : ℝ) = kept _ _ _
  rw [SqrtDensity.cast _ 1 s A cut h x]
  by_cases hx : x ∈ cut <;> simp [kept,hx,x] at *

end
end OneWay.SqrtCellTest

end
section
/- OneWay.SqrtTag -/

namespace OneWay.SqrtTag
open Finset Communication FiberTest FiberAverage
open scoped Classical
noncomputable section
variable {X V : Type} [Fintype X] [Nonempty X] [Fintype V]

omit [Fintype V] in
theorem center_le [DecidableEq X] (w : Law X) (cut : Finset X) (r : X → V) (x : X) (K : ℝ)
    (S : Finset X) (hS : ∀ y, y ∈ S ↔ r y = r x)
    (cap : Prune.mass w.w (S \ cut) ≤ K * Prune.mass (uniform X).w S) :
    center r (kept w cut) (r x) ≤ K := by
  have eq : S \ cut = S.filter (fun y => y ∉ cut) := by ext; simp
  have eqCard : Fintype.card (Part r (r x)) = S.card := by
    rw [Fintype.card_subtype]
    congr 1; ext y; simp [hS]
  have sumE : (∑ y : Part r (r x), kept w cut y) = ∑ y ∈ S, kept w cut y :=
    (sum_subtype S hS _).symm
  have hs : (0:ℝ)<S.card := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨x,(hS x).mpr rfl⟩)
  have hx : (0:ℝ)<Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  change Prune.mass w.w (S \ cut) ≤ K * Prune.mass (uniform X).w S at cap
  have hh := mul_le_mul_of_nonneg_left cap hx.le
  rw [show (Fintype.card X:ℝ) * (K * Prune.mass (uniform X).w S) = S.card*K by
    simp only [Prune.mass,uniform,sum_const,nsmul_eq_mul]; field_simp] at hh
  unfold center U
  rw [sumE,eqCard,inv_mul_le_iff₀ hs]
  have eqK (y : X) : kept w cut y = (Fintype.card X:ℝ) * (if y ∈ cut then 0 else w.w y) := by
    by_cases h : y∈cut <;> simp [kept,h]
  simp_rw [eqK]
  rw [← mul_sum]
  simpa only [eq,Prune.mass,sum_filter,ite_not] using hh

variable {F : Type} [Field F] [Fintype F] {C a : ℕ}
    (hC : 0<C) (s : SqrtAligned.State F C a) (g : SqrtAligned.Good hC s)
local notation "p" => SqrtAligned.P hC s g
local notation "rd" => PrefixSystem.read (SqrtDigit.M F C) 1 s

theorem of_cyl (w : Law (SqrtAligned.X s)) (cut : Finset (SqrtAligned.X s)) (K : ℝ)
    (cap : ∀ z, Prune.mass w.w (Overlap.cyl rd z p \ cut) ≤
      K * Prune.mass (uniform _).w (Overlap.cyl rd z p)) (x : SqrtAligned.X s) :
    center (SqrtAligned.tag hC s g) (kept w cut) (SqrtAligned.tag hC s g x) ≤ K := by
  apply center_le w cut _ x _ (Overlap.cyl rd (rd x) p) _ (cap (rd x))
  intro y
  exact (Overlap.mem_cyl ..).trans (PrefixPartner.represents _ _ _ _ g y x).symm

end
end OneWay.SqrtTag

end
section
/- OneWay.SqrtReferenceOutput -/

namespace OneWay.SqrtReferenceOutput
open Digits Points Identity FiberTest Finset Polynomial
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C a : ℕ} (hC : 0 < C)
    (s : SqrtAligned.State F C a) (g : SqrtAligned.Good hC s)

def T := PartnerMap.move (PlaceMap.pull F C hC g.val) s.r.val
def tx := cost (SqrtDigit.M F C) 1 s.l.val
def ty := cost (SqrtDigit.M F C) 1 (T hC s g)

theorem apart : ∀ u ∈ s.l.val, ∀ v ∈ T hC s g, u.1 ≠ v.1 := by
  intro u hu v hv he
  obtain ⟨w,hw,heq⟩ := mem_map.mp hv
  have e : (PlaceMap.pull F C hC g.val) w.1 = v.1 := congrArg Prod.fst heq
  exact g.property u hu w hw ((PlaceMap.pull F C hC g.val).symm_apply_eq.mpr (he.trans e.symm))

variable (h : tx s + ty hC s g ≤ a)

include h in
theorem exact_mean (L : Form F a) (good : ¬Multiplier.bad F C s.l.val L)
    (v : Form F (2*a) → ℝ) :
    U (fun x : SqrtAligned.X s => v (plant (PrefixSystem.emb (SqrtDigit.M F C) 1 s x) g.val.val L)) = U v := by
  let m := SqrtDigit.M F C
  let R := s.l.val
  let Q := T hC s g
  let t := tx s
  let b := ty hC s g
  let e := a-b
  let d := 2*a
  have ht : t ≤ e := by unfold t e b;omega
  have hb : b ≤ a := by unfold b;omega
  have he : e ≤ d := by unfold e d;omega
  have hh : d-e = a+b := by unfold d e;omega
  have hy0 : cost m 1 s.r.val ≤ a := (SqrtDigitTransport.cost_move F C hC g.val s.r.val).ge.trans hb
  let x₀ := s.u.1
  let y₀ := Aligned.actor g.val a s.u.2
  have hR := s.l.property.1
  have hQ := PlaceTransport.down_move (PlaceMap.pull F C hC g.val) s.r.val s.r.property.1
  have hm := SqrtDigit.monic F C
  have hc := SqrtDigit.coprime F C
  let f := PrefixDivisor.param m 1 R hR hm hc (ht.trans he) x₀
  let k := PrefixDivisor.param m 1 Q hQ hm hc hb y₀
  let j : Fiber m 1 a s.r.val (restrict m 1 s.r.val s.u.2) ≃
      Fiber m 1 a Q (restrict m 1 Q y₀) :=
    (Aligned.actor g.val a).subtypeEquiv fun y =>
      (SqrtDigitTransport.agreement F C hC g.val s.r.val s.r.property.1 hy0 y s.u.2).symm
  let E : UniformOutput.Source F d e t ≃ SqrtAligned.X s := f.prodCongr (k.trans j.symm)
  let I := target s.u g.val.val L
  let D := PrefixDivisor.D m R
  let K := chart L * PrefixDivisor.D m Q
  have hI : I.natDegree ≤ d := target_degree _ _ _
  have hD : D ≠ 0 := (PrefixDivisor.monic m R hm).ne_zero
  have hd : D.natDegree ≤ t := SqrtDigitTransport.D_le F C _
  have hK : K.natDegree ≤ d-e := by
    rw [hh]
    exact natDegree_mul_le.trans (add_le_add (chart_degree L) (SqrtDigitTransport.D_le F C Q))
  have hco : UniformOutput.coprime D K t (d-e) := by
    rw [hh]
    exact SqrtMultiplier.coprime_pair F C R Q L good (apart hC s g)
  let W := Equiv.ofBijective _ (UniformOutput.bijective I D K ht he hI hD hd hK hco)
  have result (x : UniformOutput.Source F d e t) :
      plant (PrefixSystem.emb m 1 s (E x)) g.val.val L = (W x).1 := by
    apply chart_injective
    change chart (plant ((f x.1).val,(j.symm (k x.2)).val) g.val.val L) =
      chart (UniformOutput.split I D K d e t x).1
    rw [chart_plant,UniformOutput.chart_split _ _ _ ht he hI hd hK]
    have ea : Aligned.actor g.val a (j.symm (k x.2)).val = (k x.2).val :=
      congrArg Subtype.val (j.apply_symm_apply (k x.2))
    unfold target
    rw [← Aligned.chart_actor,ea]
    have h₁ := PrefixDivisor.param_chart m 1 R hR hm hc (ht.trans he) x₀ x.1
    have h₂ := PrefixDivisor.param_chart m 1 Q hQ hm hc hb y₀ x.2
    change chart (f x.1).val + chart L * chart (k x.2).val = _
    rw [h₁,h₂]
    unfold UniformOutput.poly I D K x₀ y₀ target
    rw [Aligned.chart_actor]
    ring_nf
    rfl
  change U (fun x : SqrtAligned.X s => v (plant (PrefixSystem.emb m 1 s x) g.val.val L)) = _
  rw [← FiberTest.equiv E]
  simp only [result]
  rw [FiberTest.equiv W (fun w => v w.1),FiberTest.product]
  simp only [FiberTest.const]

theorem bound (hsize : s.l.val.card ≤ C) (hxy : tx s + ty hC s g ≤ a) (hq : C^2 ≤ Fintype.card F)
    (t : SeedBias.Test F a) (ht : ∀ l z, 0 ≤ t g.val l z ∧ t g.val l z ≤ 1) :
    U (fun x : SqrtAligned.X s => SeedBias.value t g.val (PrefixSystem.emb (SqrtDigit.M F C) 1 s x)) -
      SeedBias.null t g.val ≤ 1/(C:ℝ) := by
  let test := fun (L : Form F a) (x : SqrtAligned.X s) =>
    t g.val L (plant (PrefixSystem.emb (SqrtDigit.M F C) 1 s x) g.val.val L)
  have one (L : Form F a) : U (test L) - U (t g.val L) ≤ Sampling.flag (Multiplier.bad F C s.l.val L) := by
    by_cases hL : Multiplier.bad F C s.l.val L
    · have hi := FiberTest.mono (show ∀ x, test L x ≤ 1 from fun x => (ht L _).2)
      have lo := FiberTest.mono (show ∀ z, 0 ≤ t g.val L z from fun z => (ht L z).1)
      rw [FiberTest.const] at hi lo
      rw [Sampling.flag,if_pos hL]
      linarith
    have he : U (test L) = U (t g.val L) := exact_mean hC s g hxy L hL (t g.val L)
    rw [he,sub_self]
    exact Sampling.flag_nn _
  change U (fun x => U (fun L => test L x)) - U (fun L => U (t g.val L)) ≤ _
  rw [FiberTest.swap,← FiberTest.sub]
  refine (FiberTest.mono one).trans ?_
  rw [ue]
  refine (Multiplier.bound F C s.l.val).trans ?_
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hC)).mpr
  rw [one_mul]
  have hs : s.l.val.card * C ≤ C^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right C (by omega)
  exact_mod_cast hs.trans hq

end
end OneWay.SqrtReferenceOutput

end
section
/- OneWay.SqrtMix -/

namespace OneWay.SqrtMix
open Finset Energy ProductCharacters LevelTransfer SqrtMixProbability
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C N d e : ℕ}
local notation "I₀" => SqrtDigit.Coord F C N
local notation "X₀" => Energy.Space F d e
local notation "u₀" => (BlockEnergy.uniform : X₀ → ℝ)
local notation "rd" => (fun (x : X₀) (i : I₀) => SqrtDigit.read F C d e N i x)
local notation "P₀" => BlockBasis.uniform F

theorem rank_bound (s : ℕ) (hs : 2 ≤ s) (hC : C ≤ 2*s)
    (hb : (2*s+1)*(2*C) ≤ d+1) (hn : C ≤ N) (hd : C ≤ d) (hde : d ≤ e)
    (f : Identity.Form F (d+e) → Identity.Form F d → ℚ)
    (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ (2:ℚ)^C)
    (caps : SqrtMixCaps.Capped (C := C) (N := N) d e f)
    (χ : Phase.Sign F) (r : ℕ) (hr : r ≤ C) :
    LowRank.rankEnergy χ hde f r ≤ (2*3^(2*r):ℚ)^2 * ∑ j ∈ range (2*r+1), (64*(s:ℚ))^(2*j) := by
  let M : ℚ := 2*3^(2*r)
  let ρ := BlockEnergy.normalized f M
  let P := SqrtDigit.Admits (F := F) (C := C) (N := N) (2*r)
  let size := fun ξ : I₀ → F => if P (supp ξ) then (supp ξ).card else 2*r+1
  let ψ := Energy.localWave χ (SqrtDigit.read F C d e N) 0
  have hm : 1 ≤ (M : ℝ) := by
    change 1 ≤ ((2*3^(2*r):ℚ):ℝ)
    push_cast
    have h := one_le_pow₀ (n := 2*r) (by norm_num : (1:ℝ) ≤ 3)
    linarith
  have hm0 : M ≠ 0 := by dsimp [M]; positivity
  have pull : Energy.Pullback χ hde ψ size r := by
    intro p hp
    obtain ⟨ξ,h,eq⟩ := SqrtDigit.pullback F C N hr (hr.trans hn) (hr.trans hd) χ hde p hp
    refine ⟨ξ,1,?_,by norm_num,by simpa only [one_mul] using eq⟩
    change (if P (supp ξ) then (supp ξ).card else 2*r+1) ≤ 2*r
    change P (supp ξ) at h
    rw [if_pos h]
    obtain ⟨T,inc,_,le⟩ := h
    exact (card_le_card inc).trans le
  apply Energy.rank_bound χ hde f M _ hm0 ψ size r pull
  intro j hj
  have face_eq : univ.filter (fun ξ => size ξ = j) =
      SqrtMixSlice.face (Λ := fun _ : I₀ => F) P ∅ univ j := by
    ext ξ
    by_cases h : P (supp ξ) <;> simp [size,SqrtMixSlice.face,Slices.freqs,h,show 2*r+1≠j by omega]
  have hmass (R : Finset I₀) (ha : P R) (z : I₀ → F) :
      dot (LevelWeights.weight (scalar χ) rd u₀ R z) ρ ≤ 1 := by
    have bound := SqrtMixCaps.mass d e χ f caps (2*r) (by omega)
      ((show 2*r ≤ 2*C by omega).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hb)) R ha z
    change (∑ x : X₀, LevelWeights.weight (scalar χ) rd u₀ R z x * ((f x.1 x.2 : ℝ)/(M:ℝ))) ≤ _
    rw [show (∑ x, LevelWeights.weight (scalar χ) rd u₀ R z x * ((f x.1 x.2 : ℝ)/(M:ℝ))) =
      (∑ x, LevelWeights.weight (scalar χ) rd u₀ R z x * (f x.1 x.2 : ℝ))/(M:ℝ) by
       simp only [← mul_div_assoc,← sum_div]]
    apply (div_le_iff₀ (by linarith : 0 < (M:ℝ))).2
    simpa [M,dot] using bound
  have main := SqrtMixLevel.bound P₀ (scalar χ) (zero χ) (orth χ) rd u₀ ρ P 1 s hs (64*s)
    (by
      have h : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith) le_rfl le_rfl (fun x => by
      have nn : (0:ℝ) ≤ f x.1 x.2 := by exact_mod_cast (hf _ _).1
      have lim : (f x.1 x.2 : ℝ) ≤ 2^C := by exact_mod_cast (hf _ _).2
      exact ⟨div_nonneg nn (by linarith), ((div_le_self nn hm).trans lim).trans
        (pow_le_pow_right₀ (by norm_num) hC)⟩)
    (fun x => (BlockEnergy.uniform_pos x).le) (fun i a b => by rw [kr]; split <;> positivity)
    (fun inc h => by obtain ⟨T,sub,cl,h⟩ := h; exact ⟨T,inc.trans sub,cl,h⟩)
    (by refine ⟨∅,by simp,?_,by simp⟩; simp [SqrtDigit.Closed,SqrtDigit.SideClosed]) hmass
    (SqrtMixProbability.matching d e χ s (2*r)
      ((Nat.mul_le_mul_left (2*s+1) (by omega : 2*r ≤ 2*C)).trans hb)) j
  simp only [one_mul] at main
  have waves (ξ : I₀ → F) x y : (ψ ξ x y : ℝ) = char (scalar χ) ξ (rd (x,y)) := by
    simp only [ψ,Energy.localWave,Pi.zero_apply,add_zero,BlockBasis.sign_sum,Rat.cast_prod,
      char,scalar]
  have ce (ξ : I₀ → F) := BlockEnergy.coeff_eq f M ψ (scalar χ) rd (Equiv.refl _)
    waves ξ
  have heq : (Energy.level f M ψ size j : ℝ) =
      ∑ ξ ∈ SqrtMixSlice.face P ∅ univ j, Slices.coeff (scalar χ) rd (fun x => u₀ x*ρ x) ξ ^ 2 := by
    unfold Energy.level
    push_cast
    rw [face_eq]
    exact sum_congr rfl fun ξ _ => congrArg (fun z : ℝ => z^2) (ce ξ)
  rw [← heq,← pow_mul] at main
  rw [Nat.mul_comm j 2] at main
  exact_mod_cast main

theorem mixing [CharP F 2] (hC : 2 ≤ C)
    (hb : (2*C+1)*(2*C) ≤ d+1) (hn : C ≤ N) (hd : C ≤ d) (hde : d ≤ e)
    (hq : 2^80*(C:ℚ)^4 ≤ (Fintype.card F : ℚ))
    (f : Identity.Form F (d+e) → Identity.Form F d → ℚ)
    (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ (2:ℚ)^C)
    (caps : SqrtMixCaps.Capped (C := C) (N := N) d e f) :
    LowRank.tv f ≤ 1/128 := by
  let χ := Classical.choice (Phase.exists_sign (F := F))
  let x : ℚ := C
  let q : ℚ := Fintype.card F
  have hx : 2 ≤ x := by unfold x; exact_mod_cast hC
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hrank (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ C) :
      LowRank.rankEnergy χ hde f r ≤ 4^2 * ∑ j ∈ range (2*r+1), (192*x)^(2*j) := by
    have _hr := hr
    have h := rank_bound C hC (by omega) hb hn hd hde f hf caps χ r hr'
    have hg := LowRank.increasing_geometric ((64*x)^2) (by nlinarith) (2*r)
    simp only [← pow_mul] at hg
    change _ ≤ (2*3^(2*r):ℚ)^2 * ∑ j ∈ range (2*r+1), (64*x)^(2*j) at h
    have hi := h.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
    have he : (2*3^(2*r):ℚ)^2 * (2*(64*x)^(2*(2*r))) = 8*(192*x)^(4*r) := by
      rw [mul_pow,← pow_mul,show 2*r*2=4*r by omega,show 2*(2*r)=4*r by omega,
        show 192*x=3*(64*x) by ring,mul_pow (3:ℚ) (64*x)]
      ring
    rw [he] at hi
    have hj : (192*x)^(4*r) ≤ ∑ j ∈ range (2*r+1), (192*x)^(2*j) := by
      rw [show 4*r=2*(2*r) by omega]
      exact single_le_sum (f := fun j : ℕ => (192*x)^(2*j)) (fun j _ => pow_nonneg (by linarith) _) (self_mem_range_succ _)
    have hh : 0 ≤ (192*x)^(4*r) := pow_nonneg (by linarith) _
    linarith
  have lo : (192*x)^4/q ≤ 1/2^24 := by
    apply (div_le_iff₀ hq0).mpr
    change 2^80*x^4 ≤ q at hq
    nlinarith only [hq,pow_nonneg (by linarith : 0 ≤ x) 4]
  have hq1 : (2:ℚ)^24 ≤ q := by
    change 2^80*x^4 ≤ q at hq
    have h := one_le_pow₀ (n := 4) (by linarith : 1 ≤ x)
    linarith
  have hi : ((2:ℚ)^C)^2 / q^(C+1) ≤ 1/2^24 := by
    rw [← pow_mul,Nat.mul_comm C 2,pow_mul,show (2:ℚ)^2=4 by norm_num]
    apply (div_le_div_iff₀ (pow_pos hq0 _) (by norm_num : (0:ℚ) < 2^24)).mpr
    rw [one_mul,pow_succ q C]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith : 4 ≤ q) _) hq1 (by norm_num) (pow_nonneg hq0.le _)
  have hh := LowRank.mixing_tv_sq χ hde f C (2^C) 4 (192*x) hf (by nlinarith) (lo.trans (by norm_num)) hrank
  change 4 * (LowRank.tv f)^2 ≤ 4*4^2*((192*x)^4/q) + ((2:ℚ)^C)^2/q^(C+1) at hh
  nlinarith only [hh,hi,lo,sq_nonneg (LowRank.tv f - 1/128)]

end
end OneWay.SqrtMix

end
section
/- OneWay.SqrtGeometry -/

namespace OneWay.SqrtGeometry
open Finset Digits Communication SqrtAligned Sampling
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C a : ℕ}
    (hC : 0<C) (s : State F C a)
local notation "m" => SqrtDigit.M F C
def Budget : Prop := Digits.cost m 1 s.l.val + Digits.cost m 1 s.r.val ≤ C

theorem card_le_cost (R : Finset (Block (Points.N F C))) :
    R.card ≤ Digits.cost m 1 R := by
  calc
    R.card = ∑ _ ∈ R, 1 := by simp
    _ ≤ _ := sum_le_sum (fun u _ => (SqrtDigit.width_eq F C u.1) ▸ PlaceMap.positive F C u.1)

theorem count (h : Budget s) : s.l.val.card + s.r.val.card ≤ C :=
  (Nat.add_le_add (card_le_cost s.l.val) (card_le_cost s.r.val)).trans h

theorem arithmetic (h : Budget s) (hq : 256*C^3 ≤ Fintype.card F) :
    (s.l.val.card:ℝ) * s.r.val.card * (C / (Fintype.card F:ℝ)) ≤ 1/256 := by
  have hc := count s h
  have h1 : s.l.val.card * s.r.val.card ≤ C*C := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 256 * (s.l.val.card * s.r.val.card * C) ≤ Fintype.card F :=
    calc
      _ ≤ 256*(C*C*C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right C h1)
      _ = 256*C^3 := by ring
      _ ≤ _ := hq
  have h2' : (256:ℝ)*(s.l.val.card*s.r.val.card*C) ≤ Fintype.card F := by exact_mod_cast h2
  have hq' : (0:ℝ)<Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [← mul_div_assoc,div_le_div_iff₀ hq' (by norm_num)]
  linarith

theorem bad (h : Budget s) (hq : 256*C^3 ≤ Fintype.card F) :
    mean (uniform (Orbit.GL F)) (fun g => flag (¬ PartnerMap.good s.l.val s.r.val
      (forward F C hC g))) ≤ 1/256 :=
  (PartnerMap.excluded _ _ _ _ (atom F C hC)).trans (arithmetic s h hq)

theorem inhabited (h : Budget s) (hq : 256*C^3 ≤ Fintype.card F) :
    Nonempty (Good hC s) :=
  PartnerMap.inhabited _ _ _ _ (atom F C hC) ((arithmetic s h hq).trans (by norm_num))

theorem rare [Nonempty (Good hC s)] (h : Budget s) (hq : 256*C^3 ≤ Fintype.card F)
    (p : PrefixPruning.Place (Points.N F C)) :
    mean (uniform (Good hC s)) (fun g => flag (PrefixPruning.touches (P hC s g) p)) ≤
      2*(C:ℝ)^2 / Fintype.card F := by
  have hh := PartnerMap.rare s.l.val s.r.val _ _ (atom F C hC) (by positivity)
    ((arithmetic s h hq).trans (by norm_num)) p
  apply hh.trans
  have hl : ((s.l.val.card+s.r.val.card:ℕ):ℝ) ≤ C := by exact_mod_cast count s h
  calc
    _ ≤ 2*(C:ℝ)*(C/Fintype.card F) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem ref (h : Budget s) (ha : C ≤ a) (hq : C^2 ≤ Fintype.card F)
    (g : Good hC s) (t : SeedBias.Test F a) (ht : ∀ l z, 0 ≤ t g.val l z ∧ t g.val l z ≤ 1) :
    FiberTest.U (fun x : X s => SeedBias.value t g.val (PrefixSystem.emb m 1 s x)) -
      SeedBias.null t g.val ≤ 1/(C:ℝ) := by
  apply SqrtReferenceOutput.bound hC s g (by have := count s h; omega) _ hq t ht
  unfold SqrtReferenceOutput.tx SqrtReferenceOutput.ty SqrtReferenceOutput.T
  rw [SqrtDigitTransport.cost_move]
  exact h.trans ha

end
end OneWay.SqrtGeometry

end
section
/- OneWay.SqrtDigitCells -/

namespace OneWay.SqrtDigitCells
open Finset Digits SqrtAligned SqrtDigitTransfer SqrtPrefix PrefixSystem
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C a N : ℕ}
variable (hC : 0 < C) (s : State F C a) (g : Good hC s)
local notation "M" => SqrtDigit.M F C
local notation "ll" => L hC s g
local notation "rr" => R hC s g
local notation "P₀" => P hC s g
local notation "fwd" => forward F C hC g.val
local notation "rev" => PlaceMap.pull F C hC g.val
variable (T : Finset (SqrtDigit.Coord F C N))

def width (b : PairBlock (Points.N F C)) := Digits.width M 1 (Sum.elim id id b).1

def extra := (((SqrtDigit.blocks T.toLeft)).map (shift ll)).disjSum (PartnerMap.move fwd (((SqrtDigit.blocks T.toRight)).map (shift ll)))
def Q := P₀ ∪ extra hC s g T

local notation "qq" => Q hC s g T

theorem move_inv (S : Finset (Block (Points.N F C))) :
    PartnerMap.move rev (PartnerMap.move fwd S) = S := by
  ext ⟨p,j⟩
  rw [PartnerMap.mem_move,PartnerMap.mem_move]
  simp [forward]

theorem move_forward :
    PartnerMap.move fwd ll = rr := by
  rw [← move_eq hC s g]
  ext ⟨p,j⟩
  rw [PartnerMap.mem_move,PartnerMap.mem_move]
  simp [forward]

theorem cost_forward (U : Finset (Block (Points.N F C))) :
    Digits.cost M 1 (PartnerMap.move fwd U) = Digits.cost M 1 U := by
  rw [← SqrtDigitTransport.cost_move F C hC g.val _,move_inv]

theorem left : s.l.val ∪ (qq).toLeft = SqrtDigitTransfer.extend ll (SqrtDigit.blocks T.toLeft) := by
  simp only [Q,extra,toLeft_union,toLeft_disjSum,L,SqrtDigitTransfer.extend,union_assoc]

theorem right : s.r.val ∪ (qq).toRight = PartnerMap.move fwd (SqrtDigitTransfer.extend ll (SqrtDigit.blocks T.toRight)) := by
  simp only [Q,extra,toRight_union,toRight_disjSum,← union_assoc]
  change rr ∪ PartnerMap.move fwd _ = _
  change _ = (ll ∪ _).map _
  rw [map_union,←move_forward]
  rfl

theorem closed (ht : SqrtDigit.Closed T) :
    Footprints.Closed (pairNeeds s.l.val s.r.val) qq := by
  have cl := SqrtAligned.closed hC s g
  have hl := ((closed_iff _ _ s.l.property.1).1 (fun u hu v hv =>
    mem_toLeft.mpr (cl (.inl u) (mem_toLeft.mp hu) (.inl v) hv))).1
  have hr := ((closed_iff _ _ s.r.property.1).1 (fun u hu v hv =>
    mem_toRight.mpr (cl (.inr u) (mem_toRight.mp hu) (.inr v) hv))).1
  have dx : Disjoint s.l.val (qq).toLeft := by
    rw [Q,toLeft_union,extra,toLeft_disjSum]
    exact disjoint_union_right.mpr ⟨hl,
      (disj ll (SqrtDigit.blocks T.toLeft) (downL hC s g)).mono_left subset_union_left⟩
  have dy : Disjoint s.r.val (qq).toRight := by
    rw [Q,toRight_union,extra,toRight_disjSum]
    apply disjoint_union_right.mpr
    refine ⟨hr,disjoint_left.mpr ?_⟩
    intro u hu hq
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hq
    have hz : (PartnerMap.perm fwd) v ∈ rr := mem_union_left _ hu
    rw [←move_forward] at hz
    have := Finset.mem_map.mp hz
    obtain ⟨u,hu,he⟩ := this
    exact disjoint_left.mp (disj ll (SqrtDigit.blocks T.toRight) (downL hC s g)) ((PartnerMap.perm fwd).injective he ▸ hu) hv
  have x := (closed_iff s.l.val _ s.l.property.1).mpr ⟨dx,by rw [left]; exact down_extend _ _ (downL hC s g) (SqrtDigit.down_blocks ht.1)⟩
  have y := (closed_iff s.r.val _ s.r.property.1).mpr ⟨dy,by rw [right]; exact SqrtDigitTransport.down_move _ _ (down_extend _ _ (downL hC s g) (SqrtDigit.down_blocks ht.2))⟩
  rintro (u|u) hu (v|v) hv
  · exact mem_toLeft.mp (x _ (mem_toLeft.mpr hu) _ hv)
  · exact hv.elim
  · exact hv.elim
  · exact mem_toRight.mp (y _ (mem_toRight.mpr hu) _ hv)

theorem bits_ds (X Y : Finset (Block (Points.N F C))) :
    bits (width (F := F) (C := C)) (X.disjSum Y) = Digits.cost M 1 X + Digits.cost M 1 Y := by
  simp only [bits,sum_disjSum,Digits.cost,width,Sum.elim_inl,Sum.elim_inr,id_eq]

theorem partner_cost (h : SqrtGeometry.Budget s) : bits width P₀ ≤ C := by
  unfold P PartnerMap.lists PartnerMap.partners
  rw [bits_ds,cost_forward]
  rw [show (fwd).symm = rev from rfl,SqrtDigitTransport.cost_move]
  exact (Nat.add_comm ..).le.trans h

theorem extra_cost (ht : SqrtDigit.Closed T) : bits width (extra hC s g T) = T.card := by
  rw [extra,bits_ds,cost_forward]
  have h₁ : Digits.cost M 1 (((SqrtDigit.blocks T.toLeft)).map (shift ll)) = Digits.cost M 1 (SqrtDigit.blocks T.toLeft) := by
    unfold Digits.cost; rw [sum_map]; rfl
  have h₂ : Digits.cost M 1 (((SqrtDigit.blocks T.toRight)).map (shift ll)) = Digits.cost M 1 (SqrtDigit.blocks T.toRight) := by
    unfold Digits.cost; rw [sum_map]; rfl
  rw [h₁,h₂,SqrtDigit.cost_blocks ht.1,SqrtDigit.cost_blocks ht.2,card_toLeft_add_card_toRight]

theorem qcost (ht : SqrtDigit.Closed T) (hb : SqrtGeometry.Budget s) :
    bits width qq ≤ C+T.card := (bits_union _ _ _).trans
      (Nat.add_le_add (partner_cost hC s g hb) (extra_cost hC s g T ht).le)

theorem qextra (ht : SqrtDigit.Closed T) : bits width (qq \ P₀) ≤ T.card := by
  refine (bits_mono width ?_).trans (extra_cost hC s g T ht).le
  exact fun _ hu => (mem_union.mp (mem_sdiff.mp hu).1).resolve_left (mem_sdiff.mp hu).2

end
end OneWay.SqrtDigitCells

end
section
/- OneWay.SqrtPrefixPoly -/

namespace OneWay.SqrtPrefixPoly
open Digits PrefixSystem Communication Sampling Finset Prune SqrtPrefix
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d e C : ℕ}
variable (M : Residue.Moduli F n) (b : ℕ) (s : State F n d e C)

def width (u : PairBlock n) := Digits.width M b ((Sum.elim id id u).1)

omit [Fintype F] in
theorem cost_eq (S : Finset (PairBlock n)) :
    bits (width M b) S = cost M b S.toLeft + cost M b S.toRight :=
  sum_sum_eq_sum_toLeft_add_sum_toRight S (width M b)
omit [Fintype F] in
theorem card_bound (hw : ∀ p, 0 < Digits.width M b p) (S : Finset (Block n)) :
    S.card ≤ cost M b S := by
  calc
    S.card = ∑ _ ∈ S,1 := by simp
    _ ≤ _ := sum_le_sum fun u _ => hw u.1

omit [Fintype F] in
theorem pair_card_bound (hw : ∀ p, 0 < Digits.width M b p) (S : Finset (PairBlock n)) :
    S.card ≤ bits (width M b) S := by
  rw [cost_eq,←card_toLeft_add_card_toRight (u := S)]
  exact Nat.add_le_add (card_bound M b hw _) (card_bound M b hw _)

theorem closed_spread (A : Finset (X F d e)) (h : Peeling.Regular (SqrtFirst.system M b d e C) C A s)
    (S : Finset (PairBlock n)) (hs : Footprints.Closed (pairNeeds s.l.val s.r.val) S)
    (hw : ∀ p, 0 < Digits.width M b p)
    (hsize : bits (width M b) S ≤ 2*C) (z : (u : PairBlock n) → PairValue M b u) :
    mass (SqrtFirst.piece M b s A h).w (Overlap.cyl (read M b s) z S) ≤
      2^(bits (width M b) S) * mass (uniform (PointSpace M b s)).w (Overlap.cyl (read M b s) z S) := by
  let U := Overlap.cyl (read M b s) z S
  by_cases hn : U.Nonempty
  swap
  · change mass _ U ≤ _ * mass _ U
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp [mass]
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hl,hL⟩ := (closed_iff s.l.val S.toLeft s.l.property.1).mp
    (fun u hu v hv => mem_toLeft.mpr (hs (.inl u) (mem_toLeft.mp hu) (.inl v) hv))
  obtain ⟨hr,hR⟩ := (closed_iff s.r.val S.toRight s.r.property.1).mp
    (fun u hu v hv => mem_toRight.mpr (hs (.inr u) (mem_toRight.mp hu) (.inr v) hv))
  have hbase : cost M b s.l.val + cost M b s.r.val ≤ C := h.2.2.1
  have hj : cost M b (s.l.val ∪ S.toLeft) + cost M b (s.r.val ∪ S.toRight) =
      cost M b s.l.val + cost M b s.r.val + bits (width M b) S := by
    rw [cost_eq]
    unfold Digits.cost
    rw [sum_union hl,sum_union hr]
    omega
  have hc1 := card_bound M b hw (s.l.val ∪ S.toLeft)
  have hc2 := card_bound M b hw (s.r.val ∪ S.toRight)
  let t : State F n d e C :=
    ⟨⟨s.l.val ∪ S.toLeft,hL,by omega⟩,⟨s.r.val ∪ S.toRight,hR,by omega⟩,emb M b s x⟩
  apply SqrtFirst.subfiber M b s A h U t (bits (width M b) S) _ hj
  ext y
  simp only [mem_map,PrefixSystem.set,mem_filter,mem_univ,true_and]
  change (∃ w ∈ U, emb M b s w = y) ↔
    restrict M b (s.l.val ∪ S.toLeft) y.1 = restrict M b (s.l.val ∪ S.toLeft) x.1.val ∧
    restrict M b (s.r.val ∪ S.toRight) y.2 = restrict M b (s.r.val ∪ S.toRight) x.2.val
  rw [match_union,match_union]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨h₁,h₂⟩ := (match_cyl M b s S x w z hx).mp hw
    exact ⟨⟨w.1.property.trans x.1.property.symm,h₁⟩,⟨w.2.property.trans x.2.property.symm,h₂⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    let w : PointSpace M b s := (⟨y.1,h₁.trans x.1.property⟩,⟨y.2,h₃.trans x.2.property⟩)
    exact ⟨w,(match_cyl M b s S x w z hx).mpr ⟨h₂,h₄⟩,rfl⟩

theorem flat (budget : cost M b s.l.val + cost M b s.r.val ≤ C)
    (hm : ∀ i, (M i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (M i) (M j))
    {N : ℕ} (d_ok : C+N ≤ d+1) (e_ok : C+N ≤ e+1)
    (S : Finset (PairBlock n)) (hs : Footprints.Closed (pairNeeds s.l.val s.r.val) S)
    (size : bits (width M b) S ≤ N) :
    Overlap.Flat (read M b s) (uniform (PointSpace M b s)).w
      (fun u => (Fintype.card (PairValue M b u) : ℝ)⁻¹) S := by
  obtain ⟨hl,hL⟩ := (closed_iff s.l.val S.toLeft s.l.property.1).mp
    (fun u hu v hv => mem_toLeft.mpr (hs (.inl u) (mem_toLeft.mp hu) (.inl v) hv))
  obtain ⟨hr,hR⟩ := (closed_iff s.r.val S.toRight s.r.property.1).mp
    (fun u hu v hv => mem_toRight.mpr (hs (.inr u) (mem_toRight.mp hu) (.inr v) hv))
  rw [cost_eq] at size
  apply pairFlat M b s.l.val s.r.val _ _ S hl hr hL hR hm hc
  all_goals unfold cost at *; rw [sum_union (by assumption)]; omega

omit [Field F] [Fintype F] in
theorem within (S : Finset (PairBlock n)) (hs : Footprints.Closed (pairNeeds s.l.val s.r.val) S)
    (size : S.card ≤ 3*C) (hc : s.l.val.card+s.r.val.card ≤ C) :
    S ⊆ PrefixPruning.box n C := by
  have bound (R T : Finset (Block n)) (hr : R.card ≤ C) (ht : T.card ≤ S.card)
      (hs : down (R ∪ T)) (u : Block n) (hu : u ∈ T) : u ∈ (univ : Finset (Point n)) ×ˢ range (4*C) := by
    apply mem_product.mpr
    refine ⟨mem_univ _,mem_range.mpr ?_⟩
    have := (mem_prefix hs u.1 u.2).mp (mem_union_right _ hu)
    have le : lengthAt (R ∪ T) u.1 ≤ R.card + T.card :=
      (card_filter_le _ _).trans (card_union_le _ _)
    omega
  rintro (u|u) hu
  · have hd := ((closed_iff s.l.val S.toLeft s.l.property.1).mp
      (fun u hu v hv => mem_toLeft.mpr (hs (.inl u) (mem_toLeft.mp hu) (.inl v) hv))).2
    exact inl_mem_disjSum.mpr (bound _ _ (by omega) card_toLeft_le hd _ (mem_toLeft.mpr hu))
  · have hd := ((closed_iff s.r.val S.toRight s.r.property.1).mp
      (fun u hu v hv => mem_toRight.mpr (hs (.inr u) (mem_toRight.mp hu) (.inr v) hv))).2
    exact inr_mem_disjSum.mpr (bound _ _ (by omega) card_toRight_le hd _ (mem_toRight.mpr hu))

end
end OneWay.SqrtPrefixPoly

end
section
/- OneWay.SqrtReduction -/

namespace OneWay.SqrtReduction
open Communication
open scoped Classical
noncomputable section

theorem lower_of_mix (k C : ℕ) (hk : 16≤k) (hC : 8≤C)
    {S : Type} [Fintype S] (D : Peeling.Prefixes (Bridge.A k) S)
    (hm : Regular.RegularMix D C (Target.output (Family.F k) (k-1)) (1/12))
    {c : ℕ} {Ω : Type} [Fintype Ω] (P : Protocol (AliceBits k) (BobBits k) Ω c)
    (ok : P.correct (problem k hk) (1/3)) : C < 2*c := by
  by_contra! hc
  have ratio : (2:ℝ)^c / 2^C ≤ 1/16 := by
    have hh : (2:ℝ)^(c+4) ≤ 2^C := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hh
    norm_num at hh
    apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
    linarith
  have small : Target.SmallLeakage (Family.F k) (k-1) c := by
    intro enc
    have h := Regular.leakage_bound D C c (Target.output (Family.F k) (k-1))
      (1/12) (by norm_num) hm enc
    linarith
  let R : Protocol (Bridge.A k) (Bridge.B k) Ω c :=
    ⟨P.coins, fun i => ⟨fun x => (P.run i).encode ((readAlice k hk).symm x),
      fun m y => (P.run i).decode m ((readBob k hk).symm y)⟩⟩
  have sz := Family.large k hk
  apply Target.lower_of_small_leakage (Family.F k) (k-1) (by omega) small R
  intro x y
  change |P.accept ((readAlice k hk).symm x) ((readBob k hk).symm y) - bit (Identity.test x y)| ≤ _
  exact (show _ from by simpa only [problem,Equiv.apply_symm_apply] using ok ((readAlice k hk).symm x) ((readBob k hk).symm y))

def RegularAt (k C : ℕ) : Prop :=
  Regular.RegularMix
    (SqrtFirst.system (SqrtDigit.M (Family.F k) C) 1 (2*(k-1)) (k-1) C)
    C (Target.output (Family.F k) (k-1)) (1/12)

theorem scaled (t j₀ : ℕ) (ht : 5 ≤ t) (hj₀ : 3≤j₀)
    (mix : ∀ j ≥ j₀, RegularAt (SqrtPadding.scale t j) (2^j)) :
    SqrtPadding.TheoremStatement := by
  apply SqrtPadding.of_lower t j₀ ht
  intro j hj c Ω inst P ok
  have hC : 8 ≤ (2:ℕ)^j := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : 3≤j)
  exact lower_of_mix _ _ _ hC _ (mix j hj) P ok
end
end OneWay.SqrtReduction

end
section
/- OneWay.SqrtDigitCap -/

namespace OneWay.SqrtDigitCap
open Finset Identity Digits SqrtAligned SqrtDigitCells SqrtDigitTransfer Overlap Prune
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C a N : ℕ}
    (hC : 0<C) (s : State F C a) (g : Good hC s)
local notation "M" => SqrtDigit.M F C
local notation "ll" => L hC s g
local notation "rr" => R hC s g
local notation "t" => SqrtAligned.cost hC s g
local notation "W" => Energy.Space F (a-t) a
local notation "rd" => PrefixSystem.read M 1 s
local notation "rev" => PlaceMap.pull F C hC g.val
local notation "fwd" => forward F C hC g.val
variable (ht : SqrtAligned.cost hC s g ≤ a) (x₀ : X s)
local notation "E₀" => param hC s g ht x₀
include ht in
def emb : Energy.Space F (a-cost hC s g) a ↪ X s :=
  ⟨fun w => (param hC s g ht x₀ w).val, fun _ _ h => (param hC s g ht x₀).injective (Subtype.ext h)⟩
local notation "j₀" => emb hC s g ht x₀
local notation "raw" => (fun (w : W) (i : SqrtDigit.Coord F C N) => SqrtDigit.read F C (a-t) a N i w)

theorem match_param (T : Finset (SqrtDigit.Coord F C N)) (hc : SqrtDigit.Closed T)
    (hsize : T.card ≤ a-t) (v w : W) :
    j₀ w ∈ cyl rd (rd (j₀ v)) (Q hC s g T) ↔
      w ∈ cyl raw (raw v) T := by
  let U := SqrtDigit.blocks T.toLeft
  let V := SqrtDigit.blocks T.toRight
  let Q₀ := Q hC s g T
  have hx : j₀ v ∈ cyl rd (rd (j₀ v)) Q₀ := (mem_cyl ..).mpr (fun _ _ => rfl)
  have hxy := PrefixSystem.match_cyl M 1 s Q₀ (j₀ v) (j₀ w) _ hx
  have baseₗ : restrict M 1 s.l.val (j₀ w).1.val = restrict M 1 s.l.val (j₀ v).1.val :=
    (j₀ w).1.property.trans (j₀ v).1.property.symm
  have baseᵣ : restrict M 1 s.r.val (j₀ w).2.val = restrict M 1 s.r.val (j₀ v).2.val :=
    (j₀ w).2.property.trans (j₀ v).2.property.symm
  have left_eq :
      restrict M 1 Q₀.toLeft (j₀ w).1.val = restrict M 1 Q₀.toLeft (j₀ v).1.val ↔
      restrict M 1 (SqrtDigitTransfer.extend ll U) (j₀ w).1.val =
      restrict M 1 (SqrtDigitTransfer.extend ll U) (j₀ v).1.val := by
    rw [←SqrtDigitCells.left,PrefixSystem.match_union,baseₗ,eq_self,true_and]
  have right_eq :
      restrict M 1 Q₀.toRight (j₀ w).2.val = restrict M 1 Q₀.toRight (j₀ v).2.val ↔
      restrict M 1 (PartnerMap.move fwd (SqrtDigitTransfer.extend ll V)) (j₀ w).2.val =
      restrict M 1 (PartnerMap.move fwd (SqrtDigitTransfer.extend ll V)) (j₀ v).2.val := by
    rw [←SqrtDigitCells.right,PrefixSystem.match_union,baseᵣ,eq_self,true_and]
  have ux : Digits.cost M 1 U ≤ a-t := (SqrtDigit.cost_blocks hc.1).le.trans (card_toLeft_le.trans hsize)
  have vy : Digits.cost M 1 V ≤ a-t := (SqrtDigit.cost_blocks hc.2).le.trans (card_toRight_le.trans hsize)
  have heqt : Digits.cost M 1 ll = t := rfl
  have transₗ := affine_ext ll U M 1 (downL hC s g) (SqrtDigit.down_blocks hc.1)
    (d := a-t+a) (e := 2*a) (by omega) (by omega) (SqrtDigit.monic F C) (SqrtDigit.coprime F C)
    w.1 v.1 (j₀ w).1.val (j₀ v).1.val (by
      change chart ((E₀ w).val.1.val) - chart ((E₀ v).val.1.val) = _
      rw [(charts hC s g ht x₀ w).1,(charts hC s g ht x₀ v).1]; unfold D; ring)
  let act := Aligned.actor g.val a
  have transᵣ := affine_ext ll V M 1 (downL hC s g) (SqrtDigit.down_blocks hc.2)
    (d := a-t) (e := a) vy (by omega) (SqrtDigit.monic F C) (SqrtDigit.coprime F C)
    w.2 v.2 (act (j₀ w).2.val) (act (j₀ v).2.val) (by
      change chart (Aligned.actor _ _ (E₀ w).val.2.val) - chart (Aligned.actor _ _ (E₀ v).val.2.val) = _
      rw [Aligned.chart_actor,Aligned.chart_actor,(charts hC s g ht x₀ w).2,(charts hC s g ht x₀ v).2]
      unfold D; ring)
  let Z := SqrtDigitTransfer.extend ll V
  have hz : Digits.cost M 1 Z ≤ a := by rw [cost_extend _ _ _ _ (downL hC s g)]; change t + _ ≤ a; omega
  have rot := SqrtDigitTransport.agreement F C hC g.val (PartnerMap.move fwd Z)
    (SqrtDigitTransport.down_move _ _ (down_extend _ _ (downL hC s g) (SqrtDigit.down_blocks hc.2)))
    (by rw [cost_forward]; exact hz) (j₀ w).2.val (j₀ v).2.val
  rw [move_inv] at rot
  change (restrict M 1 Z (act (j₀ w).2.val) = restrict M 1 Z (act (j₀ v).2.val) ↔ _) at rot
  rw [hxy,left_eq,right_eq,←rot,transₗ,transᵣ,same_blocks hc.1,same_blocks hc.2,mem_cyl]
  constructor
  · rintro ⟨hl,hr⟩ (i|i) hi
    · exact hl i (mem_toLeft.mpr hi)
    · exact hr i (mem_toRight.mpr hi)
  · intro h
    exact ⟨fun i hi => h (.inl i) (mem_toLeft.mp hi),fun i hi => h (.inr i) (mem_toRight.mp hi)⟩

theorem range_of_match {T : Finset (SqrtDigit.Coord F C N)} (v : W) {x : X s}
    (hx : x ∈ cyl rd (rd (j₀ v)) (Q hC s g T)) : ∃ w, j₀ w = x := by
  have sameTag := (PrefixPartner.represents M 1 s (P hC s) g x (j₀ v)).mpr
    (fun i hi => ((mem_cyl ..).mp hx) i (mem_union_left _ hi))
  let y : Cell hC s g x₀ := ⟨x,sameTag.trans (E₀ v).property⟩
  exact ⟨(E₀).symm y,congrArg Subtype.val ((E₀).apply_symm_apply y)⟩

variable (A : Finset (PrefixSystem.X F (2*a) a)) (cut : Finset (X s))
  (h : Peeling.Regular (SqrtFirst.system (SqrtDigit.M F C) 1 (2*a) a C) C A s)

def density (x : Form F (a-t+a)) (y : Form F (a-t)) : ℚ :=
  SqrtDensity.density M 1 s A cut (emb hC s g ht x₀ (x,y))

include h in
def OriginalCap (K : ℝ) : Prop := ∀ L : Finset (PairBlock (Points.N F C)),
    Footprints.Closed (pairNeeds s.l.val s.r.val) L →
    SqrtPrefix.bits (SqrtPrefixPoly.width M 1) L ≤ 3*C →
    SqrtPrefix.bits (SqrtPrefixPoly.width M 1) (L \ P hC s g) ≤ 2*C → ∀ z,
    mass (SqrtFirst.piece M 1 s A h).w (cyl rd z L \ cut) ≤
      K*3^SqrtPrefix.bits (SqrtPrefixPoly.width M 1) (L \ P hC s g) *
      mass (Communication.uniform (X s)).w (cyl rd z L)

theorem capped' (hb : SqrtGeometry.Budget s) (margin : 2*C ≤ a-t)
    (K : ℝ) (hk : 0≤K) (cap : OriginalCap hC s g A cut h K)
    (T : Finset (SqrtDigit.Coord F C N)) (hc : SqrtDigit.Closed T) (hs : T.card ≤ 2*C)
    (z : SqrtDigit.Coord F C N → F) :
    mass (fun w : W => BlockEnergy.uniform w * (density hC s g ht x₀ A cut w.1 w.2 : ℝ))
      (cyl raw z T) ≤ K*3^T.card*mass BlockEnergy.uniform (cyl raw z T) := by
  let J := cyl raw z T
  by_cases he : J.Nonempty
  · obtain ⟨v,hv⟩ := he
    let B := Q hC s g T
    let U := cyl rd (rd (j₀ v)) B
    have sameZ : J = cyl raw (raw v) T := by
      ext w
      simp only [J,mem_cyl]
      have hz := (mem_cyl ..).mp hv
      exact ⟨fun h i hi => (h i hi).trans (hz i hi).symm,fun h i hi => (h i hi).trans (hz i hi)⟩
    have mapped : J.map j₀ = U := by
      ext x
      constructor
      · rintro hx
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
        exact (match_param hC s g ht x₀ T hc (hs.trans margin) v w).mpr (sameZ ▸ hw)
      · intro hx
        obtain ⟨w,rfl⟩ := range_of_match hC s g ht x₀ v hx
        exact mem_map.mpr ⟨w,sameZ.symm ▸ (match_param hC s g ht x₀ T hc (hs.trans margin) v w).mp hx,rfl⟩
    have dim : SqrtPrefix.bits (SqrtPrefixPoly.width M 1) (B \ P hC s g) ≤ T.card :=
      qextra hC s g T hc
    have sz : SqrtPrefix.bits (SqrtPrefixPoly.width M 1) B ≤ 3*C := by
      have hsz := qcost hC s g T hc hb
      exact hsz.trans (by omega)
    have hc' := cap B (SqrtDigitCells.closed hC s g T hc) sz (dim.trans hs) (rd (j₀ v))
    have up : K*3^SqrtPrefix.bits (SqrtPrefixPoly.width M 1) (B \ P hC s g) ≤ K*3^T.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) dim) hk
    exact SqrtDensity.transfer M 1 s A cut h j₀ J U mapped (K*3^T.card) (BlockEnergy.uniform (0:W))
      (BlockEnergy.uniform_pos _).le (hc'.trans (mul_le_mul_of_nonneg_right up
        (sum_nonneg (fun _ _ => (Communication.uniform _).nonneg _))))
  · have hz := not_nonempty_iff_eq_empty.mp he
    change mass _ J ≤ _ * mass _ J
    simp [hz,mass]

theorem capped (hb : SqrtGeometry.Budget s) (margin : 2*C ≤ a-t)
    (K : ℝ) (hk : 0≤K) (hk' : K≤2) (cap : OriginalCap hC s g A cut h K) :
    SqrtMixCaps.Capped (C := C) (N := N) (a-t) a (density hC s g ht x₀ A cut) := by
  intro T hc hs z
  apply (capped' hC s g ht x₀ A cut h hb margin K hk cap T hc hs z).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (by positivity))
    (sum_nonneg fun _ _ => (BlockEnergy.uniform_pos _).le)

end
end OneWay.SqrtDigitCap

end
section
/- OneWay.SqrtPrefixFinal -/

namespace OneWay.SqrtPrefixPoly
open Digits PrefixSystem Communication Sampling Finset Prune SqrtPrefix
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] {C a : ℕ}
variable (hC : 0<C) (s : SqrtAligned.State F C a)
local notation "m" => SqrtDigit.M F C
local notation "Xf" => SqrtAligned.X s
local notation "wgt" => width m 1

set_option maxHeartbeats 1000000 in

theorem pruning [Nonempty (SqrtAligned.Good hC s)]
    (hc : 8≤C) (ha : 2048*C^2+4*C ≤ a+1)
    (hq : 1048576*C^4 ≤ Fintype.card F)
    (A : Finset (PrefixSystem.X F (2*a) a)) (h : Peeling.Regular (SqrtFirst.system m 1 (2*a) a C) C A s) :
    let w := SqrtFirst.piece m 1 s A h
    let rd := PrefixSystem.read m 1 s
    let P := SqrtAligned.P hC s
    ∃ del : SqrtAligned.Good hC s → Finset Xf,
      mean (uniform _) (fun g => mass w.w (del g)) ≤ 1/128 ∧
      ∀ g S, Footprints.Closed (pairNeeds s.l.val s.r.val) S →
        bits wgt S ≤ 3*C → bits wgt (S \ P g) ≤ 2*C → ∀ z,
        mass w.w (Overlap.cyl rd z S \ del g) ≤
          (129/128:ℝ) * 3^(bits wgt (S \ P g)) * mass (uniform Xf).w (Overlap.cyl rd z S) := by
  intro w rd P
  let Xs := SqrtFirst.support m 1 s A
  let hn := SqrtFirst.support_nonempty m 1 s A h
  have w_eq : (onSet Xs hn).w = w.w := by
    funext x
    exact (SqrtFirst.piece_apply m 1 s A h x).symm
  let prec := pairNeeds s.l.val s.r.val
  let deck := (PrefixPruning.box (Points.N F C) C).powerset.filter (Footprints.Closed prec)
  have mem (S) : S ∈ deck ↔ S ⊆ PrefixPruning.box (Points.N F C) C ∧ Footprints.Closed prec S := by
    simp [deck]
  have empty : ∅ ∈ deck := (mem _).mpr ⟨empty_subset _,by simp [Footprints.Closed]⟩
  have uni (S) (hs : S ∈ deck) (T) (ht : T ∈ deck) : S ∪ T ∈ deck := by
    obtain ⟨b,c⟩ := (mem _).mp hs
    obtain ⟨e,f⟩ := (mem _).mp ht
    refine (mem _).mpr ⟨union_subset b e,?_⟩
    intro u hu v hv
    exact (mem_union.mp hu).elim (fun p => mem_union_left _ (c _ p _ hv))
      (fun p => mem_union_right _ (f _ p _ hv))
  have ins (S) (hs : S ∈ deck) (T) (ht : T ∈ deck) : S ∩ T ∈ deck := by
    obtain ⟨b,c⟩ := (mem _).mp hs
    obtain ⟨_,f⟩ := (mem _).mp ht
    refine (mem _).mpr ⟨inter_subset_left.trans b,?_⟩
    intro u hu v hv
    exact mem_inter.mpr ⟨c _ (mem_inter.mp hu).1 _ hv, f _ (mem_inter.mp hu).2 _ hv⟩
  have hw : ∀ p, 0 < Digits.width m 1 p := fun p => by
    rw [SqrtDigit.width_eq]; exact PlaceMap.positive _ _ _
  have hp : ∀ u, 0 < wgt u := fun u => hw _
  have base : SqrtGeometry.Budget s := h.2.2.1
  have hq' : 256*C^3 ≤ Fintype.card F := by
    calc
      _ ≤ (256*C^3)*C := Nat.le_mul_of_pos_right _ hC
      _ ≤ 1048576*C^4 := by ring_nf; omega
      _ ≤ _ := hq
  let hit := fun (g : SqrtAligned.Good hC s) (S : Finset (PairBlock (Points.N F C))) =>
    ∃ u ∈ S, PrefixPruning.touches (P g) (PrefixPruning.point u)
  have avoid (g S) (ok : ¬hit g S) : Disjoint (P g) S :=
    disjoint_left.mpr (fun u hu hu' => ok ⟨u,hu',u,hu,rfl⟩)
  have rare (S) (_ : S ∈ deck) (ss : bits wgt S ≤ budget C) :
      mean (uniform _) (fun g => flag (hit g S)) ≤ 1/256 := by
    have r := PrefixPruning.touch_bound P S _ (SqrtGeometry.rare hC s base hq')
    have c : (S.card:ℝ) ≤ budget C := by exact_mod_cast (pair_card_bound m 1 hw S).trans ss
    apply r.trans ((mul_le_mul_of_nonneg_right c (by positivity)).trans ?_)
    rw [←mul_div_assoc,div_le_div_iff₀ (show (0:ℝ)<Fintype.card F by exact_mod_cast Fintype.card_pos)
      (by norm_num)]
    have num : (1048576:ℝ)*(C:ℝ)^4 ≤ Fintype.card F := by exact_mod_cast hq
    unfold budget
    push_cast
    nlinarith only [num]
  have epos : 0 < tiny C := by unfold tiny; positivity
  have rr := cut rd wgt hp deck empty uni ins Xs hn _ _ _ _ (budget C) (3*C) (2*C) (slope_gt hC) epos (enough hC)
    (low_slope hC) P hit avoid rare (fun u => (Fintype.card (PairValue m 1 u):ℝ)⁻¹)
    (fun _ => by positivity)
    (fun S hs ss => flat m 1 s base (SqrtDigit.monic F C) (SqrtDigit.coprime F C)
      (by unfold budget at *; omega) (by unfold budget at *; omega) S ((mem _).mp hs).2 ss)
    (fun S hs ss z => by rw [w_eq]; exact closed_spread m 1 s A h S ((mem _).mp hs).2 hw ss z)
  rw [w_eq] at rr
  obtain ⟨del,loss,cap⟩ := rr
  refine ⟨del,?_,?_⟩
  · have ratio : (Fintype.card Xf : ℝ) ≤ 2^C * Xs.card := by
      have hX : 0 < (Fintype.card Xf:ℝ) := by exact_mod_cast Fintype.card_pos
      have hd := h.2.2.2.1
      change 1/(2:ℝ)^C ≤ ((A ∩ PrefixSystem.set m 1 s).card : ℝ) / (PrefixSystem.set m 1 s).card at hd
      have sa : A ⊆ PrefixSystem.set m 1 s := h.2.1
      rw [inter_eq_left.mpr sa,←PrefixSystem.size m 1 s] at hd
      unfold Xs
      rw [SqrtFirst.support_card m 1 s A h.2.1]
      simpa only [one_mul, mul_comm (A.card : ℝ) ((2:ℝ)^C)] using (div_le_div_iff₀ (by positivity) hX).mp hd
    have lim : tiny C * 2^C ≤ 1/256 := by
      unfold tiny
      rw [show 2*C=C+C by omega,pow_add,one_div_mul_eq_div]
      have pos : (0:ℝ)<2^C := by positivity
      have pow : (256:ℝ) ≤ 2^C := (by norm_num : (256:ℝ)≤2^8).trans (pow_le_pow_right₀ (by norm_num) hc)
      field_simp
      nlinarith
    have s' : (0:ℝ)< Xs.card := by exact_mod_cast hn.card_pos
    have small : tiny C * Fintype.card Xf / Xs.card ≤ 1/256 := by
      apply (div_le_iff₀ s').mpr
      calc
        _ ≤ tiny C * (2^C * Xs.card) := mul_le_mul_of_nonneg_left ratio epos.le
        _ = (tiny C * 2^C)*Xs.card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right lim s'.le
    linarith only [loss,small]
  · intro g S hs s1 s2 z
    exact cap _ _ ((mem _).mpr ⟨within s S hs ((pair_card_bound m 1 hw S).trans s1)
      (SqrtGeometry.count s base),hs⟩) s1 s2 z

end
end OneWay.SqrtPrefixPoly

end
section
/- OneWay.SquareRoot -/

namespace OneWay.SquareRoot
open Communication FiberTest FiberAverage SeedBias
open scoped Classical
noncomputable section

theorem regular_mix {F : Type} [Field F] [Fintype F] [CharP F 2] {C a : ℕ}
    (hc : 256 ≤ C) (ha : 2048*C^2+4*C ≤ a+1)
    (hq : 2^80*C^4 ≤ Fintype.card F) :
    Regular.RegularMix (SqrtFirst.system (SqrtDigit.M F C) 1 (2*a) a C)
      C (Target.output F a) (1/12) := by
  intro A s h t
  have hC : 0<C := by omega
  have hq' : 1048576*C^4 ≤ Fintype.card F := (Nat.mul_le_mul_right _ (by decide : 1048576≤2^80)).trans hq
  have cube : C^3 ≤ C^4 := pow_le_pow_right₀ (by omega) (by decide)
  have square : C^2 ≤ C^3 := pow_le_pow_right₀ (by omega) (by decide)
  have hq₀ : 256*C^3 ≤ Fintype.card F := (Nat.mul_le_mul (by decide : 256≤2^80) cube).trans hq
  have budget : SqrtGeometry.Budget s := h.2.2.1
  let _ : Nonempty (SqrtAligned.Good hC s) := SqrtGeometry.inhabited hC s budget hq₀
  obtain ⟨cut,loss,caps⟩ := SqrtPrefixPoly.pruning hC s (by omega) ha hq' A h
  let w := SqrtFirst.piece (SqrtDigit.M F C) 1 s A h
  let u := fun g x => value (lift t) g (PrefixSystem.emb (SqrtDigit.M F C) 1 s x)
  have htest (g l z) : 0 ≤ lift t g l z ∧ lift t g l z ≤ 1 := by
    unfold lift bit
    split <;> first | (split <;> norm_num) | norm_num
  have hu (g x) : 0 ≤ u g x ∧ u g x ≤ 1 := range_U _ (fun l => htest g l _)
  have hn (g) : 0 ≤ null (lift t) g := (range_U _ (fun l => range_U _ (htest g l))).1
  apply SqrtAssembly.piece_bound (SqrtDigit.M F C) 1 s A h t
  apply SqrtAssembly.combine (fun g => PartnerMap.good s.l.val s.r.val (SqrtAligned.forward F C hC g))
    w u (null (lift t)) hu hn cut (SqrtAligned.tag hC s) (SqrtGeometry.bad hC s budget hq₀)
    (by rwa [ue])
  · intro g
    apply (SqrtGeometry.ref hC s budget (by nlinarith) (square.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<256)).trans hq₀))
      g (lift t) (htest g.val)).trans
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)
  · intro g x
    apply SqrtTag.of_cyl hC s g w (cut g) (1+1/128) _ x
    intro z
    have h₁ := SqrtDigitCells.partner_cost hC s g budget
    have h₂ := caps g _ (SqrtAligned.closed hC s g) (by exact h₁.trans (by omega))
      (by simp [SqrtPrefix.bits]) z
    norm_num [SqrtPrefix.bits] at h₂ ⊢
    exact h₂
  · intro g x
    have small := SqrtAligned.small hC s g budget
    let d := a - SqrtAligned.cost hC s g
    have ht : SqrtAligned.cost hC s g ≤ a := by nlinarith
    have hd : 2*C ≤ d := by dsimp [d]; omega
    let f := SqrtDigitCap.density hC s g ht x A (cut g)
    have hf (u v) : 0≤f u v ∧ f u v ≤ 2^C := SqrtDensity.bounds _ 1 s A _ h _
    have cp : SqrtMixCaps.Capped (C:=C) (N:=C) d a f :=
      SqrtDigitCap.capped hC s g ht x A (cut g) h budget hd (129/128) (by norm_num) (by norm_num) (caps g)
    have hb : (2*C+1)*(2*C) ≤ d+1 := by
      dsimp [d]
      have hh : (2*C+1)*(2*C) + C ≤ 2048*C^2+4*C := by nlinarith
      omega
    have mix := SqrtMix.mixing (F := F) (by omega : 2≤C) hb (le_refl C)
      (by omega : C≤d) (Nat.sub_le ..) (by exact_mod_cast hq) f hf cp
    apply SqrtCellTest.covariance hC s g ht x (lift t) w (cut g) f (htest g.val) _ mix
    exact SqrtCellTest.agree hC s g ht x A _ h

theorem regular_at (j : ℕ) (hj : 8≤j) :
    SqrtReduction.RegularAt (SqrtPadding.scale 40 j) (2^j) := by
  let C := 2^j
  let k := SqrtPadding.scale 40 j
  have hc : 256≤C := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hj
  have eq : k = 2^40*C^2 := by simp only [k,C,SqrtPadding.scale,pow_add,pow_mul']
  have hk := SqrtPadding.large 40 j (by decide)
  have hq := (Family.q_bounds k (by omega)).1
  change k*k ≤ 2^Family.m k at hq
  rw [← Family.card_eq k (by omega)] at hq
  apply regular_mix hc
  · change 2048*C^2+4*C ≤ k-1+1
    have : C≤C^2 := by nlinarith
    rw [Nat.sub_add_cancel (by omega),eq]
    nlinarith
  · change 2^80*C^4 ≤ Fintype.card (Family.F k)
    refine LE.le.trans ?_ hq
    rw [eq]; ring_nf; rfl

theorem total_boolean : SqrtPadding.TheoremStatement :=
  SqrtReduction.scaled 40 8 (by decide) (by decide) regular_at

end
end OneWay.SquareRoot

end
section
/- OneWay.SqrtStatement -/

open Finset
theorem solution :
    ∃ B n₀ : ℕ, 0 < B ∧ ∀ n ≥ n₀,
    ∃ (f : Fin (2^n) → Fin (2^n) → Bool) (q : ℕ),
      q ≤ 2 + 12 * Nat.clog 2 n ∧
      (∃ (K : Type) (_ : Fintype K), Fintype.card K = 2^q ∧
        ∃ (send : Fin (2^n) → K → ℝ)
          (gate : Fin (2^n) → (K → ℝ) → (K → ℝ))
          (accept : Fin (2^n) → K → Bool),
          (∀ x, ∑ i, send x i ^ 2 = 1) ∧
          (∀ y (r s : ℝ) u v, gate y (fun i => r*u i+s*v i) =
             fun i => r*gate y u i + s*gate y v i) ∧
          (∀ y u, ∑ i, gate y u i ^ 2 = ∑ i, u i ^ 2) ∧
          ∀ x y, |(∑ i, if accept y i then gate y (send x) i ^ 2 else 0) -
            (if f x y then 1 else 0)| ≤ (1:ℝ)/3) ∧
      (∀ (c : ℕ) (Ω : Type) (_ : Fintype Ω)
        (p : Ω → ℝ) (enc : Ω → Fin (2^n) → Fin (2^c))
        (dec : Ω → Fin (2^c) → Fin (2^n) → Bool),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∀ x y, |(∑ i, p i * (if dec i (enc i x) y then 1 else 0)) -
          (if f x y then 1 else 0)| ≤ (1:ℝ)/3) →
        n ≤ B*c^2*Nat.clog 2 n) := by
  obtain ⟨B,n₀,hB,all⟩ := OneWay.SquareRoot.total_boolean
  refine ⟨B,n₀,hB,?_⟩
  intro n hn
  obtain ⟨f,q,hq,⟨K,kFin,card,Q,ok⟩,lower⟩ := all n hn
  refine ⟨f,q,hq,⟨K,kFin,card,Q.send,fun y => (Q.decode y).run,Q.accept,
    Q.normed,fun y => (Q.decode y).linear,fun y => (Q.decode y).preserves,ok⟩,?_⟩
  intro c Ω inst p enc dec hp mass correct
  exact lower c Ω ⟨⟨p,hp,mass⟩,fun i => ⟨enc i,dec i⟩⟩ correct

end
