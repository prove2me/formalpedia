-- Prove2me | solution 1 for BackreferenceMatching.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-02T07:00:22.043349+00:00
-- url     : https://prove2.me/submissions/962e7ea8-216f-4f95-b57b-2637cb38e6a4

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Definitions.hex_49.hex_54.Def_BackreferenceMatching_Languages
import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Count
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Find
import Definitions.hex_83.hex_64.Def_BackreferenceMatching_TextIndexWorkspace
import Definitions.hex_4d.hex_15.Def_BackreferenceMatching_RegularCopyJobs
import Theorems.hex_3d.hex_f5.Thm_BackreferenceMatching_SubstringIndex_ContextQueries_Native_prepare_base_native
import Theorems.hex_99.hex_2b.Thm_BackreferenceMatching_SubstringIndex_ContextQueries_Native_run_plan_native
import Theorems.hex_78.hex_f4.Thm_Lax808846Proofs_Simulation_compileProgram_runsTo
import Theorems.hex_f2.hex_d2.Thm_WordRAM_Functional_compile_word_list_evaluator

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-
The bounded IMP compiler is adapted from lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7. The functional list lemmas are adapted from yuvalyitz/treewidth-lax, revision b6743cf02087f552d8f023581f4718e68c42e444.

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

namespace BackreferenceMatching.RangeProduct
end BackreferenceMatching.RangeProduct
namespace BackreferenceMatching.Repetition.IndexRAM
end BackreferenceMatching.Repetition.IndexRAM

namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
end BackreferenceMatching.SubstringIndex.BoundaryHistory

-- VerifiedArraySupport
section

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

noncomputable section


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

section
namespace Lax808846Proofs.Imp

@[simp] theorem Bop.apply_add (m n : ℕ) : Bop.add.apply m n = m + n := rfl

@[simp] theorem Bop.apply_sub (m n : ℕ) : Bop.sub.apply m n = m - n := rfl

@[simp] theorem Bop.apply_mul (m n : ℕ) : Bop.mul.apply m n = m * n := rfl

@[simp] theorem Bop.apply_div (m n : ℕ) : Bop.div.apply m n = m / n := rfl

@[simp] theorem Bop.apply_and (m n : ℕ) : Bop.and.apply m n = Nat.land m n := rfl

@[simp] theorem Bop.apply_or (m n : ℕ) : Bop.or.apply m n = Nat.lor m n := rfl

@[simp] theorem Bop.apply_xor (m n : ℕ) : Bop.xor.apply m n = Nat.xor m n := rfl

@[simp] theorem Bop.apply_shiftl (m n : ℕ) : Bop.shiftl.apply m n = m * 2 ^ n := rfl

@[simp] theorem Bop.apply_shiftr (m n : ℕ) : Bop.shiftr.apply m n = m / 2 ^ n := rfl

@[simp] theorem Expr.add_def (e f : Expr) : Expr.add e f = .bin .add e f := rfl

@[simp] theorem Expr.sub_def (e f : Expr) : Expr.sub e f = .bin .sub e f := rfl

@[simp] theorem Expr.mul_def (e f : Expr) : Expr.mul e f = .bin .mul e f := rfl

@[simp] theorem Expr.div_def (e f : Expr) : Expr.div e f = .bin .div e f := rfl

@[simp] theorem Expr.and_def (e f : Expr) : Expr.and e f = .bin .and e f := rfl

@[simp] theorem Expr.or_def (e f : Expr) : Expr.or e f = .bin .or e f := rfl

@[simp] theorem Expr.xor_def (e f : Expr) : Expr.xor e f = .bin .xor e f := rfl

@[simp] theorem Expr.shiftl_def (e f : Expr) : Expr.shiftl e f = .bin .shiftl e f := rfl

@[simp] theorem Expr.shiftr_def (e f : Expr) : Expr.shiftr e f = .bin .shiftr e f := rfl

/-- The value of an expression, or `none` if an array is read out of
range. -/
def Expr.eval : Expr → Env → Option ℕ
  | lit n, _ => some n
  | var x, σ => some (σ.vars x)
  | get a i, σ => (i.eval σ).bind fun k => (σ.arrs a)[k]?
  | bin op e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => op.apply m n

/-- Whether a condition holds, or `none` if an array is read out of
range. -/
def Cond.eval : Cond → Env → Option Bool
  | eq e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => m == n
  | lt e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => decide (m < n)

/-- `BigStep c σ σ' k`: running `c` in `σ` terminates in `σ'` at cost
`k`. There is no derivation when an array is accessed out of range, so
such a program is stuck rather than continuing with a default value. -/
inductive BigStep : Com → Env → Env → ℕ → Prop
  /-- `skip` changes nothing. -/
  | skip {σ : Env} : BigStep .skip σ σ 1
  /-- An assignment evaluates its expression and updates the
  variable. -/
  | assign {σ : Env} {x : String} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.assign x e) σ (σ.setVar x v) (1 + e.size)
  /-- A store evaluates position and value and updates the array; it
  requires the position to be in range. -/
  | store {σ : Env} {a : String} {i e : Expr} {k v : ℕ}
      (hi : i.eval σ = some k) (he : e.eval σ = some v)
      (hk : k < (σ.arrs a).length) :
      BigStep (.store a i e) σ (σ.setArr a k v) (1 + i.size + e.size)
  /-- Costs of a sequence add up. -/
  | seq {c d : Com} {σ σ' σ'' : Env} {k k' : ℕ} :
      BigStep c σ σ' k → BigStep d σ' σ'' k' →
      BigStep (.seq c d) σ σ'' (k + k')
  /-- A conditional whose condition holds runs its first branch. -/
  | ite_true {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A conditional whose condition fails runs its second branch. -/
  | ite_false {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some false) (hd : BigStep d σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A loop whose condition holds runs its body once and then again. -/
  | while_true {b : Cond} {c : Com} {σ σ' σ'' : Env} {k k' : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k)
      (hw : BigStep (.while b c) σ' σ'' k') :
      BigStep (.while b c) σ σ'' (1 + b.size + k + k')
  /-- A loop whose condition fails does nothing. -/
  | while_false {b : Cond} {c : Com} {σ : Env} (hb : b.eval σ = some false) :
      BigStep (.while b c) σ σ (1 + b.size)
  /-- A read takes the next number off the input; there is no
  derivation once the input is exhausted, just as the machine halts on
  a read from an exhausted tape. -/
  | read {σ : Env} {x : String} {v : ℕ} {rest : List ℕ} (h : σ.inp = v :: rest) :
      BigStep (.read x) σ { σ.setVar x v with inp := rest } 1
  /-- A write appends the value of its expression to the output. -/
  | write {σ : Env} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size)

/-- The semantics is deterministic in both the final environment and
the cost: a command run in a given environment has at most one outcome.
So the cost of a terminating run is a function of the program and its
input, not a quantity the prover gets to choose. -/
theorem BigStep.unique {c : Com} {σ σ₁ σ₂ : Env} {k₁ k₂ : ℕ}
    (h₁ : BigStep c σ σ₁ k₁) (h₂ : BigStep c σ σ₂ k₂) : σ₁ = σ₂ ∧ k₁ = k₂ := by
  induction h₁ generalizing σ₂ k₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | assign h => cases h₂ with
    | assign h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  | store hi he _ => cases h₂ with
    | store hi' he' _ =>
      rw [hi] at hi'; rw [he] at he'; cases hi'; cases he'; exact ⟨rfl, rfl⟩
  | seq _ _ ih ih' => cases h₂ with
    | seq h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
  | ite_true hb _ ih => cases h₂ with
    | ite_true hb' h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | ite_false hb' _ => rw [hb] at hb'; exact absurd hb' (by simp)
  | ite_false hb _ ih => cases h₂ with
    | ite_true hb' _ => rw [hb] at hb'; exact absurd hb' (by simp)
    | ite_false hb' h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | while_true hb _ _ ih ih' => cases h₂ with
    | while_true hb' h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
    | while_false hb' => rw [hb] at hb'; exact absurd hb' (by simp)
  | while_false hb => cases h₂ with
    | while_true hb' _ _ => rw [hb] at hb'; exact absurd hb' (by simp)
    | while_false hb' => exact ⟨rfl, rfl⟩
  | read h => cases h₂ with
    | read h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  | write h => cases h₂ with
    | write h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩

end Lax808846Proofs.Imp
end

section
namespace Lax808846Proofs.Imp

theorem fit_eq_some {B v u : ℕ} : fit B v = some u ↔ u = v ∧ v < B := by
  constructor
  · intro h
    by_cases hv : v < B
    · rw [fit, if_pos hv] at h
      exact ⟨(Option.some.inj h).symm, hv⟩
    · rw [fit, if_neg hv] at h; exact absurd h (by simp)
  · rintro ⟨rfl, h⟩; rw [fit, if_pos h]

theorem fit_self {B v : ℕ} (h : v < B) : fit B v = some v := by rw [fit, if_pos h]

/-- Bounded evaluation is evaluation, and its value is below `B`. The
two halves are used separately and are stated separately below; they
are proved together because the induction needs both. -/
theorem Expr.eval_and_lt_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v ∧ v < B := by
  induction e generalizing v with
  | lit n =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | var x =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | get a i ih =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ih hk).1]; exact hu, hlt⟩
  | bin op e f ihe ihf =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ihe hm).1, (ihf hn).1]; rfl, hlt⟩

/-- Bounded evaluation is evaluation. -/
theorem Expr.eval_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v := (eval_and_lt_of_evalB h).1

/-- The value of a bounded evaluation is below the bound. -/
theorem Expr.lt_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : v < B := (eval_and_lt_of_evalB h).2

theorem Cond.eval_of_evalB {B : ℕ} {σ : Env} {b : Cond} {r : Bool}
    (h : b.evalB B σ = some r) : b.eval σ = some r := by
  cases b with
  | eq e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl
  | lt e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl

/-- A bounded derivation is a derivation: same final environment, same
cost. This is how functional correctness and cost, proved once against
the unbounded reference semantics, are available to a user who works
with the bounded one. -/
theorem BigStepB.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) : BigStep c σ σ' k := by
  induction h with
  | skip => exact .skip
  | assign h => exact .assign (Expr.eval_of_evalB h)
  | store hi he hk => exact .store (Expr.eval_of_evalB hi) (Expr.eval_of_evalB he) hk
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih => exact .ite_true (Cond.eval_of_evalB hb) ih
  | ite_false hb _ ih => exact .ite_false (Cond.eval_of_evalB hb) ih
  | while_true hb _ _ ih ih' => exact .while_true (Cond.eval_of_evalB hb) ih ih'
  | while_false hb => exact .while_false (Cond.eval_of_evalB hb)
  | read h => exact .read h
  | write h => exact .write (Expr.eval_of_evalB h)

/-- A run consumes the input tape, so a bound on it is preserved. -/
theorem BigStepB.inpBounded {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) (hσ : σ.InpBounded B) : σ'.InpBounded B := by
  induction h with
  | skip => exact hσ
  | assign _ => exact fun v hv => hσ v hv
  | store _ _ _ => exact fun v hv => hσ v hv
  | seq _ _ ih ih' => exact ih' (ih hσ)
  | ite_true _ _ ih => exact ih hσ
  | ite_false _ _ ih => exact ih hσ
  | while_true _ _ _ ih ih' => exact ih' (ih hσ)
  | while_false _ => exact hσ
  | read h =>
      intro v hv
      refine hσ v ?_
      rw [h]
      exact List.mem_cons_of_mem _ hv
  | write _ => exact fun v hv => hσ v hv

/-- The initial environment inherits the bound from the input word. -/
theorem initEnv_inpBounded {B : ℕ} (ext : String → ℕ) {x : List ℕ}
    (hx : ∀ v ∈ x, v < B) : (initEnv ext x).InpBounded B := hx

end Lax808846Proofs.Imp
end

section
namespace Lax808846Proofs.Compile

open Lax808846.Ram Lax808846Proofs.Imp

/-- The cell holding entry `i` of the array `a`. -/
def Layout.arrAddr (L : Layout) (a : String) (i : ℕ) : ℕ :=
  L.arrBase a + L.arrays.length * i

/-- The two cells above the nesting depth are addressable too: they are
the ones a lowered operator uses. -/
theorem Layout.temps_add_one_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) :
    L.temps + 1 < 2 ^ w := by
  have hs := h.span
  simp only [Layout.span] at hs
  omega

theorem Layout.lt_two_pow_of_lt_temps {L : Layout} {B w d : ℕ} (h : L.FitsWords B w)
    (hd : d < L.temps) : d < 2 ^ w := by
  have := L.temps_add_one_lt_two_pow h
  omega

theorem Layout.varAddr_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) {x : String}
    (hx : x ∈ L.scalars) : L.varAddr x < 2 ^ w := by
  have hidx : L.scalars.idxOf x < L.scalars.length := List.idxOf_lt_length_of_mem hx
  have hs := h.span
  simp only [Layout.span] at hs
  simp only [Layout.varAddr]
  omega

/-- The number of arrays is a word: it is the stride the index code
multiplies by. -/
theorem Layout.arrays_length_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) :
    L.arrays.length < 2 ^ w := by
  have hs := h.span
  have h1 : 1 ≤ B := le_of_lt h.one_lt
  have hmul : L.arrays.length * 1 ≤ L.arrays.length * B := Nat.mul_le_mul_left _ h1
  simp only [Layout.span] at hs
  omega

theorem Layout.arrBase_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) {a : String}
    (ha : a ∈ L.arrays) : L.arrBase a < 2 ^ w := by
  have hidx : L.arrays.idxOf a < L.arrays.length := List.idxOf_lt_length_of_mem ha
  have h1 : 1 ≤ B := le_of_lt h.one_lt
  have hmul : L.arrays.length * 1 ≤ L.arrays.length * B := Nat.mul_le_mul_left _ h1
  have hs := h.span
  simp only [Layout.span] at hs
  simp only [Layout.arrBase]
  omega

theorem Layout.arrAddr_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) {a : String}
    (ha : a ∈ L.arrays) {k : ℕ} (hk : k < B) : L.arrAddr a k < 2 ^ w := by
  have hidx : L.arrays.idxOf a < L.arrays.length := List.idxOf_lt_length_of_mem ha
  have hmul : L.arrays.length * (k + 1) ≤ L.arrays.length * B := Nat.mul_le_mul_left _ hk
  have hexp : L.arrays.length * (k + 1) = L.arrays.length * k + L.arrays.length := by ring
  have hs := h.span
  simp only [Layout.span] at hs
  simp only [Layout.arrAddr, Layout.arrBase]
  omega

theorem Layout.mul_le_arrAddr (L : Layout) (a : String) (k : ℕ) :
    L.arrays.length * k ≤ L.arrAddr a k := by
  simp only [Layout.arrAddr]; omega

@[simp] theorem binCode_length (op : Bop) (d : ℕ) : (binCode op d).length = binLen op := by
  cases op <;> rfl

theorem binLen_le_four (op : Bop) : binLen op ≤ 4 := by cases op <;> simp [binLen]

theorem Expr.ok_lit (L : Layout) (n d : ℕ) : Expr.Ok L (.lit n) d := by
  simp [Expr.Ok]

theorem Cond.ok_iff (L : Layout) (b : Cond) (d : ℕ) :
    Cond.Ok L b d ↔ Expr.Ok L (condExpr b) d := by
  simp [Cond.Ok]

theorem Com.ok_skip (L : Layout) : Com.Ok L .skip := by
  simp [Com.Ok]

@[simp] theorem idxCode_length (L : Layout) (a : String) (d : ℕ) :
    (L.idxCode a d).length = L.idxLen := by
  simp [Layout.idxCode, Layout.idxLen]

@[simp] theorem compileExpr_length (L : Layout) (e : Expr) (d : ℕ) :
    (compileExpr L e d).length = esize L e := by
  induction e generalizing d with
  | lit n => simp [compileExpr, esize]
  | var x => simp [compileExpr, esize]
  | get a i ih => simp [compileExpr, esize, ih]; omega
  | bin op e f ihe ihf => simp [compileExpr, esize, ihe, ihf]; omega

@[simp] theorem compileCond_length (L : Layout) (b : Cond) (d : ℕ) :
    (compileCond L b d).length = bsize L b := by
  simp [compileCond, bsize]

@[simp] theorem compile_length (L : Layout) (c : Com) (a : ℕ) :
    (compile L c a).length = size L c := by
  induction c generalizing a with
  | skip => simp [compile, size]
  | assign x e => simp [compile, size]
  | store x i e => simp [compile, size]; omega
  | seq c d ihc ihd => simp [compile, size, ihc, ihd]
  | ite b c d ihc ihd => simp [compile, size, ihc, ihd]; omega
  | «while» b c ih => simp [compile, size, ih]; omega
  | read x => simp [compile, size]
  | write e => simp [compile, size]

theorem index_inj {q ja jb i j : ℕ} (hja : ja < q) (hjb : jb < q)
    (h : ja + q * i = jb + q * j) : ja = jb ∧ i = j := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hja
  refine ⟨?_, ?_⟩
  · have := congrArg (· % q) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] using this
  · have := congrArg (· / q) h
    simpa [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hja, Nat.div_eq_of_lt hjb] using this

theorem temps_le_varAddr (L : Layout) (x : String) : L.temps + 2 ≤ L.varAddr x :=
  Nat.le_add_right _ _

theorem varAddr_lt (L : Layout) {x : String} (h : x ∈ L.scalars) :
    L.varAddr x < L.temps + 2 + L.scalars.length :=
  Nat.add_lt_add_left (List.idxOf_lt_length_of_mem h) _

theorem le_arrAddr (L : Layout) (a : String) (i : ℕ) :
    L.temps + 2 + L.scalars.length ≤ L.arrAddr a i :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem temps_le_arrAddr (L : Layout) (a : String) (i : ℕ) :
    L.temps + 2 ≤ L.arrAddr a i :=
  Nat.le_trans (Nat.le_add_right _ _) (le_arrAddr L a i)

theorem varAddr_inj (L : Layout) {x y : String} (hx : x ∈ L.scalars) (hy : y ∈ L.scalars)
    (h : L.varAddr x = L.varAddr y) : x = y := by
  have hx' := List.idxOf_lt_length_of_mem hx
  have hy' := List.idxOf_lt_length_of_mem hy
  have : L.scalars.idxOf x = L.scalars.idxOf y := by
    simp only [Layout.varAddr] at h; omega
  calc x = L.scalars[L.scalars.idxOf x] := (List.getElem_idxOf hx').symm
    _ = L.scalars[L.scalars.idxOf y]'(by omega) := by simp [this]
    _ = y := List.getElem_idxOf hy'

theorem arrAddr_inj (L : Layout) {a b : String} {i j : ℕ} (ha : a ∈ L.arrays)
    (hb : b ∈ L.arrays) (h : L.arrAddr a i = L.arrAddr b j) : a = b ∧ i = j := by
  have ha' := List.idxOf_lt_length_of_mem ha
  have hb' := List.idxOf_lt_length_of_mem hb
  have h' : L.arrays.idxOf a + L.arrays.length * i = L.arrays.idxOf b + L.arrays.length * j := by
    simp only [Layout.arrAddr, Layout.arrBase] at h; omega
  obtain ⟨hidx, hij⟩ := index_inj ha' hb' h'
  refine ⟨?_, hij⟩
  calc a = L.arrays[L.arrays.idxOf a] := (List.getElem_idxOf ha').symm
    _ = L.arrays[L.arrays.idxOf b]'(by omega) := by simp [hidx]
    _ = b := List.getElem_idxOf hb'

theorem varAddr_ne_arrAddr (L : Layout) {x a : String} (hx : x ∈ L.scalars) (i : ℕ) :
    L.varAddr x ≠ L.arrAddr a i := by
  have := varAddr_lt L hx
  have := le_arrAddr L a i
  omega

theorem condExpr_evalB {B : ℕ} {b : Cond} {σ : Env} {r : Bool} (hB : 1 < B)
    (h : b.evalB B σ = some r) :
    ∃ v, (condExpr b).evalB B σ = some v ∧ (v = 0 ↔ r = true) := by
  cases b with
  | eq e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      have hmB := Expr.lt_of_evalB hm
      have hnB := Expr.lt_of_evalB hn
      have h1 : (Expr.bin Bop.sub e f).evalB B σ = some (m - n) := by
        show ((e.evalB B σ).bind fun p => (f.evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
          = some (m - n)
        rw [hm, hn]
        exact fit_self (show m - n < B by omega)
      have h2 : (Expr.bin Bop.sub f e).evalB B σ = some (n - m) := by
        show ((f.evalB B σ).bind fun p => (e.evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
          = some (n - m)
        rw [hm, hn]
        exact fit_self (show n - m < B by omega)
      refine ⟨(m - n) + (n - m), ?_, by simp only [beq_iff_eq]; omega⟩
      show ((Expr.bin Bop.sub e f).evalB B σ).bind
          (fun p => ((Expr.bin Bop.sub f e).evalB B σ).bind fun q => fit B (Bop.add.apply p q))
        = some ((m - n) + (n - m))
      rw [h1, h2]
      exact fit_self (show (m - n) + (n - m) < B by omega)
  | lt e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      have hmB := Expr.lt_of_evalB hm
      have hnB := Expr.lt_of_evalB hn
      have h2 : (Expr.bin Bop.sub f e).evalB B σ = some (n - m) := by
        show ((f.evalB B σ).bind fun p => (e.evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
          = some (n - m)
        rw [hm, hn]
        exact fit_self (show n - m < B by omega)
      refine ⟨1 - (n - m), ?_, by simp only [decide_eq_true_eq]; omega⟩
      show (fit B 1).bind
          (fun p => ((Expr.bin Bop.sub f e).evalB B σ).bind fun q => fit B (Bop.sub.apply p q))
        = some (1 - (n - m))
      rw [fit_self hB, h2]
      exact fit_self (show 1 - (n - m) < B by omega)

end Lax808846Proofs.Compile
end

section
namespace Lax808846Proofs.Machine

open Lax808846.Ram

/-- There is at least one word. -/
theorem two_pow_pos (w : ℕ) : 0 < 2 ^ w := by positivity

theorem setCell_eq (w : ℕ) (m : ℕ → ℕ) (a v b : ℕ) :
    setCell w m a v b = if b = a % 2 ^ w then v % 2 ^ w else m b := rfl

/-- Writing a word to a cell whose address is a word is an ordinary
update. -/
theorem setCell_self {w a v : ℕ} (m : ℕ → ℕ) (ha : a < 2 ^ w) (hv : v < 2 ^ w) :
    setCell w m a v a = v := by
  rw [setCell_eq, Nat.mod_eq_of_lt ha, if_pos rfl, Nat.mod_eq_of_lt hv]

/-- Reading back a cell just written, without a bound on the value: the
truncation is what remains. -/
theorem setCell_self_mod {w a : ℕ} (m : ℕ → ℕ) (v : ℕ) (ha : a < 2 ^ w) :
    setCell w m a v a = v % 2 ^ w := by
  rw [setCell_eq, Nat.mod_eq_of_lt ha, if_pos rfl]

/-- A write to a word address leaves every other cell alone. -/
theorem setCell_of_ne {w a b : ℕ} (m : ℕ → ℕ) (v : ℕ) (ha : a < 2 ^ w) (hb : b ≠ a) :
    setCell w m a v b = m b := by
  rw [setCell_eq, Nat.mod_eq_of_lt ha, if_neg hb]

theorem effect_set (w a n : ℕ) (s : State) :
    (Instr.set a n).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a n } := rfl

theorem effect_load_eq (w a b : ℕ) (s : State) :
    (Instr.load a b).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (s.mem (b % 2 ^ w) % 2 ^ w)) } := rfl

/-- Indirect read through a cell whose address, and whose contents, are
words. -/
theorem effect_load {w a b : ℕ} {s : State} (hb : b < 2 ^ w) (hm : s.mem b < 2 ^ w) :
    (Instr.load a b).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem (s.mem b)) } := by
  rw [effect_load_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hm]

theorem effect_store_eq (w a b : ℕ) (s : State) :
    (Instr.store a b).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem (s.mem (a % 2 ^ w)) (s.mem (b % 2 ^ w)) } := rfl

/-- Indirect write through a cell whose address is a word. -/
theorem effect_store {w a b : ℕ} {s : State} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (Instr.store a b).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem (s.mem a) (s.mem b) } := by
  rw [effect_store_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem effect_add_eq (w a b c : ℕ) (s : State) :
    (Instr.add a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) + s.mem (c % 2 ^ w)) } := rfl

theorem effect_add {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.add a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b + s.mem c) } := by
  rw [effect_add_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_sub_eq (w a b c : ℕ) (s : State) :
    (Instr.sub a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) - s.mem (c % 2 ^ w)) } := rfl

theorem effect_sub {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.sub a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b - s.mem c) } := by
  rw [effect_sub_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_mul_eq (w a b c : ℕ) (s : State) :
    (Instr.mul a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * s.mem (c % 2 ^ w)) } := rfl

theorem effect_mul {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.mul a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b * s.mem c) } := by
  rw [effect_mul_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_div_eq (w a b c : ℕ) (s : State) :
    (Instr.div a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) / s.mem (c % 2 ^ w)) } := rfl

theorem effect_div {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.div a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (s.mem b / s.mem c) } := by
  rw [effect_div_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_and_eq (w a b c : ℕ) (s : State) :
    (Instr.and a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (Nat.land (s.mem (b % 2 ^ w)) (s.mem (c % 2 ^ w))) } := rfl

theorem effect_and {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.and a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (Nat.land (s.mem b) (s.mem c)) } := by
  rw [effect_and_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_shiftl_eq (w a b c : ℕ) (s : State) :
    (Instr.shiftl a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem (b % 2 ^ w) * 2 ^ s.mem (c % 2 ^ w)) } := rfl

theorem effect_shiftl {w a b c : ℕ} {s : State} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    (Instr.shiftl a b c).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (s.mem b * 2 ^ s.mem c) } := by
  rw [effect_shiftl_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem effect_not_eq (w a b : ℕ) (s : State) :
    (Instr.not a b).effect w s =
      some
        { s with
          pc := s.pc + 1
          mem := setCell w s.mem a (2 ^ w - 1 - s.mem (b % 2 ^ w)) } := rfl

theorem effect_not {w a b : ℕ} {s : State} (hb : b < 2 ^ w) :
    (Instr.not a b).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (2 ^ w - 1 - s.mem b) } := by
  rw [effect_not_eq, Nat.mod_eq_of_lt hb]

theorem effect_jump (w l : ℕ) (s : State) :
    (Instr.jump l).effect w s = some { s with pc := l } := rfl

theorem effect_jzero_eq (w a l : ℕ) (s : State) :
    (Instr.jzero a l).effect w s =
      some { s with pc := if s.mem (a % 2 ^ w) = 0 then l else s.pc + 1 } := rfl

theorem effect_jzero {w a l : ℕ} {s : State} (ha : a < 2 ^ w) :
    (Instr.jzero a l).effect w s =
      some { s with pc := if s.mem a = 0 then l else s.pc + 1 } := by
  rw [effect_jzero_eq, Nat.mod_eq_of_lt ha]

theorem effect_jeof (w l : ℕ) (s : State) :
    (Instr.jeof l).effect w s =
      some { s with pc := if s.inp.isEmpty then l else s.pc + 1 } := rfl

theorem effect_inputLength (w a : ℕ) (s : State) :
    (Instr.inputLength a).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a s.input.length } := rfl

theorem effect_inputLoad_eq (w a b : ℕ) (s : State) :
    (Instr.inputLoad a b).effect w s =
      some { s with
        pc := s.pc + 1
        mem := setCell w s.mem a (s.input[s.mem (b % 2 ^ w) % 2 ^ w]?.getD 0) } := rfl

theorem effect_inputLoad {w a b : ℕ} {s : State}
    (hb : b < 2 ^ w) (hm : s.mem b < 2 ^ w) :
    (Instr.inputLoad a b).effect w s =
      some { s with
        pc := s.pc + 1
        mem := setCell w s.mem a (s.input[s.mem b]?.getD 0) } := by
  rw [effect_inputLoad_eq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hm]

theorem effect_halt (w : ℕ) (s : State) : Instr.halt.effect w s = none := rfl

theorem effect_write_eq (w a : ℕ) (s : State) :
    (Instr.write a).effect w s =
      some { s with pc := s.pc + 1, out := s.out ++ [s.mem (a % 2 ^ w) % 2 ^ w] } := rfl

theorem effect_write {w a : ℕ} {s : State} (ha : a < 2 ^ w) (hv : s.mem a < 2 ^ w) :
    (Instr.write a).effect w s =
      some { s with pc := s.pc + 1, out := s.out ++ [s.mem a] } := by
  rw [effect_write_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv]

theorem effect_read_eq (w a : ℕ) (s : State) :
    (Instr.read a).effect w s =
      s.inp.head?.map fun v =>
        { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := s.inp.tail } := rfl

theorem effect_read {w : ℕ} {s : State} {v : ℕ} {rest : List ℕ} (a : ℕ)
    (h : s.inp = v :: rest) :
    (Instr.read a).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a v, inp := rest } := by
  rw [effect_read_eq, h]; rfl

theorem step_eq (w : ℕ) (p : Program) (s : State) :
    step w p s = p[s.pc]?.bind fun i => i.effect w s := rfl

@[simp] theorem run_zero (w : ℕ) (p : Program) (s : State) : run w p 0 s = some s := rfl

theorem run_succ (w : ℕ) (p : Program) (t : ℕ) (s : State) :
    run w p (t + 1) s = (step w p s).bind (run w p t) := rfl

theorem run_add (w : ℕ) (p : Program) (t t' : ℕ) (s : State) :
    run w p (t + t') s = (run w p t s).bind (run w p t') := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
      rw [Nat.succ_add, run_succ, run_succ]
      cases h : step w p s with
      | none => simp
      | some s₁ => simpa using ih s₁

/-- Runs compose: `t₁` steps to `s₁` and then `t₂` steps to `s₂`. -/
theorem run_trans {w : ℕ} {p : Program} {t₁ t₂ : ℕ} {s s₁ s₂ : State}
    (h₁ : run w p t₁ s = some s₁) (h₂ : run w p t₂ s₁ = some s₂) :
    run w p (t₁ + t₂) s = some s₂ := by
  rw [run_add, h₁]; exact h₂

/-- One step, when the instruction at the program counter is known. -/
theorem run_one {w : ℕ} {p : Program} {s : State} {ins : Instr} (h : p[s.pc]? = some ins) :
    run w p 1 s = ins.effect w s := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ, step_eq, h]
  show (ins.effect w s).bind (run w p 0) = ins.effect w s
  cases ins.effect w s <;> rfl

/-- The original instruction subset, also allowing `jeof`: these
instructions can inspect the remaining tape but never the input array. -/
def IgnoresInputArray : Instr → Prop
  | .inputLength _ => False
  | .inputLoad _ _ => False
  | _ => True

/-- For every instruction in the original subset, replacing only the
new input-array field commutes with instruction execution. -/
theorem effect_replace_input {w : ℕ} {i : Instr} (h : IgnoresInputArray i)
    (s : State) (x : List ℕ) :
    i.effect w { s with input := x } =
      (i.effect w s).map (fun t => { t with input := x }) := by
  cases i <;> simp only [IgnoresInputArray] at h
  all_goals first
  | contradiction
  | rfl
  | simp only [effect_read_eq, Option.map_map]; rfl

/-- A program without `inputLength` and `inputLoad` has exactly the
same transition behavior after replacing the original input array. -/
theorem step_replace_input {w : ℕ} {p : Program}
    (hp : ∀ i ∈ p, IgnoresInputArray i) (s : State) (x : List ℕ) :
    step w p { s with input := x } =
      (step w p s).map (fun t => { t with input := x }) := by
  rw [step_eq, step_eq]
  cases hi : p[s.pc]? with
  | none => rfl
  | some i =>
      simpa [hi] using effect_replace_input (w := w) (hp i (List.mem_of_getElem? hi)) s x

/-- The added input-array field is a conservative extension for the
original instruction subset: every successful-transition count gives
the same counter, memory, remaining tape, output, and termination result. -/
theorem run_replace_input {w : ℕ} {p : Program}
    (hp : ∀ i ∈ p, IgnoresInputArray i) (k : ℕ) (s : State) (x : List ℕ) :
    run w p k { s with input := x } =
      (run w p k s).map (fun t => { t with input := x }) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      rw [run_succ, run_succ, step_replace_input hp]
      cases hs : step w p s with
      | none => rfl
      | some t => simpa [hs] using ih t

/-- A successful instruction preserves the original read-only input. -/
theorem effect_input {w : ℕ} {i : Instr} {s s' : State}
    (h : i.effect w s = some s') : s'.input = s.input := by
  cases i <;> simp only [effect_set, effect_load_eq, effect_store_eq, effect_add_eq,
    effect_sub_eq, effect_mul_eq, effect_div_eq, effect_and_eq, effect_shiftl_eq,
    effect_not_eq, effect_jump, effect_jzero_eq, effect_jeof, effect_inputLength,
    effect_inputLoad_eq, effect_halt, effect_read_eq, effect_write_eq] at h
  all_goals try { cases h <;> rfl }
  cases hs : s.inp.head? with
  | none => simp [hs] at h
  | some v =>
      simp only [hs, Option.map_some] at h
      cases h
      rfl

/-- Every successful transition preserves the original read-only input. -/
theorem step_input {w : ℕ} {p : Program} {s s' : State}
    (h : step w p s = some s') : s'.input = s.input := by
  rw [step_eq] at h
  cases hp : p[s.pc]? with
  | none => simp [hp] at h
  | some i => exact effect_input (by simpa [hp] using h)

/-- Sequential reads, jumps, and writes cannot change indexed input. -/
theorem run_input {w k : ℕ} {p : Program} {s s' : State}
    (h : run w p k s = some s') : s'.input = s.input := by
  induction k generalizing s with
  | zero => cases h; rfl
  | succ k ih =>
      rw [run_succ] at h
      cases hs : step w p s with
      | none => simp [hs] at h
      | some t => exact (ih (by simpa [hs] using h)).trans (step_input hs)

/-- Out-of-range instruction fetch terminates without a charge. -/
theorem step_none_of_length_le {w : ℕ} {p : Program} {s : State}
    (h : p.length ≤ s.pc) : step w p s = none := by
  rw [step_eq, List.getElem?_eq_none (by omega)]
  rfl

theorem terminalCost_eq (p : Program) (s : State) :
    terminalCost p s = if s.pc < p.length then 1 else 0 := rfl

/-- A fetched instruction costs one when it terminates. -/
theorem terminalCost_of_getElem? {p : Program} {s : State} {i : Instr}
    (h : p[s.pc]? = some i) : terminalCost p s = 1 := by
  rw [terminalCost_eq, if_pos]
  exact List.getElem?_eq_some_iff.mp h |>.1

/-- A terminal state cannot make any further successful transition. -/
theorem run_succ_of_terminal {w : ℕ} {p : Program} {s : State}
    (h : step w p s = none) (k : ℕ) : run w p (k + 1) s = none := by
  rw [run_succ, h]; rfl

/-- Determinism fixes both the terminal state and successful-transition
count, regardless of the proposed bounds. -/
theorem terminal_run_unique {w k k' : ℕ} {p : Program} {s t t' : State}
    (h : run w p k s = some t) (ht : step w p t = none)
    (h' : run w p k' s = some t') (ht' : step w p t' = none) :
    k = k' ∧ t = t' := by
  induction k generalizing s k' with
  | zero =>
      have heq : s = t := Option.some.inj h
      subst t
      cases k' with
      | zero => exact ⟨rfl, Option.some.inj h'⟩
      | succ k' => rw [run_succ_of_terminal ht] at h'; contradiction
  | succ k ih =>
      cases k' with
      | zero =>
          have heq : s = t' := Option.some.inj h'
          subst t'
          rw [run_succ_of_terminal ht'] at h
          contradiction
      | succ k' =>
          rw [run_succ] at h h'
          cases hs : step w p s with
          | none => simp [hs] at h
          | some u =>
              obtain ⟨hk, heq⟩ := ih (by simpa [hs] using h) (by simpa [hs] using h')
              exact ⟨congrArg Nat.succ hk, heq⟩

/-- A terminating program has a unique complete output and exact charged time. -/
theorem runsTo_unique {w t t' : ℕ} {p : Program} {x y y' : List ℕ}
    (h : RunsTo w p x y t) (h' : RunsTo w p x y' t') : y = y' ∧ t = t' := by
  obtain ⟨k, s, hr, hs, hy, ht⟩ := h
  obtain ⟨k', s', hr', hs', hy', ht'⟩ := h'
  obtain ⟨rfl, rfl⟩ := terminal_run_unique hr hs hr' hs'
  exact ⟨hy.symm.trans hy', ht.trans ht'.symm⟩

#guard (List.range 40).all fun a => (List.range 40).all fun b =>
  (a ||| b) = a + (b - (a &&& b))

#guard (List.range 40).all fun a => (List.range 40).all fun b =>
  (a ^^^ b) = (a + (b - (a &&& b))) - (a &&& b)

#guard (List.range 12).all fun w => (List.range 24).all fun n =>
  (List.range 40).all fun a => decide (2 ^ w ≤ a) || (a / (2 ^ n % 2 ^ w) = a / 2 ^ n)

/-- Addition splits into the disjunction and the conjunction: a bit
present in both operands is carried by exactly one of them. -/
theorem add_eq_lor_add_land (a b : ℕ) : a + b = (a ||| b) + (a &&& b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have ihh := ih (a / 2) (Nat.div_lt_self ha (by norm_num)) (b / 2)
        have hor : 2 * (a / 2 ||| b / 2) + (a ||| b) % 2 = a ||| b := by
          rw [← Nat.or_div_two]; exact Nat.div_add_mod _ 2
        have hand : 2 * (a / 2 &&& b / 2) + (a &&& b) % 2 = a &&& b := by
          rw [← Nat.and_div_two]; exact Nat.div_add_mod _ 2
        have ha2 := Nat.div_add_mod a 2
        have hb2 := Nat.div_add_mod b 2
        have h1 : ((a ||| b) % 2 = 1) ↔ (a % 2 = 1 ∨ b % 2 = 1) := Nat.or_mod_two_eq_one
        have h2 : ((a &&& b) % 2 = 1) ↔ (a % 2 = 1 ∧ b % 2 = 1) := Nat.and_mod_two_eq_one
        have h3 := Nat.mod_two_eq_zero_or_one (a ||| b)
        have h4 := Nat.mod_two_eq_zero_or_one (a &&& b)
        have h5 := Nat.mod_two_eq_zero_or_one a
        have h6 := Nat.mod_two_eq_zero_or_one b
        omega

theorem land_le_left (a b : ℕ) : Nat.land a b ≤ a := Nat.and_le_left

theorem land_le_right (a b : ℕ) : Nat.land a b ≤ b := Nat.and_le_right

theorem lor_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Nat.lor a b < 2 ^ n := Nat.or_lt_two_pow ha hb

/-- **Disjunction from `and`, `sub` and `add`.** This is the three
instruction block `and t b c; sub t c t; add a b t` of the concept's
notes, read as an equation. -/
theorem lor_eq_add_sub_land (a b : ℕ) : Nat.lor a b = a + (b - Nat.land a b) := by
  have hland : (a &&& b) = Nat.land a b := rfl
  have hlor : (a ||| b) = Nat.lor a b := rfl
  have h := add_eq_lor_add_land a b
  have hb : a &&& b ≤ b := Nat.and_le_right
  rw [hland, hlor] at h
  rw [hland] at hb
  omega

/-- Exclusive or is the disjunction minus the conjunction. -/
theorem xor_add_land (a b : ℕ) : (a ^^^ b) + (a &&& b) = a ||| b := by
  have hdisj : (a ^^^ b) &&& (a &&& b) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases Nat.testBit a i <;> cases Nat.testBit b i <;> simp
  have hor : ((a ^^^ b) ||| (a &&& b)) = a ||| b := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases Nat.testBit a i <;> cases Nat.testBit b i <;> simp
  rw [add_eq_lor_add_land, hdisj, hor, Nat.add_zero]

/-- **Exclusive or from `and`, `sub` and `add`.** This is the four
instruction block `and t b c; sub u c t; add u b u; sub a u t` of the
concept's notes, read as an equation. -/
theorem xor_eq_sub_add_sub_land (a b : ℕ) :
    Nat.xor a b = (a + (b - Nat.land a b)) - Nat.land a b := by
  have hland : (a &&& b) = Nat.land a b := rfl
  have hlor : (a ||| b) = Nat.lor a b := rfl
  have hxor : (a ^^^ b) = Nat.xor a b := rfl
  have h := xor_add_land a b
  rw [hland, hlor, hxor] at h
  have h' := lor_eq_add_sub_land a b
  omega

/-- **The right shift from `set`, `shiftl` and `div`.** A shift
distance of `w` or more truncates the shifted power of two to zero, and
division by zero is zero — which is what the shift of a word by that
distance is anyway, so the block `set t 1; shiftl t t c; div a b t`
computes the right shift at every distance, not only the ones below the
word length. -/
theorem div_two_pow_mod_two_pow {a w : ℕ} (n : ℕ) (ha : a < 2 ^ w) :
    a / (2 ^ n % 2 ^ w) = a / 2 ^ n := by
  rcases lt_or_ge n w with hn | hn
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn)]
  · obtain ⟨k, hk⟩ := pow_dvd_pow 2 hn
    have hle : 2 ^ w ≤ 2 ^ w * k := by
      rw [← hk]; exact Nat.pow_le_pow_right (by norm_num) hn
    rw [hk, Nat.mul_mod_right, Nat.div_zero, Nat.div_eq_of_lt (lt_of_lt_of_le ha hle)]

/-- The program `p` contains the block `q` at address `a`. -/
def Fits (p : Program) (a : ℕ) (q : Program) : Prop :=
  ∀ i, i < q.length → p[a + i]? = q[i]?

theorem Fits.head {p : Program} {a : ℕ} {ins : Instr} {q : Program}
    (h : Fits p a (ins :: q)) : p[a]? = some ins := by
  simpa using h 0 (by simp)

theorem fits_append {p : Program} {a : ℕ} {q r : Program} :
    Fits p a (q ++ r) ↔ Fits p a q ∧ Fits p (a + q.length) r := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem?_append_left hi] at this
    · have := h (q.length + i) (by simp; omega)
      rw [List.getElem?_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    rcases lt_or_ge i q.length with hlt | hge
    · rw [List.getElem?_append_left hlt]; exact h₁ i hlt
    · rw [List.getElem?_append_right hge]
      have := h₂ (i - q.length) (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' hge] at this

theorem Fits.congr {p : Program} {a a' : ℕ} {q : Program} (h : Fits p a q) (ha : a = a') :
    Fits p a' q := ha ▸ h

theorem fits_singleton {p : Program} {a : ℕ} {ins : Instr} :
    Fits p a [ins] ↔ p[a]? = some ins := by
  constructor
  · exact fun h => h.head
  · intro h i hi
    have : i = 0 := by simp at hi; omega
    subst this
    simpa using h

theorem fits_self (q r : Program) : Fits (q ++ r) 0 q := by
  intro i hi
  simpa using List.getElem?_append_left (l₂ := r) hi

end Lax808846Proofs.Machine
end

section
namespace Lax808846Proofs.Simulation

open Lax808846.Ram Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Machine

/-- The machine state `s` represents the environment `σ`. -/
structure Represents (L : Layout) (σ : Env) (s : State) : Prop where
  /-- Every scalar of the layout is in its cell. -/
  vars : ∀ x ∈ L.scalars, s.mem (L.varAddr x) = σ.vars x
  /-- Every array entry within the array's length is in its cell. -/
  arrs : ∀ a ∈ L.arrays, ∀ i, i < (σ.arrs a).length →
    s.mem (L.arrAddr a i) = (σ.arrs a).getD i 0
  /-- The input tapes agree. -/
  inp : s.inp = σ.inp
  /-- The output tapes agree. -/
  out : s.out = σ.out

/-- The straight-line block laid out at `s.pc` gets from `s` to `s'` at
word length `w`. `len` is its length and `d` the first temporary it is
allowed to touch. -/
structure Reaches (w : ℕ) (p : Program) (L : Layout) (d len : ℕ) (s s' : State) : Prop where
  /-- It takes at most as many steps as the block has instructions. -/
  steps : ∃ t ≤ len, run w p t s = some s'
  /-- It falls through to the instruction just past the block. -/
  pc : s'.pc = s.pc + len
  /-- It does not touch the input tape. -/
  inp : s'.inp = s.inp
  /-- It does not touch the output tape. -/
  out : s'.out = s.out
  /-- It writes only to the temporaries from `d` up to `L.temps + 1`. -/
  frame : ∀ i, i < d ∨ L.temps + 2 ≤ i → s'.mem i = s.mem i

theorem Reaches.trans {w p L d d' l₁ l₂ s s₁ s₂}
    (h₁ : Reaches w p L d l₁ s s₁) (h₂ : Reaches w p L d' l₂ s₁ s₂) (hd : d ≤ d') :
    Reaches w p L d (l₁ + l₂) s s₂ where
  steps := by
    obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
    obtain ⟨t₂, ht₂, hr₂⟩ := h₂.steps
    exact ⟨t₁ + t₂, by omega, run_trans hr₁ hr₂⟩
  pc := by rw [h₂.pc, h₁.pc]; omega
  inp := by rw [h₂.inp, h₁.inp]
  out := by rw [h₂.out, h₁.out]
  frame i hi := by
    rw [h₂.frame i (by omega), h₁.frame i hi]

/-- The length of a block is only ever needed up to arithmetic. -/
theorem Reaches.congr {w p L d l l' s s'} (h : Reaches w p L d l s s') (hl : l = l') :
    Reaches w p L d l' s s' := hl ▸ h

/-- The empty block. -/
theorem reaches_nil (w : ℕ) (p : Program) (L : Layout) (d : ℕ) (s : State) :
    Reaches w p L d 0 s s :=
  ⟨⟨0, le_refl 0, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- **The workhorse.** Every instruction the compiler emits inside a
straight-line block writes one cell, and that cell is a temporary: at or
above the depth the block owns, and at most `L.temps + 1`. -/
theorem reaches_write {w : ℕ} {p : Program} {L : Layout} {d a v : ℕ} {s : State} {ins : Instr}
    (hf : p[s.pc]? = some ins)
    (he : ins.effect w s = some { s with pc := s.pc + 1, mem := setCell w s.mem a v })
    (haw : a < 2 ^ w) (hlo : d ≤ a) (hhi : a ≤ L.temps + 1) :
    ∃ s', Reaches w p L d 1 s s' ∧ s'.mem = setCell w s.mem a v ∧ s'.pc = s.pc + 1 := by
  refine ⟨{ s with pc := s.pc + 1, mem := setCell w s.mem a v },
    ⟨⟨1, le_refl 1, by rw [run_one hf, he]⟩, rfl, rfl, rfl, fun i hi => ?_⟩, rfl, rfl⟩
  show setCell w s.mem a v i = s.mem i
  exact setCell_of_ne _ _ haw (by omega)

/-- The invariant survives a straight-line block, which touches only
temporaries and neither tape. -/
theorem Represents.reaches {w L σ s p d len s'} (h : Represents L σ s)
    (hr : Reaches w p L d len s s') : Represents L σ s' where
  vars x hx := by rw [hr.frame _ (Or.inr (temps_le_varAddr L x))]; exact h.vars x hx
  arrs a ha i hi := by
    rw [hr.frame _ (Or.inr (temps_le_arrAddr L a i))]
    exact h.arrs a ha i hi
  inp := by rw [hr.inp]; exact h.inp
  out := by rw [hr.out]; exact h.out

/-- The invariant does not see the program counter. -/
theorem Represents.setPc {L σ s} (h : Represents L σ s) (n : ℕ) :
    Represents L σ { s with pc := n } :=
  ⟨h.vars, h.arrs, h.inp, h.out⟩

theorem one_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) : 1 < 2 ^ w :=
  lt_of_le_of_lt (Nat.le_add_left 1 L.temps) (L.temps_add_one_lt_two_pow h)

theorem lt_two_pow_of_le_temps {L : Layout} {B w d : ℕ} (h : L.FitsWords B w)
    (hd : d ≤ L.temps + 1) : d < 2 ^ w :=
  lt_of_le_of_lt hd (L.temps_add_one_lt_two_pow h)

theorem reaches_binCode {w B : ℕ} {p : Program} {L : Layout} {op : Bop} {d m n : ℕ}
    {s : State} (hfit : L.FitsWords B w) (hd : d < L.temps)
    (hn : s.mem d = n) (hm : s.mem (d + 1) = m) (hnB : n < B) (hmB : m < B)
    (hvB : op.apply m n < B) (hfits : Fits p s.pc (binCode op d)) :
    ∃ s', Reaches w p L d (binLen op) s s' ∧ s'.mem d = op.apply m n := by
  have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hd1w : d + 1 < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hd2w : d + 2 < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hnw : n < 2 ^ w := lt_of_lt_of_le hnB hfit.bound
  have hmw : m < 2 ^ w := lt_of_lt_of_le hmB hfit.bound
  have hvw : op.apply m n < 2 ^ w := lt_of_lt_of_le hvB hfit.bound
  have hlandw : Nat.land m n < 2 ^ w := lt_of_le_of_lt (land_le_left m n) hmw
  cases op with
  | add =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_add hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | sub =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_sub hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | mul =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_mul hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | div =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_div hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | and =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_and hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | shiftl =>
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (by rw [effect_shiftl hd1w hdw, hm, hn]) hdw (le_refl d)
        (by omega)
      exact ⟨s', hr.congr (by simp [binLen]),
        by rw [hmem]; exact setCell_self _ hdw (by simpa using hvw)⟩
  | or =>
      rw [show binCode .or d = [Instr.and (d + 2) (d + 1) d] ++
            ([Instr.sub (d + 2) d (d + 2)] ++ [Instr.add d (d + 1) (d + 2)]) from rfl,
        fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      -- `and t b c`
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (by rw [effect_and hd1w hdw, hm, hn]) hd2w (by omega) (by omega)
      have e₁d : s₁.mem d = n := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hn]
      have e₁d1 : s₁.mem (d + 1) = m := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hm]
      have e₁d2 : s₁.mem (d + 2) = Nat.land m n := by
        rw [hmem₁]; exact setCell_self _ hd2w hlandw
      -- `sub t c t`
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_sub hdw hd2w, e₁d, e₁d2]) hd2w (by omega) (by omega)
      have e₂d1 : s₂.mem (d + 1) = m := by rw [hmem₂, setCell_of_ne _ _ hd2w (by omega), e₁d1]
      have e₂d2 : s₂.mem (d + 2) = n - Nat.land m n := by
        rw [hmem₂]; exact setCell_self _ hd2w (by omega)
      -- `add a b t`
      obtain ⟨s₃, h₃, hmem₃, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_add hd1w hd2w, e₂d1, e₂d2]) hdw (le_refl d) (by omega)
      refine ⟨s₃, ((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).congr (by simp [binLen]), ?_⟩
      rw [hmem₃, setCell_self _ hdw (by rw [← lor_eq_add_sub_land]; simpa using hvw),
        ← lor_eq_add_sub_land]
      rfl
  | xor =>
      rw [show binCode .xor d = [Instr.and (d + 2) (d + 1) d] ++
            ([Instr.sub d d (d + 2)] ++
              ([Instr.add d (d + 1) d] ++ [Instr.sub d d (d + 2)])) from rfl,
        fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := hfits
      have hlorw : Nat.lor m n < 2 ^ w := lor_lt_two_pow hmw hnw
      -- `and t b c`
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (by rw [effect_and hd1w hdw, hm, hn]) hd2w (by omega) (by omega)
      have e₁d : s₁.mem d = n := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hn]
      have e₁d1 : s₁.mem (d + 1) = m := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hm]
      have e₁d2 : s₁.mem (d + 2) = Nat.land m n := by
        rw [hmem₁]; exact setCell_self _ hd2w hlandw
      -- `sub u c t`
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_sub hdw hd2w, e₁d, e₁d2]) hdw (le_refl d) (by omega)
      have e₂d : s₂.mem d = n - Nat.land m n := by
        rw [hmem₂]; exact setCell_self _ hdw (by omega)
      have e₂d1 : s₂.mem (d + 1) = m := by rw [hmem₂, setCell_of_ne _ _ hdw (by omega), e₁d1]
      have e₂d2 : s₂.mem (d + 2) = Nat.land m n := by
        rw [hmem₂, setCell_of_ne _ _ hdw (by omega), e₁d2]
      -- `add u b u`
      obtain ⟨s₃, h₃, hmem₃, hpc₃⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_add hd1w hdw, e₂d1, e₂d]) hdw (le_refl d) (by omega)
      have e₃d : s₃.mem d = Nat.lor m n := by
        rw [hmem₃, setCell_self _ hdw (by rw [← lor_eq_add_sub_land]; exact hlorw),
          ← lor_eq_add_sub_land]
      have e₃d2 : s₃.mem (d + 2) = Nat.land m n := by
        rw [hmem₃, setCell_of_ne _ _ hdw (by omega), e₂d2]
      -- `sub a u t`
      obtain ⟨s₄, h₄, hmem₄, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₃, hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₄))
        (by rw [effect_sub hdw hd2w, e₃d, e₃d2]) hdw (le_refl d) (by omega)
      refine ⟨s₄, (((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).trans h₄
        (le_refl d)).congr (by simp [binLen]), ?_⟩
      have hxor : Nat.lor m n - Nat.land m n = Nat.xor m n := by
        rw [xor_eq_sub_add_sub_land, lor_eq_add_sub_land]
      rw [hmem₄, setCell_self _ hdw (by rw [hxor]; simpa using hvw), hxor]
      rfl
  | shiftr =>
      rw [show binCode .shiftr d = [Instr.set (d + 2) 1] ++
            ([Instr.shiftl (d + 2) (d + 2) d] ++ [Instr.div d (d + 1) (d + 2)]) from rfl,
        fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      have h1w : 1 < 2 ^ w := one_lt_two_pow hfit
      -- `set t 1`
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (effect_set w (d + 2) 1 s) hd2w (by omega) (by omega)
      have e₁d : s₁.mem d = n := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hn]
      have e₁d1 : s₁.mem (d + 1) = m := by rw [hmem₁, setCell_of_ne _ _ hd2w (by omega), hm]
      have e₁d2 : s₁.mem (d + 2) = 1 := by rw [hmem₁]; exact setCell_self _ hd2w h1w
      -- `shiftl t t c`
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_shiftl hd2w hdw, e₁d, e₁d2]) hd2w (by omega) (by omega)
      have e₂d1 : s₂.mem (d + 1) = m := by rw [hmem₂, setCell_of_ne _ _ hd2w (by omega), e₁d1]
      have e₂d2 : s₂.mem (d + 2) = 2 ^ n % 2 ^ w := by
        rw [hmem₂, setCell_self_mod _ _ hd2w, Nat.one_mul]
      -- `div a b t`
      obtain ⟨s₃, h₃, hmem₃, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_div hd1w hd2w, e₂d1, e₂d2]) hdw (le_refl d) (by omega)
      refine ⟨s₃, ((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).congr (by simp [binLen]), ?_⟩
      rw [hmem₃, div_two_pow_mod_two_pow n hmw,
        setCell_self _ hdw (by simpa using hvw)]
      rfl

theorem reaches_idxCode {w B : ℕ} {p : Program} {L : Layout} {a : String} {d k : ℕ}
    {s : State} (hfit : L.FitsWords B w) (ha : a ∈ L.arrays) (hd : d < L.temps)
    (hk : s.mem d = k) (hkB : k < B) (hfits : Fits p s.pc (L.idxCode a d)) :
    ∃ s', Reaches w p L d L.idxLen s s' ∧ s'.mem d = L.arrAddr a k := by
  have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hd1w : d + 1 < 2 ^ w := lt_two_pow_of_le_temps hfit (by omega)
  have hqw : L.arrays.length < 2 ^ w := L.arrays_length_lt_two_pow hfit
  have hbw : L.arrBase a < 2 ^ w := L.arrBase_lt_two_pow hfit ha
  have haddr : L.arrAddr a k < 2 ^ w := L.arrAddr_lt_two_pow hfit ha hkB
  have hmulw : k * L.arrays.length < 2 ^ w := by
    have := L.mul_le_arrAddr a k
    have : L.arrays.length * k = k * L.arrays.length := Nat.mul_comm _ _
    omega
  rw [show L.idxCode a d = [Instr.set (d + 1) L.arrays.length] ++
        ([Instr.mul d d (d + 1)] ++
          ([Instr.set (d + 1) (L.arrBase a)] ++ [Instr.add d d (d + 1)])) from rfl,
    fits_append, fits_append, fits_append] at hfits
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := hfits
  -- the stride into the scratch cell
  obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp hf₁) (effect_set w (d + 1) L.arrays.length s) hd1w (by omega) (by omega)
  have e₁d : s₁.mem d = k := by rw [hmem₁, setCell_of_ne _ _ hd1w (by omega), hk]
  have e₁d1 : s₁.mem (d + 1) = L.arrays.length := by
    rw [hmem₁]; exact setCell_self _ hd1w hqw
  -- index times stride
  obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
    (by rw [effect_mul hdw hd1w, e₁d, e₁d1]) hdw (le_refl d) (by omega)
  have e₂d : s₂.mem d = k * L.arrays.length := by
    rw [hmem₂]; exact setCell_self _ hdw hmulw
  -- the base into the scratch cell
  obtain ⟨s₃, h₃, hmem₃, hpc₃⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp (by rw [hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₃))
    (effect_set w (d + 1) (L.arrBase a) s₂) hd1w (by omega) (by omega)
  have e₃d : s₃.mem d = k * L.arrays.length := by
    rw [hmem₃, setCell_of_ne _ _ hd1w (by omega), e₂d]
  have e₃d1 : s₃.mem (d + 1) = L.arrBase a := by
    rw [hmem₃]; exact setCell_self _ hd1w hbw
  -- the address
  obtain ⟨s₄, h₄, hmem₄, -⟩ := reaches_write (L := L) (d := d)
    (fits_singleton.mp (by rw [hpc₃, hpc₂, hpc₁]; simpa [Nat.add_assoc] using hf₄))
    (by rw [effect_add hdw hd1w, e₃d, e₃d1]) hdw (le_refl d) (by omega)
  have hsum : k * L.arrays.length + L.arrBase a = L.arrAddr a k := by
    simp only [Layout.arrAddr]; rw [Nat.mul_comm]; omega
  refine ⟨s₄, (((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).trans h₄
    (le_refl d)).congr (by simp [Layout.idxLen]), ?_⟩
  rw [hmem₄, hsum]
  exact setCell_self _ hdw haddr

/-- Compiled expressions: the code evaluates `e` into the temporary `d`,
falls through, leaves the tapes alone, and writes only to temporaries
from `d` upwards. The bounded evaluation is what makes this an
equality: every value the machine produces along the way is a word, so
no reduction modulo `2 ^ w` is visible. -/
theorem compileExpr_correct {L : Layout} {B w : ℕ} {σ : Env} {p : Program}
    (hfit : L.FitsWords B w) (e : Expr) :
    ∀ (d v : ℕ) (s : State), d ≤ L.temps + 1 → Expr.Ok L e d → e.evalB B σ = some v →
      Represents L σ s → Fits p s.pc (compileExpr L e d) →
      ∃ s', Reaches w p L d (esize L e) s s' ∧ s'.mem d = v := by
  induction e with
  | lit n =>
      intro d v s hdt _ hv _ hfits
      simp only [Expr.evalB] at hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hn⟩ := hv
      have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit hdt
      obtain ⟨s', hr, hmem, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hfits) (effect_set w d v s) hdw (le_refl d) hdt
      exact ⟨s', hr.congr (by simp [esize]),
        by rw [hmem]; exact setCell_self _ hdw (lt_of_lt_of_le hn hfit.bound)⟩
  | var x =>
      intro d v s hdt hok hv hrep hfits
      simp only [Expr.evalB] at hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hn⟩ := hv
      have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit hdt
      have hxw : L.varAddr x < 2 ^ w := L.varAddr_lt_two_pow hfit hok
      have hxt : L.temps + 2 ≤ L.varAddr x := temps_le_varAddr L x
      rw [show compileExpr L (.var x) d
            = [Instr.set d (L.varAddr x)] ++ [Instr.load d d] from rfl,
        fits_append] at hfits
      obtain ⟨hf₁, hf₂⟩ := hfits
      obtain ⟨s₁, h₁, hmem₁, hpc₁⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp hf₁) (effect_set w d (L.varAddr x) s) hdw (le_refl d) hdt
      have e₁d : s₁.mem d = L.varAddr x := by rw [hmem₁]; exact setCell_self _ hdw hxw
      have e₁x : s₁.mem (L.varAddr x) = σ.vars x := by
        rw [hmem₁, setCell_of_ne _ _ hdw (by omega)]; exact hrep.vars x hok
      obtain ⟨s₂, h₂, hmem₂, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [hpc₁]; simpa using hf₂))
        (by rw [effect_load hdw (by rw [e₁d]; exact hxw), e₁d, e₁x]) hdw (le_refl d) hdt
      exact ⟨s₂, (h₁.trans h₂ (le_refl d)).congr (by simp [esize]),
        by rw [hmem₂]; exact setCell_self _ hdw (lt_of_lt_of_le hn hfit.bound)⟩
  | get a i ih =>
      intro d v s hdt hok hv hrep hfits
      obtain ⟨ha, hoki, hd⟩ := hok
      simp only [Expr.evalB] at hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨k, hk, hv⟩ := hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨u, hu, hv⟩ := hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hvB⟩ := hv
      have hkB : k < B := Expr.lt_of_evalB hk
      have hdw : d < 2 ^ w := lt_two_pow_of_le_temps hfit hdt
      have haddr : L.arrAddr a k < 2 ^ w := L.arrAddr_lt_two_pow hfit ha hkB
      have hat : L.temps + 2 ≤ L.arrAddr a k := temps_le_arrAddr L a k
      rw [List.getElem?_eq_some_iff] at hu
      obtain ⟨hklt, hkv⟩ := hu
      rw [show compileExpr L (.get a i) d
            = compileExpr L i d ++ (L.idxCode a d ++ [Instr.load d d]) from by
          simp [compileExpr, List.append_assoc],
          fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      obtain ⟨s₁, h₁, e₁d⟩ := ih d k s hdt hoki hk hrep hf₁
      obtain ⟨s₂, h₂, e₂d⟩ := reaches_idxCode hfit ha hd e₁d hkB
        (by rw [h₁.pc]; simpa using hf₂)
      have e₂a : s₂.mem (L.arrAddr a k) = v := by
        rw [h₂.frame _ (Or.inr hat), h₁.frame _ (Or.inr hat), hrep.arrs a ha k hklt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, hkv]
        rfl
      obtain ⟨s₃, h₃, hmem₃, -⟩ := reaches_write (L := L) (d := d)
        (fits_singleton.mp (by rw [h₂.pc, h₁.pc]; simpa [Nat.add_assoc] using hf₃))
        (by rw [effect_load hdw (by rw [e₂d]; exact haddr), e₂d, e₂a]) hdw (le_refl d) hdt
      exact ⟨s₃, ((h₁.trans h₂ (le_refl d)).trans h₃ (le_refl d)).congr (by simp [esize]),
        by rw [hmem₃]; exact setCell_self _ hdw (lt_of_lt_of_le hvB hfit.bound)⟩
  | bin op e f ihe ihf =>
      intro d v s hdt hok hv hrep hfits
      obtain ⟨hokf, hoke, hd⟩ := hok
      simp only [Expr.evalB] at hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨m, hm, hv⟩ := hv
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨n, hn, hv⟩ := hv
      rw [fit_eq_some] at hv
      obtain ⟨rfl, hvB⟩ := hv
      have hmB : m < B := Expr.lt_of_evalB hm
      have hnB : n < B := Expr.lt_of_evalB hn
      rw [show compileExpr L (.bin op e f) d
            = compileExpr L f d ++ (compileExpr L e (d + 1) ++ binCode op d) from by
          simp [compileExpr, List.append_assoc],
          fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      obtain ⟨s₁, h₁, e₁d⟩ := ihf d n s hdt hokf hn hrep hf₁
      obtain ⟨s₂, h₂, e₂d1⟩ := ihe (d + 1) m s₁ (by omega) hoke hm
        (hrep.reaches h₁) (by rw [h₁.pc]; simpa using hf₂)
      have e₂d : s₂.mem d = n := by rw [h₂.frame d (Or.inl (by omega)), e₁d]
      obtain ⟨s₃, h₃, e₃d⟩ := reaches_binCode hfit hd e₂d e₂d1 hnB hmB hvB
        (by rw [h₂.pc, h₁.pc]; simpa [Nat.add_assoc] using hf₃)
      exact ⟨s₃, ((h₁.trans h₂ (by omega)).trans h₃ (le_refl d)).congr (by simp [esize]), e₃d⟩

/-- Compiled conditions: the code leaves zero in the temporary `d`
exactly when the condition holds. -/
theorem compileCond_correct {L : Layout} {B w : ℕ} {σ : Env} {p : Program} {b : Cond} {d : ℕ}
    {r : Bool} {s : State} (hfit : L.FitsWords B w) (hdt : d ≤ L.temps + 1)
    (hok : Cond.Ok L b d) (hv : b.evalB B σ = some r) (hrep : Represents L σ s)
    (hfits : Fits p s.pc (compileCond L b d)) :
    ∃ (s' : State) (v : ℕ), Reaches w p L d (bsize L b) s s' ∧ s'.mem d = v ∧
      (v = 0 ↔ r = true) := by
  obtain ⟨v, hev, hiff⟩ := condExpr_evalB hfit.one_lt hv
  obtain ⟨s', hr, hval⟩ := compileExpr_correct hfit (condExpr b) d v s hdt hok hev hrep hfits
  exact ⟨s', v, hr, hval, hiff⟩

theorem esize_le_size (L : Layout) (e : Expr) : esize L e ≤ 5 * e.size := by
  induction e with
  | lit n => simp [esize, Expr.size]
  | var x => simp [esize, Expr.size]
  | get a i ih =>
      simp only [esize, Expr.size, Layout.idxLen, Nat.mul_add, Nat.mul_one]
      omega
  | bin op e f ihe ihf =>
      have := binLen_le_four op
      simp only [esize, Expr.size, Nat.mul_add, Nat.mul_one]
      omega

theorem esize_le (L : Layout) (e : Expr) : esize L e ≤ L.const * e.size :=
  le_trans (esize_le_size L e)
    (Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega))

theorem bsize_le (L : Layout) (b : Cond) : bsize L b ≤ L.const * b.size := by
  cases b with
  | eq e f =>
      have he := esize_le_size L e
      have hf := esize_le_size L f
      have h1 : 2 * (5 * e.size) ≤ L.const * e.size := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have h2 : 2 * (5 * f.size) ≤ L.const * f.size := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have hc : (10 : ℕ) ≤ L.const := by simp only [Layout.const]; omega
      simp only [bsize, condExpr, esize, binLen, Cond.size, Nat.mul_add, Nat.mul_one]
      omega
  | lt e f =>
      have he := esize_le_size L e
      have hf := esize_le_size L f
      have h1 : 5 * e.size ≤ L.const * e.size :=
        Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have h2 : 5 * f.size ≤ L.const * f.size :=
        Nat.mul_le_mul_right _ (by simp only [Layout.const]; omega)
      have hc : (10 : ℕ) ≤ L.const := by simp only [Layout.const]; omega
      simp only [bsize, condExpr, esize, binLen, Cond.size, Nat.mul_add, Nat.mul_one]
      omega

theorem idxLen_le_const (L : Layout) : L.idxLen + 1 ≤ L.const := by
  simp only [Layout.const, Layout.idxLen]; omega

theorem one_le_const (L : Layout) : 1 ≤ L.const := by simp only [Layout.const]; omega

theorem two_le_const (L : Layout) : 2 ≤ L.const := by simp only [Layout.const]; omega

theorem run_jump {w : ℕ} {p : Program} {s : State} {l : ℕ}
    (h : p[s.pc]? = some (Instr.jump l)) :
    run w p 1 s = some { s with pc := l } := by rw [run_one h]; rfl

theorem run_jzero {w : ℕ} {p : Program} {s : State} {a l : ℕ} (ha : a < 2 ^ w)
    (h : p[s.pc]? = some (Instr.jzero a l)) :
    run w p 1 s = some { s with pc := if s.mem a = 0 then l else s.pc + 1 } := by
  rw [run_one h, effect_jzero ha]

/-- A terminating IMP+ run all of whose values stay below `B` is
matched by a run of the compiled code at any word length that fits the
layout and the bound: from any machine state representing the initial
environment, with the code laid out at the program counter, the machine
reaches the instruction just past the code in at most `L.const` steps
per unit of IMP+ cost, in a state representing the final
environment. -/
theorem compile_correct {L : Layout} {B w : ℕ} {p : Program} {c : Com} {σ σ' : Env} {k : ℕ}
    (hfit : L.FitsWords B w) (hbs : BigStepB B c σ σ' k) :
    Com.Ok L c → σ.InpBounded B → ∀ (a : ℕ) (s : State), s.pc = a → Represents L σ s →
      Fits p a (compile L c a) →
      ∃ (t : ℕ) (s' : State), t ≤ L.const * k ∧ run w p t s = some s' ∧
        s'.pc = a + size L c ∧ Represents L σ' s' := by
  have hzw : (0 : ℕ) < 2 ^ w := two_pow_pos w
  have h1w : 1 < 2 ^ w := one_lt_two_pow hfit
  induction hbs with
  | @skip σ =>
      intro _ _ a s hpc hrep _
      exact ⟨0, s, by simp, rfl, by simp [size, hpc], hrep⟩
  | @assign σ x e v hev =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨hx, hoke⟩ := hok
      have hvw : v < 2 ^ w := lt_of_lt_of_le (Expr.lt_of_evalB hev) hfit.bound
      have hxw : L.varAddr x < 2 ^ w := L.varAddr_lt_two_pow hfit hx
      have hxt : L.temps + 2 ≤ L.varAddr x := temps_le_varAddr L x
      rw [show compile L (.assign x e) a
            = compileExpr L e 0 ++ ([Instr.set 1 (L.varAddr x)] ++ [Instr.store 1 0]) from by
          simp [compile], fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃⟩ := hfits
      obtain ⟨s₁, h₁, e₁0⟩ :=
        compileExpr_correct hfit e 0 v s (by omega) hoke hev hrep (hf₁.congr hpc.symm)
      obtain ⟨s₂, h₂, hmem₂, hpc₂⟩ := reaches_write (L := L) (d := 0)
        (fits_singleton.mp (by rw [h₁.pc, hpc]; simpa using hf₂))
        (effect_set w 1 (L.varAddr x) s₁) h1w (by omega) (by omega)
      have e₂0 : s₂.mem 0 = v := by rw [hmem₂, setCell_of_ne _ _ h1w (by omega), e₁0]
      have e₂1 : s₂.mem 1 = L.varAddr x := by rw [hmem₂]; exact setCell_self _ h1w hxw
      have hf₃' : p[s₂.pc]? = some (Instr.store 1 0) := by
        rw [hpc₂, h₁.pc, hpc]
        exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₃)
      obtain ⟨t₁, ht₁, hr₁⟩ := (h₁.trans h₂ (le_refl 0)).steps
      refine ⟨t₁ + 1, _, ?_, run_trans hr₁ (by rw [run_one hf₃', effect_store h1w hzw]), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := esize_le L e
        have := two_le_const L
        omega
      · show s₂.pc + 1 = a + size L (.assign x e)
        rw [hpc₂, h₁.pc, hpc]; simp [size]; omega
      · refine ⟨fun y hy => ?_, fun b hb i hi => ?_, ?_, ?_⟩
        · show setCell w s₂.mem (s₂.mem 1) (s₂.mem 0) (L.varAddr y) = _
          rw [e₂0, e₂1]
          by_cases hxy : y = x
          · subst hxy
            rw [setCell_self _ hxw hvw]
            simp [Env.setVar]
          · rw [setCell_of_ne _ _ hxw (fun hc => hxy (varAddr_inj L hy hx hc)),
              h₂.frame _ (Or.inr (temps_le_varAddr L y)),
              h₁.frame _ (Or.inr (temps_le_varAddr L y)), hrep.vars y hy]
            simp [Env.setVar, hxy]
        · show setCell w s₂.mem (s₂.mem 1) (s₂.mem 0) (L.arrAddr b i) = _
          rw [e₂0, e₂1, setCell_of_ne _ _ hxw (fun hc => varAddr_ne_arrAddr L hx i hc.symm),
            h₂.frame _ (Or.inr (temps_le_arrAddr L b i)),
            h₁.frame _ (Or.inr (temps_le_arrAddr L b i))]
          exact hrep.arrs b hb i hi
        · show s₂.inp = _; rw [h₂.inp, h₁.inp]; exact hrep.inp
        · show s₂.out = _; rw [h₂.out, h₁.out]; exact hrep.out
  | @seq c d σ σ₁ σ₂ k k' hbs₁ _ ih ih' =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokc, hokd⟩ := hok
      rw [show compile L (.seq c d) a = compile L c a ++ compile L d (a + size L c) from rfl,
        fits_append] at hfits
      obtain ⟨hf₁, hf₂⟩ := hfits
      obtain ⟨t₁, s₁, ht₁, hr₁, hpc₁, hrep₁⟩ := ih hokc hinp a s hpc hrep hf₁
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih' hokd (hbs₁.inpBounded hinp) (a + size L c) s₁ hpc₁ hrep₁ (by simpa using hf₂)
      refine ⟨t₁ + t₂, s₂, ?_, run_trans hr₁ hr₂, ?_, hrep₂⟩
      · simp only [Nat.mul_add]; omega
      · rw [hpc₂]; simp [size]; omega
  | @read σ x v rest hinp' =>
      intro hok hinp a s hpc hrep hfits
      have hvB : v < B := hinp v (by rw [hinp']; exact List.mem_cons_self ..)
      have hvw : v < 2 ^ w := lt_of_lt_of_le hvB hfit.bound
      have hxw : L.varAddr x < 2 ^ w := L.varAddr_lt_two_pow hfit hok
      have hs : s.inp = v :: rest := by rw [hrep.inp]; exact hinp'
      have hf : p[s.pc]? = some (Instr.read (L.varAddr x)) :=
        fits_singleton.mp (by rw [hpc]; simpa [compile] using hfits)
      refine ⟨1, _, ?_, by rw [run_one hf, effect_read _ hs], ?_, ?_⟩
      · simp only [Nat.mul_one]; exact one_le_const L
      · show s.pc + 1 = a + size L (.read x); rw [hpc]; simp [size]
      · refine ⟨fun y hy => ?_, fun b hb i hi => ?_, rfl, ?_⟩
        · show setCell w s.mem (L.varAddr x) v (L.varAddr y) = _
          by_cases hxy : y = x
          · subst hxy; rw [setCell_self _ hxw hvw]; simp [Env.setVar]
          · rw [setCell_of_ne _ _ hxw (fun hc => hxy (varAddr_inj L hy hok hc)), hrep.vars y hy]
            simp [Env.setVar, hxy]
        · show setCell w s.mem (L.varAddr x) v (L.arrAddr b i) = _
          rw [setCell_of_ne _ _ hxw (fun hc => varAddr_ne_arrAddr L hok i hc.symm)]
          exact hrep.arrs b hb i hi
        · show s.out = _; exact hrep.out
  | @write σ e v hev =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨hoke, htemps⟩ := hok
      have hvw : v < 2 ^ w := lt_of_lt_of_le (Expr.lt_of_evalB hev) hfit.bound
      rw [show compile L (.write e) a = compileExpr L e 0 ++ [Instr.write 0] from rfl,
        fits_append] at hfits
      obtain ⟨hf₁, hf₂⟩ := hfits
      obtain ⟨s₁, h₁, e₁0⟩ :=
        compileExpr_correct hfit e 0 v s (by omega) hoke hev hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hf₂' : p[s₁.pc]? = some (Instr.write 0) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      refine ⟨t₁ + 1, _, ?_,
        run_trans hr₁ (by rw [run_one hf₂', effect_write hzw (by rw [e₁0]; exact hvw)]), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := esize_le L e
        have := one_le_const L
        omega
      · show s₁.pc + 1 = a + size L (.write e)
        rw [h₁.pc, hpc]; simp [size]; omega
      · refine ⟨fun y hy => ?_, fun b hb i hi => ?_, ?_, ?_⟩
        · show s₁.mem (L.varAddr y) = _
          rw [h₁.frame _ (Or.inr (temps_le_varAddr L y))]; exact hrep.vars y hy
        · show s₁.mem (L.arrAddr b i) = _
          rw [h₁.frame _ (Or.inr (temps_le_arrAddr L b i))]; exact hrep.arrs b hb i hi
        · show s₁.inp = _; rw [h₁.inp]; exact hrep.inp
        · show s₁.out ++ [s₁.mem 0] = _
          rw [e₁0, h₁.out, hrep.out]
  | @store σ arr i e kk v hi hev hk =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨ha, hoki, hoke, htemps⟩ := hok
      have hkkB : kk < B := Expr.lt_of_evalB hi
      have hvw : v < 2 ^ w := lt_of_lt_of_le (Expr.lt_of_evalB hev) hfit.bound
      have haddr : L.arrAddr arr kk < 2 ^ w := L.arrAddr_lt_two_pow hfit ha hkkB
      rw [show compile L (.store arr i e) a
            = compileExpr L i 0 ++ (L.idxCode arr 0 ++
                (compileExpr L e 1 ++ [Instr.store 0 1])) from by
          simp [compile, List.append_assoc], fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := hfits
      obtain ⟨s₁, h₁, e₁0⟩ :=
        compileExpr_correct hfit i 0 kk s (by omega) hoki hi hrep (hf₁.congr hpc.symm)
      obtain ⟨s₂, h₂, e₂0⟩ := reaches_idxCode hfit ha htemps e₁0 hkkB
        (by rw [h₁.pc, hpc]; simpa using hf₂)
      obtain ⟨s₃, h₃, e₃1⟩ := compileExpr_correct hfit e 1 v s₂ (by omega) hoke hev
        ((hrep.reaches h₁).reaches h₂)
        (by rw [h₂.pc, h₁.pc, hpc]; simpa [Nat.add_assoc] using hf₃)
      have e₃0 : s₃.mem 0 = L.arrAddr arr kk := by
        rw [h₃.frame 0 (Or.inl (by omega))]; exact e₂0
      have hf₄' : p[s₃.pc]? = some (Instr.store 0 1) := by
        rw [h₃.pc, h₂.pc, h₁.pc, hpc]
        exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₄)
      obtain ⟨t₁, ht₁, hr₁⟩ := ((h₁.trans h₂ (le_refl 0)).trans h₃ (by omega)).steps
      refine ⟨t₁ + 1, _, ?_,
        run_trans hr₁ (by rw [run_one hf₄', effect_store hzw h1w]), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := esize_le L i
        have := esize_le L e
        have := idxLen_le_const L
        omega
      · show s₃.pc + 1 = a + size L (.store arr i e)
        rw [h₃.pc, h₂.pc, h₁.pc, hpc]; simp [size]; omega
      · have hlen : ((σ.arrs arr).set kk v).length = (σ.arrs arr).length := by simp
        refine ⟨fun y hy => ?_, fun b hb j hj => ?_, ?_, ?_⟩
        · show setCell w s₃.mem (s₃.mem 0) (s₃.mem 1) (L.varAddr y) = _
          rw [e₃0, e₃1, setCell_of_ne _ _ haddr (fun hc => varAddr_ne_arrAddr L hy kk hc),
            h₃.frame _ (Or.inr (temps_le_varAddr L y)),
            h₂.frame _ (Or.inr (temps_le_varAddr L y)),
            h₁.frame _ (Or.inr (temps_le_varAddr L y))]
          exact hrep.vars y hy
        · show setCell w s₃.mem (s₃.mem 0) (s₃.mem 1) (L.arrAddr b j) = _
          have hjlen : j < (σ.arrs b).length := by
            by_cases hb' : b = arr
            · subst hb'; simpa [Env.setArr] using hj
            · simpa [Env.setArr, hb'] using hj
          rw [e₃0, e₃1]
          by_cases hcase : b = arr ∧ j = kk
          · obtain ⟨rfl, rfl⟩ := hcase
            rw [setCell_self _ haddr hvw]
            simp [Env.setArr, List.getD_eq_getElem?_getD, hk]
          · have hne : L.arrAddr b j ≠ L.arrAddr arr kk := fun hc => by
              obtain ⟨rfl, rfl⟩ := arrAddr_inj L hb ha hc
              exact hcase ⟨rfl, rfl⟩
            rw [setCell_of_ne _ _ haddr hne,
              h₃.frame _ (Or.inr (temps_le_arrAddr L b j)),
              h₂.frame _ (Or.inr (temps_le_arrAddr L b j)),
              h₁.frame _ (Or.inr (temps_le_arrAddr L b j)), hrep.arrs b hb j hjlen]
            by_cases hb' : b = arr
            · subst hb'
              have hjk : j ≠ kk := fun hc => hcase ⟨rfl, hc⟩
              simp [Env.setArr, List.getD_eq_getElem?_getD, Ne.symm hjk]
            · simp [Env.setArr, hb']
        · show s₃.inp = _
          rw [h₃.inp, h₂.inp, h₁.inp]; exact hrep.inp
        · show s₃.out = _
          rw [h₃.out, h₂.out, h₁.out]; exact hrep.out
  | @ite_true b c d σ σ' k hb _ ih =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokb, hokc, hokd⟩ := hok
      rw [show compile L (.ite b c d) a
            = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)] ++
                (compile L d (a + bsize L b + 1) ++
                  ([Instr.jump (a + bsize L b + 1 + size L d + 1 + size L c)] ++
                    compile L c (a + bsize L b + 1 + size L d + 1)))) from by
          simp [compile, List.append_assoc],
        fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hzero : s₁.mem 0 = 0 := by rw [e₁0]; exact hv.mpr rfl
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hjz : run w p 1 s₁ = some { s₁ with pc := a + bsize L b + 1 + size L d + 1 } := by
        rw [run_jzero hzw hf₂', hzero]; simp
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih hokc hinp (a + bsize L b + 1 + size L d + 1)
          { s₁ with pc := a + bsize L b + 1 + size L d + 1 } rfl ((hrep.reaches h₁).setPc _)
          (by simpa [Nat.add_assoc] using hf₅)
      refine ⟨t₁ + 1 + t₂, s₂, ?_, run_trans (run_trans hr₁ hjz) hr₂, ?_, hrep₂⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := bsize_le L b
        have := one_le_const L
        omega
      · rw [hpc₂]; simp [size]; omega
  | @ite_false b c d σ σ' k hb _ ih =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokb, hokc, hokd⟩ := hok
      rw [show compile L (.ite b c d) a
            = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)] ++
                (compile L d (a + bsize L b + 1) ++
                  ([Instr.jump (a + bsize L b + 1 + size L d + 1 + size L c)] ++
                    compile L c (a + bsize L b + 1 + size L d + 1)))) from by
          simp [compile, List.append_assoc],
        fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hne : s₁.mem 0 ≠ 0 := by
        rw [e₁0]; intro hc; exact absurd (hv.mp hc) (by simp)
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 1 + size L d + 1)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hjz : run w p 1 s₁ = some { s₁ with pc := a + bsize L b + 1 } := by
        rw [run_jzero hzw hf₂']
        have : s₁.pc + 1 = a + bsize L b + 1 := by rw [h₁.pc, hpc]
        simp [hne, this]
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih hokd hinp (a + bsize L b + 1) { s₁ with pc := a + bsize L b + 1 } rfl
          ((hrep.reaches h₁).setPc _) (by simpa [Nat.add_assoc] using hf₃)
      have hf₄' : p[s₂.pc]? =
          some (Instr.jump (a + bsize L b + 1 + size L d + 1 + size L c)) := by
        rw [hpc₂]; exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₄)
      refine ⟨t₁ + 1 + t₂ + 1, _, ?_,
        run_trans (run_trans (run_trans hr₁ hjz) hr₂) (run_jump hf₄'), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := bsize_le L b
        have := two_le_const L
        omega
      · show a + bsize L b + 1 + size L d + 1 + size L c = a + size L (.ite b c d)
        simp [size]; omega
      · exact hrep₂.setPc _
  | @while_true b c σ σ₁ σ₂ k k' hb hbody _ ih ih' =>
      intro hok hinp a s hpc hrep hfits
      obtain ⟨hokb, hokc⟩ := hok
      have hcode : compile L (.while b c) a
          = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 2)] ++
              ([Instr.jump (a + bsize L b + 2 + size L c + 1)] ++
                (compile L c (a + bsize L b + 2) ++ [Instr.jump a]))) := by
        simp [compile, List.append_assoc]
      rw [hcode, fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hzero : s₁.mem 0 = 0 := by rw [e₁0]; exact hv.mpr rfl
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 2)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hjz : run w p 1 s₁ = some { s₁ with pc := a + bsize L b + 2 } := by
        rw [run_jzero hzw hf₂', hzero]; simp
      obtain ⟨t₂, s₂, ht₂, hr₂, hpc₂, hrep₂⟩ :=
        ih hokc hinp (a + bsize L b + 2) { s₁ with pc := a + bsize L b + 2 } rfl
          ((hrep.reaches h₁).setPc _) (by simpa [Nat.add_assoc] using hf₄)
      have hf₅' : p[s₂.pc]? = some (Instr.jump a) := by
        rw [hpc₂]; exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₅)
      obtain ⟨t₃, s₃, ht₃, hr₃, hpc₃, hrep₃⟩ :=
        ih' (⟨hokb, hokc⟩ : Com.Ok L (.while b c)) (hbody.inpBounded hinp) a
          { s₂ with pc := a } rfl (hrep₂.setPc _) (by rw [hcode]; exact
          (fits_append.mpr ⟨hf₁, fits_append.mpr ⟨hf₂, fits_append.mpr ⟨hf₃,
            fits_append.mpr ⟨hf₄, hf₅⟩⟩⟩⟩))
      refine ⟨t₁ + 1 + t₂ + 1 + t₃, s₃, ?_,
        run_trans (run_trans (run_trans (run_trans hr₁ hjz) hr₂)
          (run_jump hf₅')) hr₃, hpc₃, hrep₃⟩
      simp only [Nat.mul_add, Nat.mul_one]
      have := bsize_le L b
      have := two_le_const L
      omega
  | @while_false b c σ hb =>
      intro hok _ a s hpc hrep hfits
      obtain ⟨hokb, hokc⟩ := hok
      rw [show compile L (.while b c) a
            = compileCond L b 0 ++ ([Instr.jzero 0 (a + bsize L b + 2)] ++
                ([Instr.jump (a + bsize L b + 2 + size L c + 1)] ++
                  (compile L c (a + bsize L b + 2) ++ [Instr.jump a]))) from by
          simp [compile, List.append_assoc],
        fits_append, fits_append, fits_append, fits_append] at hfits
      obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅⟩ := hfits
      obtain ⟨s₁, v, h₁, e₁0, hv⟩ :=
        compileCond_correct hfit (by omega) hokb hb hrep (hf₁.congr hpc.symm)
      obtain ⟨t₁, ht₁, hr₁⟩ := h₁.steps
      have hne : s₁.mem 0 ≠ 0 := by
        rw [e₁0]; intro hc; exact absurd (hv.mp hc) (by simp)
      have hf₂' : p[s₁.pc]? = some (Instr.jzero 0 (a + bsize L b + 2)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa using hf₂)
      have hf₃' : p[s₁.pc + 1]? = some (Instr.jump (a + bsize L b + 2 + size L c + 1)) := by
        rw [h₁.pc, hpc]; exact fits_singleton.mp (by simpa [Nat.add_assoc] using hf₃)
      have hjz : run w p 1 s₁ = some { s₁ with pc := s₁.pc + 1 } := by
        rw [run_jzero hzw hf₂']; simp [hne]
      have hf₃'' : p[({ s₁ with pc := s₁.pc + 1 } : State).pc]? =
          some (Instr.jump (a + bsize L b + 2 + size L c + 1)) := hf₃'
      refine ⟨t₁ + 1 + 1, _, ?_,
        run_trans (run_trans hr₁ hjz) (run_jump hf₃''), ?_, ?_⟩
      · simp only [Nat.mul_add, Nat.mul_one]
        have := bsize_le L b
        have := two_le_const L
        omega
      · show a + bsize L b + 2 + size L c + 1 = a + size L (.while b c)
        simp [size]; omega
      · exact (hrep.reaches h₁).setPc _

/-- The starting machine state represents the starting environment, no
matter what lengths its arrays are declared with: zeroed memory holds a
zero-filled array of every length at once. -/
theorem represents_initState (L : Layout) (ext : String → ℕ) (x : List ℕ) :
    Represents L (initEnv ext x) (initState x) where
  vars _ _ := rfl
  arrs a _ i _ := by
    show (0 : ℕ) = (List.replicate (ext a) 0).getD i 0
    rw [List.getD_eq_getElem?_getD]
    rcases h : (List.replicate (ext a) 0)[i]? with _ | u
    · rfl
    · have := List.mem_of_getElem? h
      simp only [List.mem_replicate] at this
      rw [this.2]; rfl
  inp := rfl
  out := rfl

example :
    ∃ t ≤ 21, RunsTo 3 (compileProgram ⟨[], [], 1⟩ (.write (.lit 5))) [] [5] t := by
  have hfit : (⟨[], [], 1⟩ : Layout).FitsWords 8 3 :=
    ⟨by norm_num, by norm_num, by simp [Layout.span]⟩
  have hbs : BigStepB 8 (.write (.lit 5)) (initEnv (fun _ => 0) [])
      { initEnv (fun _ => 0) [] with out := (initEnv (fun _ => 0) []).out ++ [5] }
      (1 + (Expr.lit 5).size) := .write (fit_self (by norm_num))
  have hok : Com.Ok (⟨[], [], 1⟩ : Layout) (.write (.lit 5)) := ⟨trivial, by norm_num⟩
  obtain ⟨t, ht, hrun⟩ := compileProgram_runsTo hfit hok (by simp) hbs
  exact ⟨t, le_trans ht (by norm_num [Layout.const, Expr.size]),
    by simpa [initEnv] using hrun⟩

end Lax808846Proofs.Simulation
end

-- Lax808846Proofs.Reasoning
section SourceModule81

/-!
The reasoning kit: how an algorithm is actually proved in this stack.

A big-step derivation is the wrong object to hand a user. It fixes the
cost *on the nose* — the constructors produce sums like
`1 + b.size + k + k'`, which no bound is definitionally equal to — and
it forces every loop to be re-proved by hand from the two `while`
constructors. This layer fixes both, and nothing else:

`Run B c σ σ' K` says that `c`, started in `σ`, terminates in `σ'` at a
cost of **at most** `K`, with every value it produces below `B`. Every
construct gets a rule, the rules compose by adding bounds, and slack can
be introduced at any point (`Run.mono`) instead of being pushed to the
end.

The judgment is built on `BigStepB`, not on `BigStep`: one derivation
carries functional correctness, cost and the value bound together, so a
user proves one thing where the alternative — a `BigStep` derivation
plus a separately established bound on the values of the same run —
would have them build the same derivation twice and then argue that the
two are the same. Where a plain-semantics fact is wanted, it is
projected out by `BigStepB.bigStep` (`Run.bigStep` here); that is how
`Run.out_eq` is proved.

The bound is not an extra hypothesis on any rule. Every rule already
asks for the value of the expression it evaluates, and it asks for it in
the bounded form `e.evalB B σ = some v`; the `simp` lemmas of the first
sections turn such a goal, on concrete syntax, into arithmetic — the
value of the expression and of each of its subexpressions is below `B` —
which is exactly the obligation the design intends and no more.

The loop rule is the only one with content. It takes an invariant `I`
and a **potential** `Φ : Env → ℕ`, and asks that one iteration —
condition test included — pay for itself out of the potential:
`1 + b.size + K + Φ σ' ≤ Φ σ`. Termination and the cost bound then come
out together, because a potential that pays for a nonzero cost is also
a variant; the loop costs at most `Φ σ + 1 + b.size`, the extra term
being the test that fails. Amortized arguments are the reason for the
potential form: a graph scan cannot bound the cost of one outer
iteration by a constant, but it can pay for it out of "queue entries
left plus adjacency slots left". `Run.while_count` is the uniform-cost
special case, an invariant and a variant, for the loops where that
suffices.
-/

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp Lax808846Proofs.Compile

/-! ### Reading an updated environment

Every rule below produces an environment written as a chain of updates,
and every use reads a variable back out of such a chain. These are the
lemmas that collapse the chain; they are `simp` lemmas, so the reader
of an algorithm proof sees `simp` where a proof against the raw
semantics had explicit `Env.setVar` unfolding at every step. -/

@[simp] theorem vars_setVar (σ : Env) (x : String) (v : ℕ) (y : String) :
    (σ.setVar x v).vars y = if y = x then v else σ.vars y := rfl

@[simp] theorem arrs_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).arrs = σ.arrs := rfl

@[simp] theorem inp_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).inp = σ.inp := rfl

@[simp] theorem out_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).out = σ.out := rfl

@[simp] theorem vars_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).vars = σ.vars := rfl

@[simp] theorem arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    (σ.setArr a i v).arrs b = if b = a then (σ.arrs a).set i v else σ.arrs b := rfl

@[simp] theorem inp_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).inp = σ.inp := rfl

@[simp] theorem out_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).out = σ.out := rfl

/-- A store never changes the length of any array, which is what the
range condition of the next store is about. -/
@[simp] theorem length_arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    ((σ.setArr a i v).arrs b).length = (σ.arrs b).length := by
  rw [arrs_setArr]; split
  · subst_vars; exact List.length_set ..
  · rfl

/-! ### Arrays as functions

An IMP+ array is a list, but an invariant wants to say what is *at*
each position, not what the list is. `arrOf n f` is the array of length
`n` whose entry `i` is `f i`; an invariant then names the function, a
store updates the function at a point, and a read is a function
application. -/

/-- The array of length `n` whose `i`-th entry is `f i`. -/
def arrOf (n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range n).map f

@[simp] theorem length_arrOf (n : ℕ) (f : ℕ → ℕ) : (arrOf n f).length = n := by
  simp [arrOf]

@[simp] theorem getElem?_arrOf {n i : ℕ} (f : ℕ → ℕ) (h : i < n) :
    (arrOf n f)[i]? = some (f i) := by
  simp [arrOf, h]

/-- An array that has just been created is the constant function: this
is the shape in which `initEnv` hands its arrays over. -/
theorem replicate_eq_arrOf (n v : ℕ) : List.replicate n v = arrOf n (fun _ => v) := by
  simp [arrOf, List.map_const']

/-- Two functions that agree below `n` give the same array: what an
array holds above its own length is not a question. This is what lets a
phase lemma state its result as a *named* function rather than as an
existential over functions that agree where it matters. -/
theorem arrOf_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    arrOf n f = arrOf n g := by
  refine List.ext_getElem (by simp) fun k h₁ _ => ?_
  simp only [arrOf, List.length_map, List.length_range] at h₁
  simp [arrOf, h k h₁]

/-- Reading an entry back out of the list an array is. -/
@[simp] theorem getD_arrOf {n i : ℕ} (f : ℕ → ℕ) (h : i < n) :
    (arrOf n f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, getElem?_arrOf f h]

/-- Storing into an array updates the function it comes from. -/
theorem set_arrOf {n i : ℕ} (f : ℕ → ℕ) (v : ℕ) :
    (arrOf n f).set i v = arrOf n (fun k => if k = i then v else f k) := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_set]
  by_cases hk : k = i
  · subst hk; simp [arrOf]
  · simp [arrOf, hk, Ne.symm hk]

/-! ### Bounded evaluation of concrete syntax

The side condition of every rule below is a bounded evaluation
`e.evalB B σ = some v`. On the concrete syntax of an actual program
these lemmas reduce such a goal to arithmetic: the value of every
subexpression is exhibited, and what is left to prove is that each of
them is below `B`. This is the whole of the value-bound obligation the
pipeline asks for, and it arrives one expression at a time, where the
values are in front of the reader, rather than as a separate pass over
the program. -/

@[simp] theorem evalB_lit_iff {B n v : ℕ} {σ : Env} :
    (Expr.lit n).evalB B σ = some v ↔ v = n ∧ n < B := by
  rw [Expr.evalB, fit_eq_some]

@[simp] theorem evalB_var_iff {B : ℕ} {x : String} {σ : Env} {v : ℕ} :
    (Expr.var x).evalB B σ = some v ↔ v = σ.vars x ∧ σ.vars x < B := by
  rw [Expr.evalB, fit_eq_some]

@[simp] theorem evalB_get_iff {B : ℕ} {a : String} {i : Expr} {σ : Env} {v : ℕ} :
    (Expr.get a i).evalB B σ = some v ↔
      ∃ k, i.evalB B σ = some k ∧ (σ.arrs a)[k]? = some v ∧ v < B := by
  rw [Expr.evalB]
  simp only [Option.bind_eq_some_iff, fit_eq_some]
  constructor
  · rintro ⟨k, hk, u, hu, rfl, hlt⟩; exact ⟨k, hk, hu, hlt⟩
  · rintro ⟨k, hk, hu, hlt⟩; exact ⟨k, hk, v, hu, rfl, hlt⟩

@[simp] theorem evalB_bin_iff {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {v : ℕ} :
    (Expr.bin op e f).evalB B σ = some v ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ v = op.apply m n ∧ v < B := by
  rw [Expr.evalB]
  simp only [Option.bind_eq_some_iff, fit_eq_some]
  constructor
  · rintro ⟨m, hm, n, hn, rfl, hlt⟩; exact ⟨m, n, hm, hn, rfl, hlt⟩
  · rintro ⟨m, n, hm, hn, rfl, hlt⟩; exact ⟨m, hm, n, hn, rfl, hlt⟩

@[simp] theorem evalB_condEq_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.eq e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = (m == n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩

@[simp] theorem evalB_condLt_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.lt e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = decide (m < n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩

/-! ### Introducing a bounded evaluation

The lemmas above are what `simp` needs; these are what `exact` needs.
The side condition of a rule is `e.evalB B σ = some v` with `v` already
named by the caller, and the side condition of the loop rule is the
weaker `∃ v, b.evalB B σ = some v` — a condition whose two operands
have values has one too, whichever it is. Stated as introduction rules
these are discharged by naming the value of each subexpression and its
bound, which is what a caller has in hand, instead of by first guessing
the truth value of the condition and then unfolding it again. -/

theorem evalB_lit {B n : ℕ} {σ : Env} (h : n < B) : (Expr.lit n).evalB B σ = some n :=
  fit_self h

theorem evalB_var {B : ℕ} {x : String} {σ : Env} (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := fit_self h

theorem evalB_get {B : ℕ} {a : String} {i : Expr} {σ : Env} {k v : ℕ}
    (hi : i.evalB B σ = some k) (hk : (σ.arrs a)[k]? = some v) (hv : v < B) :
    (Expr.get a i).evalB B σ = some v := by
  rw [Expr.evalB, hi, Option.bind_some, hk, Option.bind_some, fit_self hv]

theorem evalB_bin {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : op.apply m n < B) :
    (Expr.bin op e f).evalB B σ = some (op.apply m n) := by
  rw [Expr.evalB, he, Option.bind_some, hf, Option.bind_some, fit_self h]

theorem evalB_condEq {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.eq e f).evalB B σ = some (m == n) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

theorem evalB_condLt {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.lt e f).evalB B σ = some (decide (m < n)) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

/-- The `hdef` obligation for the commonest loop condition of all, two
scalars compared: nothing is asked but that both are below the bound. -/
theorem evalB_condLt_vars {B : ℕ} {x y : String} {σ : Env}
    (hx : σ.vars x < B) (hy : σ.vars y < B) :
    ∃ v, (Cond.lt (.var x) (.var y)).evalB B σ = some v :=
  ⟨_, evalB_condLt (evalB_var hx) (evalB_var hy)⟩

/-! ### Counting the size of concrete syntax

An algorithm proof should never be told what a concrete expression
costs; with these the cost of a straight-line block is arithmetic on
numerals. The nine named operators get a lemma each alongside the one
for `bin`, so that a cost computation on a program written with the
abbreviations is simplified by lemmas carrying the same names. -/

@[simp] theorem size_lit (n : ℕ) : (Expr.lit n).size = 1 := rfl

@[simp] theorem size_var (x : String) : (Expr.var x).size = 1 := rfl

@[simp] theorem size_get (a : String) (i : Expr) : (Expr.get a i).size = i.size + 1 := rfl

@[simp] theorem size_bin (op : Bop) (e f : Expr) :
    (Expr.bin op e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_add (e f : Expr) : (Expr.add e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_sub (e f : Expr) : (Expr.sub e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_mul (e f : Expr) : (Expr.mul e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_div (e f : Expr) : (Expr.div e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_and (e f : Expr) : (Expr.and e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_or (e f : Expr) : (Expr.or e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_xor (e f : Expr) : (Expr.xor e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_shiftl (e f : Expr) : (Expr.shiftl e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_shiftr (e f : Expr) : (Expr.shiftr e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_condEq (e f : Expr) : (Cond.eq e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_condLt (e f : Expr) : (Cond.lt e f).size = e.size + f.size + 1 := rfl

/-! ### The bounded judgment -/

theorem Run.of_bigStepB {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    Run B c σ σ' k := ⟨k, le_rfl, h⟩

/-- The plain semantics underneath a `Run`, for the facts that are
about the run and not about the bound. -/
theorem Run.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K) :
    ∃ k ≤ K, BigStep c σ σ' k := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk, hbs.bigStep⟩

/-- Slack may be taken at any point in a proof, not only at the end. -/
theorem Run.mono {B : ℕ} {c : Com} {σ σ' : Env} {K K' : ℕ} (h : Run B c σ σ' K) (hK : K ≤ K') :
    Run B c σ σ' K' := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk.trans hK, hbs⟩

theorem Run.skip {B : ℕ} {σ : Env} : Run B .skip σ σ 1 := .of_bigStepB .skip

theorem Run.assign {B : ℕ} {σ : Env} {x : String} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := .of_bigStepB (.assign h)

theorem Run.store {B : ℕ} {σ : Env} {a : String} {i e : Expr} {idx v : ℕ}
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) :=
  .of_bigStepB (.store hi he hidx)

theorem Run.read {B : ℕ} {σ : Env} {x : String} {v : ℕ} {rest : List ℕ}
    (h : σ.inp = v :: rest) :
    Run B (.read x) σ { σ.setVar x v with inp := rest } 1 := .of_bigStepB (.read h)

theorem Run.write {B : ℕ} {σ : Env} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
    Run B (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size) := .of_bigStepB (.write h)

theorem Run.seq {B : ℕ} {c d : Com} {σ σ' σ'' : Env} {K K' : ℕ}
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') : Run B (.seq c d) σ σ'' (K + K') := by
  obtain ⟨k, hk, hbs⟩ := h
  obtain ⟨k', hk', hbs'⟩ := h'
  exact ⟨k + k', by omega, .seq hbs hbs'⟩

theorem Run.ite_true {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_true hb hbs⟩

theorem Run.ite_false {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_false hb hbs⟩

theorem Run.while_false {B : ℕ} {b : Cond} {c : Com} {σ : Env}
    (hb : b.evalB B σ = some false) : Run B (.while b c) σ σ (1 + b.size) :=
  .of_bigStepB (.while_false hb)

/-! ### The loop rule -/

/-- **The while rule.** Given an invariant `I` whose condition always
evaluates below the bound, and a potential `Φ` out of which one
iteration — the condition test included — pays for itself, the loop
terminates in a state that still satisfies `I` and fails the condition,
at a cost of at most `Φ σ + 1 + b.size`.

Termination is not a separate obligation: an iteration costs at least
one unit, so a potential that pays for it strictly decreases. The
potential form is what makes amortized bounds direct — the cost of a
single iteration need not be bounded at all, only the total.

The conclusion bounds the cost by the potential *drop*, not by the
potential at entry. That is what lets one loop's leftover potential pay
for what happens after it: a nested search whose outer sweep and inner
searches draw on the same budget could not be assembled from the weaker
form, since the outer proof would have to count the inner potential
twice. -/
theorem Run.while_potential {B : ℕ} {b : Cond} {c : Com} (I : Env → Prop) (Φ : Env → ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true →
      ∃ σ' K, Run B c σ σ' K ∧ I σ' ∧ 1 + b.size + K + Φ σ' ≤ Φ σ)
    {σ : Env} (hI : I σ) :
    ∃ σ' K, Run B (.while b c) σ σ' K ∧ I σ' ∧ b.evalB B σ' = some false ∧
      K + Φ σ' ≤ Φ σ + 1 + b.size := by
  suffices H : ∀ n σ, I σ → Φ σ ≤ n →
      ∃ σ' K, Run B (.while b c) σ σ' K ∧ I σ' ∧ b.evalB B σ' = some false ∧
        K + Φ σ' ≤ Φ σ + 1 + b.size from H (Φ σ) σ hI le_rfl
  clear hI σ
  intro n
  induction n with
  | zero =>
      intro σ hI hΦ
      obtain ⟨v, hv⟩ := hdef σ hI
      cases v with
      | false => exact ⟨σ, _, Run.while_false hv, hI, hv, by omega⟩
      | true =>
          obtain ⟨σ₁, K, hrun, _, hpay⟩ := hstep σ hI hv
          omega
  | succ n ih =>
      intro σ hI hΦ
      obtain ⟨v, hv⟩ := hdef σ hI
      cases v with
      | false => exact ⟨σ, _, Run.while_false hv, hI, hv, by omega⟩
      | true =>
          obtain ⟨σ₁, K, hrun, hI₁, hpay⟩ := hstep σ hI hv
          obtain ⟨σ', K', hrun', hI', hfalse, hpay'⟩ := ih σ₁ hI₁ (by omega)
          obtain ⟨k, hk, hbs⟩ := hrun
          obtain ⟨k', hk', hbs'⟩ := hrun'
          exact ⟨σ', 1 + b.size + k + k', ⟨1 + b.size + k + k', le_rfl,
            .while_true hv hbs hbs'⟩, hI', hfalse, by omega⟩

/-! ### The one frame condition that is worth having generically

A phase lemma states its own frame conditions on the variables and
arrays it touches, because those differ from phase to phase. The output
tape is the exception: almost every phase leaves it alone, and it is
syntactically evident which ones do. So it is stated once, for all
commands that contain no `write`, and no invariant has to carry it. -/

/-- The command contains no `write`. -/
def _root_.Lax808846Proofs.Imp.Com.NoWrite : Com → Prop
  | .skip => True
  | .assign _ _ => True
  | .store _ _ _ => True
  | .read _ => True
  | .write _ => False
  | .seq c d => c.NoWrite ∧ d.NoWrite
  | .ite _ c d => c.NoWrite ∧ d.NoWrite
  | .while _ c => c.NoWrite

/-- `skip` contains no `write`.

The statement is the trivial case and is not what the lemma is for: the
`simp` in its proof creates the equation lemmas of `NoWrite` — and the
splitter of its match — *in this package*. They are created on first
use, in the module that uses them, and the use is `simp [Com.NoWrite]`
in whatever algorithm proof invokes `BigStep.out_eq`; done there, in
another package, it leaves that package holding declarations named
under `Lax808846Proofs`, which the archive's namespace rule rejects. Asking
here is enough: every later `simp [Com.NoWrite]` finds the equations
among its imports and creates nothing. -/
theorem _root_.Lax808846Proofs.Imp.Com.noWrite_skip : Com.skip.NoWrite := by
  simp [Com.NoWrite]

/-- A command that contains no `write` leaves the output tape alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.out_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) : c.NoWrite → σ'.out = σ.out := by
  induction h with
  | skip => intro _; rfl
  | assign _ => intro _; rfl
  | store _ _ _ => intro _; rfl
  | seq _ _ ih ih' => intro hc; rw [ih' hc.2, ih hc.1]
  | ite_true _ _ ih => intro hc; exact ih hc.1
  | ite_false _ _ ih => intro hc; exact ih hc.2
  | while_true _ _ _ ih ih' => intro hc; rw [ih' hc, ih hc]
  | while_false _ => intro _; rfl
  | read _ => intro _; rfl
  | write _ => intro hc; exact absurd hc not_false

theorem Run.out_eq {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hc : c.NoWrite) : σ'.out = σ.out := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.out_eq hc

end Lax808846Proofs.Reasoning

end SourceModule81
-- Lax808846Proofs.Frame
section SourceModule83

/-!
The frame rule: what a run *cannot* have changed, read off its syntax.

Almost every statement about a phase of an algorithm is half functional
and half negative. The functional half says what the phase computed; the
negative half says that everything else is where it was. Written by
hand, the negative half is a universally quantified conjunct per lemma —
`∀ y, y ≠ "ro" → y ≠ "cnted" → ρ'.vars y = ρ.vars y` — which the caller
then has to destructure again at every use, and which has to be
re-established by hand every time two phases are composed.

It need not be written at all. Which scalars a command may assign to,
which arrays it may store into, and whether it touches the input tape
are all *syntactic*, and the environment of `Imp` is aliasing-free, so
the syntactic answer is the true one. This file computes the three
answers as `Com.wvars`, `Com.warrs` and `Com.reads`, and proves the
three frame theorems by the induction that `BigStep.out_eq` already
does for the output tape.

A call site then pays `by decide` — or `by simp`, which is faster on
long lists of string literals — against the concrete syntax of its own
program, in place of carrying and destructuring a quantified hypothesis.
The four `Env` fields are covered uniformly: `vars` by `Run.frame_var`,
`arrs` by `Run.frame_arr`, `inp` by `Run.frame_inp` and `out` by
`Run.out_eq` of `Reasoning`, whose `Com.NoWrite` is the same idea
predating this file.

The lists are over-approximations, deliberately: `wvars` of an `ite`
unions both branches rather than asking which one runs, and `while`
takes its body's whether or not the loop turns at all. A frame condition
is wanted for names the command never mentions, and for those the crude
answer is already exact.
-/

namespace Lax808846Proofs.Imp

/-- The command contains a `read`, so it may consume the input tape. -/
def Com.reads : Com → Prop
  | .skip => False
  | .assign _ _ => False
  | .store _ _ _ => False
  | .seq c d => c.reads ∨ d.reads
  | .ite _ c d => c.reads ∨ d.reads
  | .while _ c => c.reads
  | .read _ => True
  | .write _ => False

/-- `Com.reads` is decided by the same recursion that defines it, so a
call site discharges `¬ c.reads` on concrete syntax by `decide`. -/
def Com.decReads : (c : Com) → Decidable c.reads
  | .skip => decidable_of_iff False (by rw [Com.reads])
  | .assign _ _ => decidable_of_iff False (by rw [Com.reads])
  | .store _ _ _ => decidable_of_iff False (by rw [Com.reads])
  | .seq c d =>
      have := c.decReads
      have := d.decReads
      decidable_of_iff (c.reads ∨ d.reads) (by rw [Com.reads])
  | .ite _ c d =>
      have := c.decReads
      have := d.decReads
      decidable_of_iff (c.reads ∨ d.reads) (by rw [Com.reads])
  | .while _ c =>
      have := c.decReads
      decidable_of_iff c.reads (by rw [Com.reads])
  | .read _ => decidable_of_iff True (by rw [Com.reads])
  | .write _ => decidable_of_iff False (by rw [Com.reads])

/-! ### Equation lemmas, materialized here

`Com.wvars`, `Com.warrs` and `Com.reads` are defined by `match`, so
their equation lemmas and match splitters are created on first use.
Downstream a first use is `simp [Com.wvars]` inside some algorithm
proof, and creating them there leaves *that* package holding
declarations named under `Lax808846Proofs`, which the archive's namespace
rule rejects. These three trivial statements ask for them here; every
later `simp` finds them among its imports and creates nothing. This is
the standing kit rule, and it applies to every match-defined function
this kit ever exports. -/

@[simp] theorem Com.wvars_skip : Com.skip.wvars = [] := by simp [Com.wvars]

@[simp] theorem Com.warrs_skip : Com.skip.warrs = [] := by simp [Com.warrs]

@[simp] theorem Com.not_reads_skip : ¬ Com.skip.reads := by simp [Com.reads]

end Lax808846Proofs.Imp

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp

/-! ### The three frame theorems

Each is the induction of `BigStep.out_eq`, driven by the syntactic
over-approximation instead of by a hand-written predicate. They are
stated on `BigStep` — where the induction lives — and then on `Run`,
which is what an algorithm proof has in hand. -/

/-- A run leaves every scalar the command cannot assign to alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.vars_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) {y : String} (hy : y ∉ c.wvars) : σ'.vars y = σ.vars y := by
  induction h with
  | skip => rfl
  | assign _ => simp only [Com.wvars, List.mem_singleton] at hy; simp [Env.setVar, hy]
  | store _ _ _ => rfl
  | seq _ _ ih ih' =>
      simp only [Com.wvars, List.mem_append, not_or] at hy
      rw [ih' hy.2, ih hy.1]
  | ite_true _ _ ih => simp only [Com.wvars, List.mem_append, not_or] at hy; exact ih hy.1
  | ite_false _ _ ih => simp only [Com.wvars, List.mem_append, not_or] at hy; exact ih hy.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.wvars] at hy
      rw [ih' (by simpa [Com.wvars] using hy), ih hy]
  | while_false _ => rfl
  | read _ => simp only [Com.wvars, List.mem_singleton] at hy; simp [Env.setVar, hy]
  | write _ => rfl

/-- A run leaves every array the command cannot store into alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.arrs_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) {a : String} (ha : a ∉ c.warrs) : σ'.arrs a = σ.arrs a := by
  induction h with
  | skip => rfl
  | assign _ => rfl
  | store _ _ _ => simp only [Com.warrs, List.mem_singleton] at ha; simp [Env.setArr, ha]
  | seq _ _ ih ih' =>
      simp only [Com.warrs, List.mem_append, not_or] at ha
      rw [ih' ha.2, ih ha.1]
  | ite_true _ _ ih => simp only [Com.warrs, List.mem_append, not_or] at ha; exact ih ha.1
  | ite_false _ _ ih => simp only [Com.warrs, List.mem_append, not_or] at ha; exact ih ha.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.warrs] at ha
      rw [ih' (by simpa [Com.warrs] using ha), ih ha]
  | while_false _ => rfl
  | read _ => rfl
  | write _ => rfl

/-- A run of a command containing no `read` leaves the input tape
alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.inp_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) (hr : ¬ c.reads) : σ'.inp = σ.inp := by
  induction h with
  | skip => rfl
  | assign _ => rfl
  | store _ _ _ => rfl
  | seq _ _ ih ih' =>
      simp only [Com.reads, not_or] at hr
      rw [ih' hr.2, ih hr.1]
  | ite_true _ _ ih => simp only [Com.reads, not_or] at hr; exact ih hr.1
  | ite_false _ _ ih => simp only [Com.reads, not_or] at hr; exact ih hr.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.reads] at hr
      rw [ih' (by simpa [Com.reads] using hr), ih hr]
  | while_false _ => rfl
  | read _ => exact absurd (by rw [Com.reads]; trivial) hr
  | write _ => rfl

/-- **The frame rule for scalars.** A name outside `c.wvars` has the
value it had. On concrete syntax the hypothesis is `by decide`.

The name is explicit: these are used inside `rw` chains, where the
alternative is an `(y := _)` at every step. -/
theorem Run.frame_var {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (y : String) (hy : y ∉ c.wvars) : σ'.vars y = σ.vars y := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.vars_eq hy

/-- **The frame rule for arrays.** -/
theorem Run.frame_arr {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (a : String) (ha : a ∉ c.warrs) : σ'.arrs a = σ.arrs a := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.arrs_eq ha

/-- **The frame rule for the input tape.** -/
theorem Run.frame_inp {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hr : ¬ c.reads) : σ'.inp = σ.inp := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.inp_eq hr

end Lax808846Proofs.Reasoning

end SourceModule83

end

end

-- FunctionalListSupport
section

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

noncomputable section

namespace Lax689794Proofs.Fun
open ToVal
@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := rfl
end Lax689794Proofs.Fun
-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_bool (b : Bool) : toVal b = Val.nat (if b then 1 else 0) := by rfl
@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

@[simp] theorem toVal_true : toVal true = Val.nat 1 := by rfl

@[simp] theorem toVal_false : toVal false = Val.nat 0 := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

@[simp] theorem toVal_some (a : α) : toVal (some a) = Val.cons (Val.nat 1) (toVal a) := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

@[simp] theorem toVal_empty_finset : toVal (∅ : Finset ℕ) = Val.nat 0 := by
  rw [toVal_finset]; simp

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_le_of_mem {a : α} {l : List α} (h : a ∈ l) : sz a ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sz_append (l₁ l₂ : List α) : sz (l₁ ++ l₂) + 1 = sz l₁ + sz l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

@[simp] theorem mx_nat (n : ℕ) : mx n = n := by rfl

@[simp] theorem mx_nil : mx ([] : List α) = 0 := by rfl

theorem mx_cons (a : α) (l : List α) : mx (a :: l) = max (mx a) (mx l) := rfl

theorem mx_list_le {l : List α} {M : ℕ} : mx l ≤ M ↔ ∀ a ∈ l, mx a ≤ M := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mx_cons, ih]

theorem mx_finset_le {S : Finset ℕ} {M : ℕ} : mx S ≤ M ↔ ∀ a ∈ S, a ≤ M := by
  have : mx S = mx (S.sort (· ≤ ·)) := rfl
  rw [this, mx_list_le]; simp

end sizes

end Lax689794Proofs.Fun

end SourceModule45
-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.refl (Δ : ℕ → Option Tm) : Δ ⊑ Δ := fun _ _ h => h

theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

/-- Union of two tables; the left one has priority. -/
def orElseΔ (Δ₁ Δ₂ : ℕ → Option Tm) : ℕ → Option Tm := fun f => (Δ₁ f).or (Δ₂ f)

theorem Ext.orElse_left (Δ₁ Δ₂ : ℕ → Option Tm) : Δ₁ ⊑ orElseΔ Δ₁ Δ₂ := by
  intro f b h; simp [orElseΔ, h]

theorem Ext.orElse_right {Δ₁ Δ₂ : ℕ → Option Tm} (hd : ∀ f b, Δ₂ f = some b → Δ₁ f = none) :
    Δ₂ ⊑ orElseΔ Δ₁ Δ₂ := by
  intro f b h; simp [orElseΔ, hd f b h, h]

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem Ext.layer_mono {base : ℕ → Option Tm} {lo : ℕ} {tbl tbl' : ℕ → Option Tm} (h : tbl ⊑ tbl') :
    layerΔ base lo tbl ⊑ layerΔ base lo tbl' := by
  intro f b hf
  by_cases hlo : lo ≤ f
  · simp only [layerΔ, hlo, if_true] at hf ⊢; exact h f b hf
  · simpa [layerΔ, hlo] using hf

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem mul {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m * n < B) (hv : v = .nat (m * n)) :
    EvLe Δ B ρ (.mul a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .mul e₁ e₂ hm⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

theorem mono {c' : ℕ} (h : Runs Δ B f xs y c) (hc : c ≤ c') : Runs Δ B f xs y c' := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hb, d, Nat.le_trans hd hc, e⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46
-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_take : Δ fTake = some takeTm := rfl

theorem Δ_drop : Δ fDrop = some dropTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_filter : Δ fFilter = some filterTm := rfl

theorem Δ_foldl : Δ fFoldl = some foldlTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

theorem Δ_rangeAux : Δ fRangeAux = some rangeAuxTm := rfl

theorem Δ_range : Δ fRange = some rangeTm := rfl

theorem Δ_eqV : Δ fEqV = some eqVTm := rfl

theorem Δ_max : Δ fMax = some maxTm := rfl

/-- total cost of the calls made by a left fold. -/
def foldCost {α β : Type} (g : β → α → β) (cf : β → α → ℕ) : β → List α → ℕ
  | _, [] => 0
  | b, a :: l => cf b a + foldCost g cf (g b a) l

theorem Δ_mem : Δ fMem = some memTm := rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
    · simp; omega

theorem take_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fTake [toVal n, toVal xs] (toVal (xs.take n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_take) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.lit; omega; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs7103_18 ?hrun7103_18);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
         (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · simp; omega

theorem drop_runs (n : ℕ) (xs : List α) (hB : 1 < B) :
    Runs Δ' B fDrop [toVal n, toVal xs] (toVal (xs.drop n)) (20 * min n xs.length + 12) := by
  induction xs generalizing n with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; simp)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_drop) ?_
    cases n with
    | zero =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.var; rfl)
      · simp
    | succ n =>
      have ih := ih n
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs7608_15 ?hrun7608_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.sub); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLe.lit); (on_goal 8 => apply EvLL.cons);
         (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem filter_runs (fid : ℕ) (ctx : Val) (p : α → Bool) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (p a)) (cf a)) :
    Runs Δ' B fFilter [.nat fid, ctx, toVal l] (toVal (l.filter p)) (24 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp
    · simp only [hp] at h1
      simp only [List.filter_cons, hp, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft8950_7 ?hargs8950_7 ?hrun8950_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.cons; apply EvLe.fst;
         apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs8950_23 ?hrun8950_23);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp; omega
    · simp only [hp] at h1
      simp only [List.filter_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft9069_7 ?hargs9069_7 ?hrun9069_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply Runs.evle ?hargs9069_20 ?hrun9069_20; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp; omega

theorem foldl_runs (fid : ℕ) (ctx : Val) (g : β → α → β) (cf : β → α → ℕ) (P : β → Prop) (b : β)
    (l : List α) (hP : P b) (hstep : ∀ b' a, P b' → a ∈ l → P (g b' a))
    (hf : ∀ b' a, P b' → a ∈ l → Runs Δ' B fid [ctx, toVal b', toVal a] (toVal (g b' a)) (cf b' a)) :
    Runs Δ' B fFoldl [.nat fid, ctx, toVal b, toVal l] (toVal (l.foldl g b))
      (18 * l.length + 6 + foldCost g cf b l) := by
  induction l generalizing b with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_foldl) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [foldCost]
  | cons a l ih =>
    have h1 := hf b a hP (List.mem_cons_self ..)
    have ih := ih (g b a) (hstep b a hP (List.mem_cons_self ..))
      (fun b' x hb hx => hstep b' x hb (List.mem_cons_of_mem _ hx))
      (fun b' x hb hx => hf b' x hb (List.mem_cons_of_mem _ hx))
    refine Runs.mk (hΔ _ _ Δ_foldl) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10001_6 ?hrun10001_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle_v ?hft10001_12 ?hargs10001_12 ?hrun10001_12);
       (on_goal 10 => apply EvLe.var); (on_goal 9 => rfl); (on_goal 8 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp [foldCost]; omega

theorem flatMap_runs (fid : ℕ) (ctx : Val) (g : α → List β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fFlatMap [.nat fid, ctx, toVal l] (toVal (l.flatMap g))
      ((l.map (fun a => cf a + 10 * (g a).length + 20)).sum + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := append_runs hΔ B (g a) (l.flatMap g)
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10712_6 ?hrun10712_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle_v ?hft10712_8 ?hargs10712_8 ?hrun10712_8);
       (on_goal 8 => apply EvLe.var); (on_goal 7 => rfl); (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs10712_21 ?hrun10712_21);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp; omega

theorem rangeAux_runs (k : ℕ) : ∀ (i : ℕ), i + k + 2 < B →
    Runs Δ' B fRangeAux [toVal i, toVal (i + k)] (toVal (List.range' i k)) (24 * k + 10) := by
  induction k with
  | zero =>
    intro i hB
    refine Runs.mk (hΔ _ _ Δ_rangeAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.lit; omega; rfl)
    · simp
  | succ k ih =>
    intro i hB
    have ih := ih (i + 1) (by omega)
    rw [show i + 1 + k = i + (k + 1) by omega] at ih
    refine Runs.mk (hΔ _ _ Δ_rangeAux) ?_
    rw [List.range'_succ]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply Runs.evle ?hargs12124_10 ?hrun12124_10);
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.add);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => assumption); rfl)
    · simp; omega

theorem range_runs (n : ℕ) (hB : n + 2 < B) :
    Runs Δ' B fRange [toVal n] (toVal (List.range n)) (24 * n + 16) := by
  have h := rangeAux_runs hΔ B n 0 (by omega)
  simp only [Nat.zero_add] at h
  rw [List.range_eq_range']
  refine Runs.mk (hΔ _ _ Δ_range) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs12436_0 ?hrun12436_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem max_runs (a b : ℕ) : Runs Δ' B fMax [toVal a, toVal b] (toVal (max a b)) 8 := by
  refine Runs.mk (hΔ _ _ Δ_max) ?_
  by_cases h : a < b
  · have : max a b = b := max_eq_right h.le
    rw [this]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp [ * ]; apply EvLe.var; rfl)
    · simp
  · have : max a b = a := max_eq_left (by omega)
    rw [this]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp [ * ]; apply EvLe.var; rfl)
    · simp

/-- structural equality of values, for any Boolean `b` recording the answer. -/
theorem eqV_runs (hB : 1 < B) (u : Val) : ∀ (v : Val) (b : Bool), (b = true ↔ u = v) →
    Runs Δ' B fEqV [u, v] (toVal b) (30 * min u.size v.size) := by
  induction u with
  | nat m =>
    intro v b hb
    refine Runs.mk (hΔ _ _ Δ_eqV) ?_
    cases v with
    | nat n =>
      cases b with
      | true =>
        have : m = n := by simpa using hb.1 rfl
        subst this
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.eq; apply EvLe.var;
           (on_goal 2 => apply EvLe.var); rfl; rfl; simp)
        · simp [Val.size]
      | false =>
        have : m ≠ n := fun h => by simpa using hb.2 (by rw [h])
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.eq; apply EvLe.var;
           (on_goal 2 => apply EvLe.var); rfl; rfl; simp [ * ])
        · simp [Val.size]
    | cons c d =>
      cases b with
      | true => exact absurd (hb.1 rfl) (by simp)
      | false =>
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
        · simp [Val.size]
  | cons a b iha ihb =>
    intro v bb hb
    refine Runs.mk (hΔ _ _ Δ_eqV) ?_
    cases v with
    | nat n =>
      cases bb with
      | true => exact absurd (hb.1 rfl) (by simp)
      | false =>
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · simp [Val.size]
    | cons c d =>
      classical
      by_cases hac : a = c
      · subst hac
        have h1 := iha a true (by simp)
        have h2 := ihb d bb (by simpa using hb)
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs14102_13 ?hrun14102_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply Runs.evle ?hargs14102_25 ?hrun14102_25; (on_goal 4 => apply EvLL.cons);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · simp [Val.size]; omega
      · have hbb : bb = false := by
          cases bb
          · rfl
          · exact absurd (Val.cons.inj (hb.1 rfl)).1 hac
        subst hbb
        have h1 := iha c false (by simpa using hac)
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply Runs.evle ?hargs14372_13 ?hrun14372_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
        · simp [Val.size]; omega

theorem eqV_runs_typed (hB : 1 < B) (a b : α) (bb : Bool) (hb : bb = true ↔ a = b) :
    Runs Δ' B fEqV [toVal a, toVal b] (toVal bb) (30 * min (sz a) (sz b)) :=
  eqV_runs hΔ B hB (toVal a) (toVal b) bb (by rw [hb]; exact ⟨fun h => h ▸ rfl, fun h => ToVal.inj h⟩)

theorem mem_runs (hB : 1 < B) (a : α) (l : List α) (b : Bool) (hb : b = true ↔ a ∈ l) :
    Runs Δ' B fMem [toVal a, toVal l] (toVal b) ((30 * sz a + 24) * (l.length + 1) + 8) := by
  induction l generalizing b with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_mem) ?_
    have : b = false := by cases b <;> simp_all
    subst this
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons x l ih =>
    refine Runs.mk (hΔ _ _ Δ_mem) ?_
    by_cases hax : a = x
    · subst hax
      have h1 := eqV_runs_typed hΔ B hB a a true (by simp)
      have : b = true := hb.2 (by simp)
      subst this
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs15307_7 ?hrun15307_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl)
      · simp only [List.length_cons]
        have := min_le_left (sz a) (sz a)
        nlinarith
    · have h1 := eqV_runs_typed hΔ B hB a x false (by simpa using hax)
      have ih := ih b (by simpa [hax] using hb)
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs15557_7 ?hrun15557_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl; apply Runs.evle ?hargs15557_18 ?hrun15557_18;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
         (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]
        have := min_le_left (sz a) (sz x)
        nlinarith

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

end

end

-- CertifiedEvaluator
section

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

noncomputable section


noncomputable section

namespace Lax689794Proofs.Fun.VM.Ram
def wordMax (xs : List ℕ) := xs.foldr max 0
theorem wordMax_lt {l : List ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ v∈l,v < B) : wordMax l < B := by
  induction l with
  | nil => simpa [wordMax] using hB
  | cons a l ih =>
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have head := h a (by simp)
    simp only [wordMax,List.foldr_cons] at *
    omega
end Lax689794Proofs.Fun.VM.Ram

namespace WordRAM.Functional
def polynomialKP (A h : ℕ) : Lax689794Proofs.Fun.VM.Ram.KP := ⟨A,1,1,h⟩
end WordRAM.Functional

namespace Lax689794Proofs.Fun.Load
open Lax689794Proofs.Fun.VM.Ram Lax689794Proofs.Fun.ToVal Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def progLen (Δ : ℕ → Option Tm) (N entry : ℕ) := (WordRAM.Functional.compile_word_list_evaluator Δ N entry).choose
def certifiedEvaluator (Δ : ℕ → Option Tm) (N entry A h : ℕ) :=
  ((WordRAM.Functional.compile_word_list_evaluator Δ N entry).choose_spec A h).choose
def rawCom (Δ : ℕ → Option Tm) (N entry : ℕ) (p : KP) := (certifiedEvaluator Δ N entry p.c0 p.c3).1
def kappa (Δ : ℕ → Option Tm) (N entry : ℕ) (p : KP) := (certifiedEvaluator Δ N entry p.c0 p.c3).2
def rawK (p : KP) (x : List ℕ) := p.k x.length 0
def rawB (p : KP) (x : List ℕ) := bexp (wordMax x) (rawK p x)
def rawCost (Δ : ℕ → Option Tm) (N entry : ℕ) (p : KP) (x : List ℕ) := kappa Δ N entry p*(rawK p x+x.length+1)
def rawBi (Δ : ℕ → Option Tm) (N entry : ℕ) (p : KP) (x : List ℕ) :=
  2*rawB p x+4*(rawK p x+x.length+8)+kappa Δ N entry p
def rawW (Δ : ℕ → Option Tm) (N entry : ℕ) (p : KP) (x : List ℕ) :=
  (rawB p x+x.length+1)+progLen Δ N entry+rawB p x+3*rawK p x+3
theorem bexp_gt_K (M K : ℕ) : K < bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M+K+2)]

theorem polynomial_word_run (Δ : ℕ → Option Tm) {N : ℕ} (domain : ∀ f,N ≤ f → Δ f=none)
    (entry A h : ℕ) (large : 1 ≤ A) {input output : List ℕ} (nonempty : input≠[]) :
    let p := WordRAM.Functional.polynomialKP A h
    Runs Δ (rawB p input) entry [toVal input] (toVal output) (rawK p input) → output.length ≤ rawK p input →
    ∃ t,Run (rawBi Δ N entry p input) (rawCom Δ N entry p)
      ((initEnv (fun _ => rawW Δ N entry p input+1) input).setVar "tot" input.length) t (rawCost Δ N entry p input) ∧ t.out=output := by
  intro p
  have eq : rawK p input=A*(input.length+1)^h := by simp [rawK,p,WordRAM.Functional.polynomialKP,KP.k]
  have get := ((WordRAM.Functional.compile_word_list_evaluator Δ N entry).choose_spec A h).choose_spec input output
  unfold rawBi rawW rawCost rawB
  rw [eq]
  simpa only [wordMax,bexp,kappa,rawCom,progLen,certifiedEvaluator,p,WordRAM.Functional.polynomialKP] using get domain large nonempty

end Lax689794Proofs.Fun.Load
end

end

end

-- BackreferenceMatching.Functional.ToVal
section
namespace Lax689794Proofs.Fun
open ToVal
instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩
section simps
variable {α β : Type} [ToVal α] [ToVal β]
end simps
section sizes
variable {α β : Type} [ToVal α] [ToVal β]
end sizes
end Lax689794Proofs.Fun
end

-- BackreferenceMatching.Functional.Kit
section
section
namespace Lax689794Proofs.Fun
theorem Ev.weaken {Δ Δ' : ℕ → Option Tm} {B B' : ℕ} (hΔ : Δ ⊑ Δ') (hB : B ≤ B')
    {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) : Ev Δ' B' ρ t v c := by
  induction h using Ev.rec (motive_2 := fun ρ ts vs c _ => EvL Δ' B' ρ ts vs c)
  · rename_i h; exact .lit (Nat.lt_of_lt_of_le h hB)
  · rename_i h; exact .var h
  · rename_i _ _ hm iha ihb; exact .add iha ihb (Nat.lt_of_lt_of_le hm hB)
  · rename_i _ _ iha ihb; exact .sub iha ihb
  · rename_i _ _ hm iha ihb; exact .mul iha ihb (Nat.lt_of_lt_of_le hm hB)
  · rename_i _ _ iha ihb; exact .lt iha ihb
  · rename_i _ _ iha ihb; exact .eq iha ihb
  · rename_i _ _ iha ihb; exact .cons iha ihb
  · rename_i _ iha; exact .fst iha
  · rename_i _ iha; exact .snd iha
  · rename_i _ iha; exact .isNatT iha
  · rename_i _ iha; exact .isNatF iha
  · rename_i _ hn _ ihc iht; exact .iteT ihc hn iht
  · rename_i _ _ ihc ihe; exact .iteF ihc ihe
  · rename_i _ _ iha ihb; exact .letE iha ihb
  · rename_i _ hf _ ihargs ihbody; exact .call ihargs (hΔ _ _ hf) ihbody
  · rename_i _ _ hf _ ihft ihargs ihbody; exact .callv ihft ihargs (hΔ _ _ hf) ihbody
  · exact .nil
  · rename_i _ _ iht ihts; exact .cons iht ihts
namespace EvLe
variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}
end EvLe
namespace EvLL
variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}
end EvLL
namespace Runs
variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}
theorem weaken {Δ' : ℕ → Option Tm} {B' : ℕ} (hΔ : Δ ⊑ Δ') (hB : B ≤ B') (h : Runs Δ B f xs y c) :
    Runs Δ' B' f xs y c := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hΔ _ _ hb, d, hd, e.weaken hΔ hB⟩
end Runs
end Lax689794Proofs.Fun
end
section
namespace Lax689794Proofs.Fun
end Lax689794Proofs.Fun
end
end

-- BackreferenceMatching.ZeroRead
section
namespace BackreferenceMatching
variable {q : ℕ}
theorem run_seq_iff {e f : Expr q} {ρ τ : Valuation q} {w : Word q} {n : ℕ} :
    Run (.seq e f) ρ w τ n ↔
      ∃ u v σ i j, Run e ρ u σ i ∧ Run f σ v τ j ∧ w = u ++ v ∧ n = i + j := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => exact ⟨_, _, _, _, _, h₁, h₂, rfl, rfl⟩
  · rintro ⟨u,v,σ,i,j,h₁,h₂,rfl,rfl⟩
    exact .seq h₁ h₂
/-- The control choices of a complete run may be replayed from any store.
Only the emitted word and final store may change. -/
theorem Run.replay {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (ρ' : Valuation q) : ∃ v τ, Run e ρ' v τ i := by
  induction h generalizing ρ' with
  | eps => exact ⟨_, _, .eps _⟩
  | letter => exact ⟨_, _, .letter _ _⟩
  | left _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,τ,.left hv⟩
  | right _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,τ,.right hv⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u,σ,hu⟩ := ih₁ ρ'
    obtain ⟨v,τ,hv⟩ := ih₂ σ
    exact ⟨_,τ,.seq hu hv⟩
  | starZero => exact ⟨_,_,.starZero _ _⟩
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨u,σ,hu⟩ := ih₁ ρ'
    obtain ⟨v,τ,hv⟩ := ih₂ σ
    exact ⟨_,τ,.starStep hu hv⟩
  | capture x _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,_,.capture x hv⟩
  | read => exact ⟨_,_,.read _ _⟩
/-- A star run is a finite sequence of body runs, with the store passed
from each factor to the next. -/
inductive Iter (e : Expr q) : Valuation q → Word q → Valuation q → ℕ → Prop where
  | nil (ρ : Valuation q) : Iter e ρ [] ρ 0
  | cons {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
      (head : Run e ρ u σ i) (tail : Iter e σ v τ j) : Iter e ρ (u ++ v) τ (i + j)
theorem run_star_iff {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.star e) ρ w σ i ↔ Iter e ρ w σ i := by
  constructor
  · intro h
    generalize he : Expr.star e = g at h
    induction h with
    | starZero => cases he; exact .nil _
    | starStep h₁ _ _ ih => cases he; exact .cons h₁ (ih rfl)
    | _ => cases he
  · intro h
    induction h with
    | nil => exact .starZero _ _
    | cons head _ ih => exact .starStep head ih
theorem Iter.append {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
    (h : Iter e ρ u σ i) (h' : Iter e σ v τ j) : Iter e ρ (u ++ v) τ (i + j) := by
  induction h with
  | nil => simpa using h'
  | cons head _ ih => simpa [List.append_assoc, Nat.add_assoc] using Iter.cons head (ih h')
theorem star_append {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
    (h : Run (.star e) ρ u σ i) (h' : Run (.star e) σ v τ j) :
    Run (.star e) ρ (u ++ v) τ (i + j) :=
  run_star_iff.mpr ((run_star_iff.mp h).append (run_star_iff.mp h'))
theorem mem_regex_star_cons {r : Reg q} {u v : Word q}
    (hu : u ∈ r.matches') (hv : v ∈ r.star.matches') : u ++ v ∈ r.star.matches' := by
  obtain ⟨chunks, rfl, h⟩ := Language.mem_kstar.mp hv
  exact Language.mem_kstar.mpr ⟨u :: chunks, rfl, by simpa using And.intro hu h⟩
theorem Run.zero_mem {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 0) : w ∈ (zeroRegex e).matches' := by
  induction h with
  | eps => rfl
  | letter => rfl
  | left _ ih => exact Or.inl (ih hi)
  | right _ ih => exact Or.inr (ih hi)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hi
    exact Language.append_mem_mul (ih₁ h₁) (ih₂ h₂)
  | starZero => exact Language.nil_mem_kstar _
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hi
    exact mem_regex_star_cons (ih₁ h₁) (ih₂ h₂)
  | capture _ _ ih => exact ih hi
  | read => contradiction
theorem run_of_zero_mem (e : Expr q) (ρ : Valuation q) {w : Word q}
    (hw : w ∈ (zeroRegex e).matches') : ∃ σ, Run e ρ w σ 0 := by
  induction e generalizing ρ w with
  | zero => exact False.elim hw
  | eps => obtain rfl : w = [] := hw; exact ⟨_, .eps _⟩
  | letter a => obtain rfl : w = [a] := hw; exact ⟨_, .letter _ _⟩
  | read => exact False.elim hw
  | alt e f ih₁ ih₂ =>
    rcases (Language.mem_add _ _ _).mp hw with h | h
    · obtain ⟨σ,hσ⟩ := ih₁ ρ h
      exact ⟨σ,.left hσ⟩
    · obtain ⟨σ,hσ⟩ := ih₂ ρ h
      exact ⟨σ,.right hσ⟩
  | seq e f ih₁ ih₂ =>
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨σ,hσ⟩ := ih₁ ρ hu
    obtain ⟨τ,hτ⟩ := ih₂ σ hv
    exact ⟨τ,.seq hσ hτ⟩
  | star e ih =>
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks generalizing ρ with
    | nil => exact ⟨_,.starZero _ _⟩
    | cons u us rec =>
      obtain ⟨σ,hσ⟩ := ih ρ (hc u (.head _))
      obtain ⟨τ,hτ⟩ := rec σ (fun v hv => hc v (.tail _ hv))
      exact ⟨τ,.starStep hσ hτ⟩
  | capture x e ih =>
    obtain ⟨σ,hσ⟩ := ih ρ hw
    exact ⟨_,.capture x hσ⟩
theorem zeroRegex_size (e : Expr q) : regSize (zeroRegex e) ≤ e.size := by
  induction e <;> simp_all [zeroRegex, regSize, Expr.size] <;> omega
end BackreferenceMatching
end

-- BackreferenceMatching.LastCapture
section
namespace BackreferenceMatching
variable {q : ℕ}
def CaptureFrame.describes (p : CaptureFrame q) (w value : Word q) : Prop :=
  ∃ u v, u ∈ p.lead.matches' ∧ value ∈ p.saved.matches' ∧ v ∈ p.trail.matches' ∧
    w = u ++ value ++ v
theorem CaptureFrame.prepend_iff (r : Reg q) (p : CaptureFrame q) (w value : Word q) :
    (p.prepend r).describes w value ↔
      ∃ u v, u ∈ r.matches' ∧ p.describes v value ∧ w = u ++ v := by
  constructor
  · rintro ⟨a,b,ha,hv,hb,rfl⟩
    obtain ⟨u,hu,v,hm,rfl⟩ := Language.mem_mul.mp ha
    exact ⟨u,_,hu,⟨v,b,hm,hv,hb,rfl⟩,by simp [List.append_assoc]⟩
  · rintro ⟨u,v,hu,⟨a,b,ha,hv,hb,rfl⟩,rfl⟩
    exact ⟨u ++ a,b,Language.append_mem_mul hu ha,hv,hb,by simp [List.append_assoc]⟩
theorem CaptureFrame.append_iff (r : Reg q) (p : CaptureFrame q) (w value : Word q) :
    (p.append r).describes w value ↔
      ∃ u v, p.describes u value ∧ v ∈ r.matches' ∧ w = u ++ v := by
  constructor
  · rintro ⟨a,b,ha,hv,hb,rfl⟩
    obtain ⟨u,hu,v,hm,rfl⟩ := Language.mem_mul.mp hb
    exact ⟨_,v,⟨a,u,ha,hv,hu,rfl⟩,hm,by simp [List.append_assoc]⟩
  · rintro ⟨u,v,⟨a,b,ha,hv,hb,rfl⟩,hm,rfl⟩
    exact ⟨a,b ++ v,ha,hv,Language.append_mem_mul hb hm,by simp [List.append_assoc]⟩
theorem starFrame_iff (x : ℕ) (e : Expr q) (p : CaptureFrame q) (w value : Word q) :
    (starFrame x e p).describes w value ↔
      ∃ u m v, u ∈ (zeroRegex e).star.matches' ∧ p.describes m value ∧
        v ∈ (noWrite x e).star.matches' ∧ w = u ++ m ++ v := by
  constructor
  · intro h
    obtain ⟨a,v,ha,hv,rfl⟩ := (CaptureFrame.append_iff ..).mp h
    obtain ⟨u,m,hu,hm,rfl⟩ := (CaptureFrame.prepend_iff ..).mp ha
    exact ⟨u,m,v,hu,hm,hv,rfl⟩
  · rintro ⟨u,m,v,hu,hm,hv,rfl⟩
    exact (CaptureFrame.append_iff ..).mpr
      ⟨_,v,(CaptureFrame.prepend_iff ..).mpr ⟨u,m,hu,hm,rfl⟩,hv,rfl⟩
theorem run_of_noWrite (x : ℕ) (e : Expr q) (ρ : Valuation q) {w : Word q}
    (hw : w ∈ (noWrite x e).matches') : ∃ σ, Run e ρ w σ 0 ∧ σ x = ρ x := by
  induction e generalizing ρ w with
  | zero => exact False.elim hw
  | eps => obtain rfl : w = [] := hw; exact ⟨_, .eps _, rfl⟩
  | letter a => obtain rfl : w = [a] := hw; exact ⟨_, .letter _ _, rfl⟩
  | read => exact False.elim hw
  | alt e f ih₁ ih₂ =>
    rcases (Language.mem_add _ _ _).mp hw with h | h
    · obtain ⟨σ,hs,hx⟩ := ih₁ ρ h
      exact ⟨σ,.left hs,hx⟩
    · obtain ⟨σ,hs,hx⟩ := ih₂ ρ h
      exact ⟨σ,.right hs,hx⟩
  | seq e f ih₁ ih₂ =>
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨σ,hs,hx⟩ := ih₁ ρ hu
    obtain ⟨τ,ht,hy⟩ := ih₂ σ hv
    exact ⟨τ,.seq hs ht,hy.trans hx⟩
  | star e ih =>
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks generalizing ρ with
    | nil => exact ⟨_,.starZero _ _,rfl⟩
    | cons u us rec =>
      obtain ⟨σ,hs,hx⟩ := ih ρ (hc u (.head _))
      obtain ⟨τ,ht,hy⟩ := rec σ (fun v hv => hc v (.tail _ hv))
      exact ⟨τ,.starStep hs ht,hy.trans hx⟩
  | capture y e ih =>
    by_cases h : y = x
    · simp [noWrite,h,RegularExpression.matches'] at hw
    · simp only [noWrite,if_neg h] at hw
      obtain ⟨σ,hs,hx⟩ := ih ρ hw
      exact ⟨_,.capture y hs,by simpa [Function.update_of_ne (Ne.symm h)] using hx⟩
theorem run_of_lastFrame (x : ℕ) (e : Expr q) {p : CaptureFrame q} (hp : p ∈ lastFrames x e)
    {w value : Word q} (hw : p.describes w value) (ρ : Valuation q) :
    ∃ σ, Run e ρ w σ 0 ∧ σ x = value := by
  induction e generalizing p w value ρ with
  | zero | eps | letter | read => simp [lastFrames] at hp
  | alt e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨σ,hs,hx⟩ := ih₁ h hw ρ
      exact ⟨σ,.left hs,hx⟩
    · obtain ⟨σ,hs,hx⟩ := ih₂ h hw ρ
      exact ⟨σ,.right hs,hx⟩
  | seq e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨r,hrMem,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,v,hu,hv,rfl⟩ := (CaptureFrame.append_iff ..).mp hw
      obtain ⟨σ,hs,hx⟩ := ih₁ hrMem hu ρ
      obtain ⟨τ,ht,hy⟩ := run_of_noWrite x f σ hv
      exact ⟨τ,.seq hs ht,hy.trans hx⟩
    · obtain ⟨r,hrMem,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,v,hu,hv,rfl⟩ := (CaptureFrame.prepend_iff ..).mp hw
      obtain ⟨σ,hs⟩ := run_of_zero_mem e ρ hu
      obtain ⟨τ,ht,hx⟩ := ih₂ hrMem hv σ
      exact ⟨τ,.seq hs ht,hx⟩
  | star e ih =>
    obtain ⟨r,hrMem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,m,v,hu,hm,hv,rfl⟩ := (starFrame_iff ..).mp hw
    obtain ⟨σ,hs⟩ := run_of_zero_mem (.star e) ρ hu
    obtain ⟨τ,ht,hx⟩ := ih hrMem hm σ
    obtain ⟨η,hr,hy⟩ := run_of_noWrite x (.star e) τ hv
    exact ⟨η,by simpa [List.append_assoc] using star_append hs (.starStep ht hr),hy.trans hx⟩
  | capture y e ih =>
    by_cases h : y = x
    · subst y
      simp [lastFrames] at hp
      subst p
      obtain ⟨u,v,hu,hv,hpost,rfl⟩ := hw
      obtain rfl : u = [] := hu
      obtain rfl : v = [] := hpost
      obtain ⟨σ,hs⟩ := run_of_zero_mem e ρ hv
      simpa using (show ∃ τ, Run (.capture x e) ρ value τ 0 ∧ τ x = value from
        ⟨_,.capture x hs,Function.update_self ..⟩)
    · simp only [lastFrames,if_neg h] at hp
      obtain ⟨σ,hs,hx⟩ := ih hp hw ρ
      exact ⟨_,.capture y hs,by simpa [Function.update_of_ne (Ne.symm h)] using hx⟩
theorem Run.classifyLast {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 0) (x : ℕ) :
    (w ∈ (noWrite x e).matches' ∧ σ x = ρ x) ∨
      ∃ p ∈ lastFrames x e, p.describes w (σ x) := by
  induction h with
  | eps | letter => exact .inl ⟨rfl,rfl⟩
  | read => contradiction
  | left _ ih =>
    rcases ih hi with ⟨h,hx⟩ | ⟨p,hp,hw⟩
    · exact .inl ⟨Or.inl h,hx⟩
    · exact .inr ⟨p,List.mem_append_left _ hp,hw⟩
  | right _ ih =>
    rcases ih hi with ⟨h,hx⟩ | ⟨p,hp,hw⟩
    · exact .inl ⟨Or.inr h,hx⟩
    · exact .inr ⟨p,List.mem_append_right _ hp,hw⟩
  | @seq e f ρ σ τ u v i j hu hv ih₁ ih₂ =>
    obtain ⟨hi,hj⟩ := Nat.add_eq_zero_iff.mp hi
    rcases ih₂ hj with ⟨hf,hx⟩ | ⟨p,hp,hp'⟩
    · rcases ih₁ hi with ⟨he,hy⟩ | ⟨p,hp,hp'⟩
      · exact .inl ⟨Language.append_mem_mul he hf,hx.trans hy⟩
      · exact .inr ⟨_,List.mem_append_left _ (List.mem_map_of_mem hp),
          (CaptureFrame.append_iff ..).mpr ⟨u,v,hx.symm ▸ hp',hf,rfl⟩⟩
    · exact .inr ⟨_,List.mem_append_right _ (List.mem_map_of_mem hp),
        (CaptureFrame.prepend_iff ..).mpr ⟨u,v,hu.zero_mem hi,hp',rfl⟩⟩
  | starZero => exact .inl ⟨Language.nil_mem_kstar _, rfl⟩
  | @starStep e ρ σ τ u v i j hu hv ih₁ ih₂ =>
    obtain ⟨hi,hj⟩ := Nat.add_eq_zero_iff.mp hi
    rcases ih₂ hj with ⟨ht,hx⟩ | ⟨r,hr,hr'⟩
    · rcases ih₁ hi with ⟨he,hy⟩ | ⟨p,hp,hp'⟩
      · exact .inl ⟨mem_regex_star_cons he ht,hx.trans hy⟩
      · exact .inr ⟨_,List.mem_map_of_mem hp,(starFrame_iff ..).mpr
          ⟨[],u,v,Language.nil_mem_kstar _,hx.symm ▸ hp',ht,by simp⟩⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      obtain ⟨a,m,c,ha,hm,hc,rfl⟩ := (starFrame_iff ..).mp hr'
      exact .inr ⟨_,List.mem_map_of_mem hp,(starFrame_iff ..).mpr
        ⟨u ++ a,m,c,mem_regex_star_cons (hu.zero_mem hi) ha,hm,hc,by simp [List.append_assoc]⟩⟩
  | @capture e ρ σ u i y body ih =>
    by_cases h : y = x
    · subst y
      right
      refine ⟨⟨.epsilon,zeroRegex e,.epsilon⟩,by simp [lastFrames],?_⟩
      simp only [Function.update_self]
      exact ⟨[],[],rfl,body.zero_mem hi,rfl,by simp⟩
    · rcases ih hi with ⟨he,hx⟩ | ⟨p,hp,hw⟩
      · left
        simpa [noWrite,h,Function.update_of_ne (Ne.symm h)] using And.intro he hx
      · right
        simpa [lastFrames,h,Function.update_of_ne (Ne.symm h)] using
          (show ∃ p ∈ lastFrames x e, p.describes u (σ x) from ⟨p,hp,hw⟩)
end BackreferenceMatching
end

-- BackreferenceMatching.SingleRead
section
namespace BackreferenceMatching
variable {q : ℕ}
/-- A distinguished read outside a star, with zero reads before and after it. -/
inductive Single : Expr q → Valuation q → Word q → Prop where
  | read (x : ℕ) (ρ : Valuation q) : Single (.read x) ρ (ρ x)
  | left {e f : Expr q} {ρ : Valuation q} {u : Word q} (h : Single e ρ u) :
      Single (.alt e f) ρ u
  | right {e f : Expr q} {ρ : Valuation q} {u : Word q} (h : Single f ρ u) :
      Single (.alt e f) ρ u
  | seqLeft {e f : Expr q} {ρ : Valuation q} {u v : Word q}
      (h : Single e ρ u) (tail : v ∈ (zeroRegex f).matches') : Single (.seq e f) ρ (u ++ v)
  | seqRight {e f : Expr q} {ρ σ : Valuation q} {u v : Word q}
      (head : Run e ρ u σ 0) (h : Single f σ v) : Single (.seq e f) ρ (u ++ v)
  | capture (x : ℕ) {e : Expr q} {ρ : Valuation q} {u : Word q} (h : Single e ρ u) :
      Single (.capture x e) ρ u
theorem Single.toRun {e : Expr q} {ρ : Valuation q} {w : Word q}
    (h : Single e ρ w) : ∃ σ, Run e ρ w σ 1 := by
  induction h with
  | read => exact ⟨_, .read _ _⟩
  | left _ ih => obtain ⟨σ,hs⟩ := ih; exact ⟨σ,.left hs⟩
  | right _ ih => obtain ⟨σ,hs⟩ := ih; exact ⟨σ,.right hs⟩
  | seqLeft _ tail ih =>
    obtain ⟨σ,hs⟩ := ih
    obtain ⟨τ,ht⟩ := run_of_zero_mem _ σ tail
    exact ⟨τ,.seq hs ht⟩
  | seqRight head _ ih =>
    obtain ⟨τ,ht⟩ := ih
    exact ⟨τ,.seq head ht⟩
  | capture x _ ih =>
    obtain ⟨σ,hs⟩ := ih
    exact ⟨_,.capture x hs⟩
/-- A witness that the one-use condition fails, available from any initial store. -/
def HasTwoReads (e : Expr q) : Prop :=
  ∀ ρ : Valuation q, ∃ w σ i, 2 ≤ i ∧ Run e ρ w σ i
private theorem star_hasTwoReads {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run (.star e) ρ w σ i) (hi : 0 < i) : HasTwoReads (.star e) := by
  intro τ
  obtain ⟨u,τ₁,h₁⟩ := h.replay τ
  obtain ⟨v,τ₂,h₂⟩ := h.replay τ₁
  exact ⟨_,τ₂,_,by omega, star_append h₁ h₂⟩
/-- A read underneath a star can be repeated while replaying the rest of the derivation. -/
theorem Run.single_or_two {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 1) : Single e ρ w ∨ HasTwoReads e := by
  induction h with
  | eps | letter | starZero => contradiction
  | read => exact .inl (.read _ _)
  | left _ ih =>
    rcases ih hi with h | pump
    · exact .inl (.left h)
    · right; intro τ
      obtain ⟨v,τ',j,hj,hv⟩ := pump τ
      exact ⟨v,τ',j,hj,.left hv⟩
  | right _ ih =>
    rcases ih hi with h | pump
    · exact .inl (.right h)
    · right; intro τ
      obtain ⟨v,τ',j,hj,hv⟩ := pump τ
      exact ⟨v,τ',j,hj,.right hv⟩
  | @seq e f ρ σ τ u v i j h₁ h₂ ih₁ ih₂ =>
    by_cases ei : i = 1
    · have ej : j = 0 := by omega
      rcases ih₁ ei with h | pump
      · exact .inl (.seqLeft h (h₂.zero_mem ej))
      · right; intro ρ'
        obtain ⟨u',σ',k,hk,hu⟩ := pump ρ'
        obtain ⟨v',τ',hv⟩ := h₂.replay σ'
        exact ⟨_,τ',_,by omega,.seq hu hv⟩
    · have ei₀ : i = 0 := by omega
      have ej : j = 1 := by omega
      rcases ih₂ ej with h | pump
      · exact .inl (.seqRight (ei₀ ▸ h₁) h)
      · right; intro ρ'
        obtain ⟨u',σ',hu⟩ := h₁.replay ρ'
        obtain ⟨v',τ',k,hk,hv⟩ := pump σ'
        exact ⟨_,τ',_,by omega,.seq hu hv⟩
  | starStep h₁ h₂ _ _ =>
    exact .inr (star_hasTwoReads (.starStep h₁ h₂) (by omega))
  | capture x _ ih =>
    rcases ih hi with h | pump
    · exact .inl (.capture x h)
    · right; intro τ
      obtain ⟨v,τ',j,hj,hv⟩ := pump τ
      exact ⟨_,_,j,hj,.capture x hv⟩
theorem oneUse_iff_zero_or_single {e : Expr q} (he : BoundedUse 1 e) (w : Word q) :
    Matches e w ↔ w ∈ (zeroRegex e).matches' ∨ Single e (initial q) w := by
  constructor
  · rintro ⟨σ,i,h⟩
    have hi := he w σ i h
    by_cases h₀ : i = 0
    · exact .inl (h.zero_mem h₀)
    · rcases h.single_or_two (by omega) with hs | pump
      · exact .inr hs
      · obtain ⟨v,τ,k,hk,hv⟩ := pump (initial q)
        have := he v τ k hv
        omega
  · rintro (h | h)
    · obtain ⟨σ,hs⟩ := run_of_zero_mem e (initial q) h
      exact ⟨σ,0,hs⟩
    · obtain ⟨σ,hs⟩ := h.toRun
      exact ⟨σ,1,hs⟩
def ReadCut.accepts (p : ReadCut q) (ρ : Valuation q) (w : Word q) : Prop :=
  ∃ u σ v, Run p.before ρ u σ 0 ∧ v ∈ p.afterPart.matches' ∧ w = u ++ σ p.name ++ v
theorem readCut_prepend_iff (e : Expr q) (p : ReadCut q) (ρ : Valuation q) (w : Word q) :
    (p.prepend e).accepts ρ w ↔
      ∃ u σ v, Run e ρ u σ 0 ∧ p.accepts σ v ∧ w = u ++ v := by
  constructor
  · rintro ⟨pre,τ,post,hpre,hpost,rfl⟩
    obtain ⟨u,v,σ,i,j,h₁,h₂,rfl,hij⟩ := run_seq_iff.mp hpre
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i; subst j
    exact ⟨u,σ,_,h₁,⟨v,τ,post,h₂,hpost,rfl⟩,by simp [ReadCut.prepend,List.append_assoc]⟩
  · rintro ⟨u,σ,v,hu,⟨v',τ,post,hv,hpost,rfl⟩,rfl⟩
    exact ⟨_,τ,post,.seq hu hv,hpost,by simp [ReadCut.prepend,List.append_assoc]⟩
theorem readCut_append_iff (f : Reg q) (p : ReadCut q) (ρ : Valuation q) (w : Word q) :
    (p.append f).accepts ρ w ↔
      ∃ u v, p.accepts ρ u ∧ v ∈ f.matches' ∧ w = u ++ v := by
  constructor
  · rintro ⟨pre,σ,post,hpre,hpost,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp hpost
    exact ⟨_,b,⟨pre,σ,a,hpre,ha,rfl⟩,hb,by simp [ReadCut.append,List.append_assoc]⟩
  · rintro ⟨u,v,⟨pre,σ,post,hpre,hpost,rfl⟩,hv,rfl⟩
    exact ⟨pre,σ,post ++ v,hpre,Language.append_mem_mul hpost hv,by simp [ReadCut.append,List.append_assoc]⟩
theorem single_iff_readCuts (e : Expr q) (ρ : Valuation q) (w : Word q) :
    Single e ρ w ↔ ∃ p ∈ readCuts e, p.accepts ρ w := by
  constructor
  · intro h
    induction h with
    | read => exact ⟨_,List.mem_singleton_self _,[],_,[],.eps _,rfl,by simp⟩
    | left _ ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨p,List.mem_append_left _ hp,hw⟩
    | right _ ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨p,List.mem_append_right _ hp,hw⟩
    | seqLeft _ hf ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem hp),
        (readCut_append_iff _ _ _ _).mpr ⟨_,_,hw,hf,rfl⟩⟩
    | seqRight he _ ih =>
      obtain ⟨p,hp,hw⟩ := ih
      exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem hp),
        (readCut_prepend_iff _ _ _ _).mpr ⟨_,_,_,he,hw,rfl⟩⟩
    | capture _ _ ih => exact ih
  · induction e generalizing ρ w with
    | zero | eps | letter | star => simp [readCuts]
    | read x =>
      rintro ⟨p,hp,u,σ,v,hu,hv,rfl⟩
      simp only [readCuts,List.mem_singleton] at hp
      subst p
      cases hu
      obtain rfl : v = [] := hv
      simpa using Single.read x ρ
    | capture x e ih =>
      intro h; exact .capture x (ih _ _ h)
    | alt e f ih₁ ih₂ =>
      rintro ⟨p,hp,hw⟩
      rcases List.mem_append.mp hp with he | hf
      · exact .left (ih₁ _ _ ⟨p,he,hw⟩)
      · exact .right (ih₂ _ _ ⟨p,hf,hw⟩)
    | seq e f ih₁ ih₂ =>
      rintro ⟨p,hp,hw⟩
      rcases List.mem_append.mp hp with he | hf
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
        obtain ⟨u,v,hu,hv,rfl⟩ := (readCut_append_iff _ _ _ _).mp hw
        exact .seqLeft (ih₁ _ _ ⟨r,hr,hu⟩) hv
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
        obtain ⟨u,σ,v,hu,hv,rfl⟩ := (readCut_prepend_iff _ _ _ _).mp hw
        exact .seqRight hu (ih₂ _ _ ⟨r,hr,hv⟩)
theorem readCuts_length (e : Expr q) : (readCuts e).length ≤ e.size := by
  induction e <;> simp_all [readCuts,Expr.size] <;> omega
theorem readCut_sizes {e : Expr q} {p : ReadCut q} (hp : p ∈ readCuts e) :
    p.before.size ≤ e.size ∧ regSize p.afterPart ≤ e.size := by
  induction e generalizing p with
  | zero | eps | letter | star => simp [readCuts] at hp
  | read x => simp only [readCuts,List.mem_singleton] at hp; subst p; simp [Expr.size,regSize]
  | capture x e ih =>
    obtain ⟨h₁,h₂⟩ := ih hp
    simp only [Expr.size]; omega
  | alt e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨h₁,h₂⟩ := ih₁ h
      simp only [Expr.size]; omega
    · obtain ⟨h₁,h₂⟩ := ih₂ h
      simp only [Expr.size]; omega
  | seq e f ih₁ ih₂ =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂⟩ := ih₁ hr
      have h₃ := zeroRegex_size f
      simp only [ReadCut.append,Expr.size,regSize]; omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂⟩ := ih₂ hr
      simp only [ReadCut.prepend,Expr.size]; omega
end BackreferenceMatching
end

-- BackreferenceMatching.Normalization
section
namespace BackreferenceMatching
variable {q : ℕ}
theorem cut_accepts_iff_branches (p : ReadCut q) (w : Word q) :
    p.accepts (initial q) w ↔
      w ∈ p.unwrittenCase.matches' ∨ ∃ b ∈ p.branches, ABCBD b w := by
  constructor
  · rintro ⟨pre,σ,post,hpre,hpost,rfl⟩
    rcases hpre.classifyLast rfl p.name with ⟨h,hx⟩ | ⟨f,hf,u,v,hu,hb,hv,heq⟩
    · left
      change _ ∈ (noWrite p.name p.before).matches' * p.afterPart.matches'
      simpa [hx,initial] using Language.append_mem_mul h hpost
    · right
      refine ⟨_,List.mem_map_of_mem hf,u,σ p.name,v,post,hu,hb,hv,hpost,?_⟩
      simp [heq,List.append_assoc]
  · rintro (h | ⟨br,hm,h⟩)
    · obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp h
      obtain ⟨σ,hs,hx⟩ := run_of_noWrite p.name p.before (initial q) hu
      exact ⟨u,σ,v,hs,hv,by simp [hx,initial]⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
      obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := h
      have desc : f.describes (a ++ b ++ c) b := ⟨a,c,ha,hb,hc,rfl⟩
      obtain ⟨σ,hs,hx⟩ := run_of_lastFrame p.name p.before hf desc (initial q)
      exact ⟨_,σ,d,hs,hd,by simp [hx,List.append_assoc]⟩
theorem regularCases_iff (base : Reg q) (cs : List (ReadCut q)) (w : Word q) :
    w ∈ (regularCases base cs).matches' ↔
      w ∈ base.matches' ∨ ∃ c ∈ cs, w ∈ c.unwrittenCase.matches' := by
  induction cs with
  | nil => simp [regularCases]
  | cons c cs ih =>
    change (w ∈ c.unwrittenCase.matches' ∨ w ∈ (regularCases base cs).matches') ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | ⟨d,hd,hw⟩)
      · exact .inr ⟨c,.inl rfl,h⟩
      · exact .inl h
      · exact .inr ⟨d,.inr hd,hw⟩
    · rintro (h | ⟨d,(rfl | hd),hw⟩)
      · exact .inr (.inl h)
      · exact .inl hw
      · exact .inr (.inr ⟨d,hd,hw⟩)
theorem normalize_correct {e : Expr q} (he : BoundedUse 1 e) (w : Word q) :
    Matches e w ↔ (normalize e).accepts w := by
  rw [oneUse_iff_zero_or_single he, single_iff_readCuts]
  unfold normalize NormalForm.accepts
  simp only [regularCases_iff,List.mem_flatMap]
  constructor
  · rintro (h | ⟨c,hc,hw⟩)
    · exact .inl (.inl h)
    · rcases (cut_accepts_iff_branches c w).mp hw with h | ⟨p,hp,h⟩
      · exact .inl (.inr ⟨c,hc,h⟩)
      · exact .inr ⟨p,⟨c,hc,hp⟩,h⟩
  · rintro ((h | ⟨c,hc,hw⟩) | ⟨p,⟨c,hc,hp⟩,hw⟩)
    · exact .inl h
    · exact .inr ⟨c,hc,(cut_accepts_iff_branches c w).mpr (.inl hw)⟩
    · exact .inr ⟨c,hc,(cut_accepts_iff_branches c w).mpr (.inr ⟨p,hp,hw⟩)⟩
theorem expr_size_pos (e : Expr q) : 0 < e.size := by cases e <;> simp [Expr.size]
theorem noWrite_size (x : ℕ) (e : Expr q) : regSize (noWrite x e) ≤ e.size := by
  induction e with
  | capture y e ih =>
    by_cases h : y = x <;> simp [noWrite,h,Expr.size,regSize] <;> omega
  | _ => simp_all [noWrite,regSize,Expr.size] <;> omega
theorem lastFrames_length (x : ℕ) (e : Expr q) : (lastFrames x e).length ≤ e.size := by
  induction e with
  | capture y e ih =>
    by_cases h : y = x <;> simp [lastFrames,h,Expr.size] <;> omega
  | _ => simp_all [lastFrames,Expr.size] <;> omega
private theorem grow_seq (s t : ℕ) : 2*s^2+t+1 ≤ 2*(s+t+1)^2 := by
  nlinarith [Nat.zero_le (s*t),Nat.zero_le (t^2)]
private theorem grow_star (s : ℕ) : 2*s^2+s+2 ≤ 2*(s+1)^2 := by
  nlinarith
theorem lastFrame_sizes (x : ℕ) (e : Expr q) {f : CaptureFrame q}
    (hf : f ∈ lastFrames x e) :
    regSize f.lead ≤ 2*e.size^2 ∧ regSize f.saved ≤ e.size ∧
    regSize f.trail ≤ 2*e.size^2 := by
  induction e generalizing f with
  | zero | eps | letter | read => simp [lastFrames] at hf
  | capture y e ih =>
    by_cases h : y = x
    · subst y
      simp [lastFrames] at hf
      subst f
      have h₀ := zeroRegex_size e
      have h₁ := grow_star e.size
      simp [regSize,Expr.size]; omega
    · simp only [lastFrames,if_neg h] at hf
      obtain ⟨ha,hb,hc⟩ := ih hf
      have h₁ := grow_star e.size
      simp only [Expr.size]; omega
  | alt e g ih₁ ih₂ =>
    have l := grow_seq e.size g.size
    have r := grow_seq g.size e.size
    rw [Nat.add_comm g.size e.size] at r
    simp only [Expr.size]
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨ha,hb,hc⟩ := ih₁ h; omega
    · obtain ⟨ha,hb,hc⟩ := ih₂ h; omega
  | seq e g ih₁ ih₂ =>
    have l := grow_seq e.size g.size
    have r := grow_seq g.size e.size
    rw [Nat.add_comm g.size e.size] at r
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hb,hc⟩ := ih₁ hp
      have h₀ := noWrite_size x g
      simp only [CaptureFrame.append,regSize,Expr.size]; omega
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hb,hc⟩ := ih₂ hp
      have h₀ := zeroRegex_size e
      simp only [CaptureFrame.prepend,regSize,Expr.size]; omega
  | star e ih =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    obtain ⟨ha,hb,hc⟩ := ih hp
    have h₀ := noWrite_size x e
    have h₁ := zeroRegex_size e
    have h₂ := grow_star e.size
    simp only [starFrame,CaptureFrame.prepend,CaptureFrame.append,regSize,Expr.size]; omega
private theorem flatMap_length_le {α β : Type} (cs : List α) (f : α → List β) (m : ℕ)
    (h : ∀ c ∈ cs, (f c).length ≤ m) : (cs.flatMap f).length ≤ cs.length * m := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h₁ := h c (.head _)
    have h₂ := ih (fun d hd => h d (.tail _ hd))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega
private theorem regularCases_size (base : Reg q) (cs : List (ReadCut q)) (s : ℕ)
    (h : ∀ c ∈ cs, c.before.size ≤ s ∧ regSize c.afterPart ≤ s) :
    regSize (regularCases base cs) ≤ regSize base + cs.length*(2*s+2) := by
  induction cs with
  | nil => simp [regularCases]
  | cons c cs ih =>
    obtain ⟨ha,hb⟩ := h c (.head _)
    have hc := noWrite_size c.name c.before
    have hr := ih (fun d hd => h d (.tail _ hd))
    have ht : regSize c.unwrittenCase + 1 ≤ 2*s+2 := by
      change regSize (noWrite c.name c.before) + regSize c.afterPart + 1 + 1 ≤ _
      omega
    calc
      _ = regSize (regularCases base cs) + (regSize c.unwrittenCase + 1) := by
        change regSize c.unwrittenCase + regSize (regularCases base cs) + 1 = _
        omega
      _ ≤ (regSize base + cs.length*(2*s+2)) + (2*s+2) := Nat.add_le_add hr ht
      _ = _ := by rw [List.length_cons,Nat.succ_mul cs.length (2*s+2),Nat.add_assoc]
/-- The componentwise output bounds of the one-use normal form. -/
theorem normalize_sizes (e : Expr q) :
    (normalize e).branches.length ≤ e.size^2 ∧
    regSize (normalize e).regular ≤ 5*e.size^2 ∧
    ∀ p ∈ (normalize e).branches, regSize p.first ≤ 2*e.size^2 ∧
      regSize p.copy ≤ e.size ∧ regSize p.middle ≤ 2*e.size^2 ∧ regSize p.last ≤ e.size := by
  have hcuts := readCuts_length e
  constructor
  · apply (flatMap_length_le (readCuts e) ReadCut.branches e.size ?_).trans
    · simpa [pow_two] using Nat.mul_le_mul_right e.size hcuts
    · intro c hc
      simpa [ReadCut.branches] using (lastFrames_length c.name c.before).trans (readCut_sizes hc).1
  constructor
  · have h₁ := regularCases_size (zeroRegex e) (readCuts e) e.size (fun _ hc => readCut_sizes hc)
    have h₂ := Nat.mul_le_mul_right (2*e.size+2) hcuts
    have h₃ := zeroRegex_size e
    have h₄ := expr_size_pos e
    change regSize (regularCases _ _) ≤ _
    have h₅ := Nat.mul_le_mul_left e.size h₄
    nlinarith
  · intro p hp
    obtain ⟨c,hc,hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp'
    obtain ⟨ha,hb,hc'⟩ := lastFrame_sizes c.name c.before hf
    obtain ⟨hl,hr⟩ := readCut_sizes hc
    have hm : c.before.size^2 ≤ e.size^2 := Nat.pow_le_pow_left hl 2
    exact ⟨by simpa [ReadCut.branch] using ha.trans (Nat.mul_le_mul_left 2 hm),
      hb.trans hl,by simpa [ReadCut.branch] using hc'.trans (Nat.mul_le_mul_left 2 hm),hr⟩
end BackreferenceMatching
end

-- BackreferenceMatching.NormalizationCost
section
namespace BackreferenceMatching
variable {q : ℕ}
theorem regCode_length_le (r : Reg q) : (regCode r).length ≤ 2 * regSize r := by
  induction r <;> simp_all [regCode,regSize] <;> omega
theorem branchCode_length_le (p : Branch q) : p.code.length ≤ 2 * p.size := by
  have ha := regCode_length_le p.first
  have hb := regCode_length_le p.copy
  have hc := regCode_length_le p.middle
  have hd := regCode_length_le p.last
  simp only [Branch.code,Branch.size,List.length_append]
  omega
end BackreferenceMatching
end

-- BackreferenceMatching.FunctionalSyntax
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun
variable {q : ℕ}
def exprVal : Expr q → Val
  | .zero => .cons (.nat 0) (.nat 0)
  | .eps => .cons (.nat 1) (.nat 0)
  | .letter a => .cons (.nat 2) (.nat a.val)
  | .alt e f => .cons (.nat 3) (.cons (exprVal e) (exprVal f))
  | .seq e f => .cons (.nat 4) (.cons (exprVal e) (exprVal f))
  | .star e => .cons (.nat 5) (exprVal e)
  | .capture x e => .cons (.nat 6) (.cons (.nat x) (exprVal e))
  | .read x => .cons (.nat 7) (.nat x)
theorem exprVal_injective : Function.Injective (exprVal (q := q)) := by
  intro e
  induction e with
  | zero | eps | letter _ | read _ =>
    intro f h; cases f <;> simp_all [exprVal,Fin.ext_iff]
  | alt e f ih₁ ih₂ | seq e f ih₁ ih₂ =>
    intro g h
    cases g <;> simp [exprVal] at h
    rw [ih₁ h.1, ih₂ h.2]
  | star e ih =>
    intro g h
    cases g <;> simp [exprVal] at h
    rw [ih h]
  | capture x e ih =>
    intro g h
    cases g <;> simp [exprVal] at h
    rw [h.1, ih h.2]
def regVal (r : Reg q) : Val := exprVal (embedReg r)
theorem regVal_injective : Function.Injective (regVal (q := q)) := by
  intro r t h
  have eq := congrArg asReg (exprVal_injective h)
  simpa using eq
instance : ToVal (Expr q) := ⟨exprVal,exprVal_injective⟩
instance : ToVal (Reg q) := ⟨regVal,regVal_injective⟩
instance : ToVal (ReadCut q) where
  toVal p := ToVal.toVal (p.before,p.name,p.afterPart)
  inj := by
    rintro ⟨a,x,d⟩ ⟨b,y,e⟩ h
    obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj (ToVal.inj h)).imp_right fun he => Prod.mk.inj he
    rfl
instance : ToVal (CaptureFrame q) where
  toVal p := ToVal.toVal (p.lead,p.saved,p.trail)
  inj := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj (ToVal.inj h)).imp_right fun he => Prod.mk.inj he
    rfl
instance : ToVal (Branch q) where
  toVal p := ToVal.toVal (p.first,p.copy,p.middle,p.last)
  inj := by
    rintro ⟨a,b,c,d⟩ ⟨x,y,z,t⟩ h
    have he := ToVal.inj h
    simpa only [Prod.mk.injEq,Branch.mk.injEq] using he
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.Functional.Lib1
section
namespace Lax689794Proofs.Fun
namespace Lib1
open ToVal
variable {Δ' : ℕ → Option Tm}
theorem Δ_nth : Δ fNth = some nthTm := rfl
section proofs
variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]
include hΔ
end proofs
end Lib1
end Lax689794Proofs.Fun
end

-- BackreferenceMatching.FunctionalCallbacks
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
abbrev fPrepend : ℕ := 70
abbrev fAppendReg : ℕ := 71
abbrev fSurround : ℕ := 72
abbrev fBranch : ℕ := 73
def compTm (a b : Tm) : Tm := .cons (.lit 4) (.cons a b)
def prependTm : Tm :=
  let p := Tm.var 1
  .cons (compTm (.var 0) (.fst p)) (.snd p)
def appendRegTm : Tm :=
  let p := Tm.var 1
  .cons (.fst p) (.cons (.fst (.snd p)) (compTm (.snd (.snd p)) (.var 0)))
def surroundTm : Tm :=
  let ctx := Tm.var 0
  let p := Tm.var 1
  .cons (compTm (.fst ctx) (.fst p))
    (.cons (.fst (.snd p)) (compTm (.snd (.snd p)) (.snd ctx)))
def branchTm : Tm :=
  let p := Tm.var 1
  .cons (.fst p) (.cons (.fst (.snd p)) (.cons (.snd (.snd p)) (.var 0)))
structure Callbacks (Δ : ℕ → Option Tm) : Prop where
  prepend : Δ fPrepend = some prependTm
  append : Δ fAppendReg = some appendRegTm
  surround : Δ fSurround = some surroundTm
  branch : Δ fBranch = some branchTm
variable {Δ : ℕ → Option Tm} {B : ℕ}
theorem cut_prepend_runs (h : Callbacks Δ) (hB : 4 < B) (e : Expr q) (p : ReadCut q) :
    Runs Δ B fPrepend [toVal e,toVal p] (toVal (p.prepend e)) 64 := by
  refine Runs.mk h.prepend ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var); omega; rfl; rfl; rfl; rfl)
  · decide
theorem frame_prepend_runs (h : Callbacks Δ) (hB : 4 < B) (r : Reg q) (p : CaptureFrame q) :
    Runs Δ B fPrepend [toVal r,toVal p] (toVal (p.prepend r)) 64 := by
  refine Runs.mk h.prepend ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var); omega; rfl; rfl; rfl; rfl)
  · decide
theorem cut_append_runs (h : Callbacks Δ) (hB : 4 < B) (r : Reg q) (p : ReadCut q) :
    Runs Δ B fAppendReg [toVal r,toVal p] (toVal (p.append r)) 64 := by
  refine Runs.mk h.append ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.lit);
     (on_goal 8 => apply EvLe.cons); (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.snd);
     (on_goal 8 => apply EvLe.var); (on_goal 11 => apply EvLe.var); rfl; rfl; omega; rfl; rfl;
     rfl)
  · decide
theorem frame_append_runs (h : Callbacks Δ) (hB : 4 < B) (r : Reg q) (p : CaptureFrame q) :
    Runs Δ B fAppendReg [toVal r,toVal p] (toVal (p.append r)) 64 := by
  refine Runs.mk h.append ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.lit);
     (on_goal 8 => apply EvLe.cons); (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.snd);
     (on_goal 8 => apply EvLe.var); (on_goal 11 => apply EvLe.var); rfl; rfl; omega; rfl; rfl;
     rfl)
  · decide
theorem frame_surround_runs (h : Callbacks Δ) (hB : 4 < B) (x : ℕ) (e : Expr q) (p : CaptureFrame q) :
    Runs Δ B fSurround [toVal ((zeroRegex e).star,(noWrite x e).star),toVal p]
      (toVal (starFrame x e p)) 64 := by
  refine Runs.mk h.surround ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.fst);
     (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.fst);
     (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
     (on_goal 10 => apply EvLe.cons); (on_goal 10 => apply EvLe.lit);
     (on_goal 12 => apply EvLe.cons); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.var);
     (on_goal 15 => apply EvLe.snd); (on_goal 15 => apply EvLe.var); omega; rfl; rfl; rfl; rfl;
     omega; rfl; rfl; rfl)
  · decide
theorem branch_runs (h : Callbacks Δ) (p : ReadCut q) (f : CaptureFrame q) :
    Runs Δ B fBranch [toVal p.afterPart,toVal f] (toVal (p.branch f)) 64 := by
  refine Runs.mk h.branch ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLe.var); rfl; rfl; rfl; rfl)
  · decide
theorem sum_map_bound {α : Type} (xs : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ a ∈ xs, f a ≤ k) : (xs.map f).sum ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (.head _)
    have ht := ih (fun x hx => h x (.tail _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
theorem map_callback_runs {α β : Type} [ToVal α] [ToVal β] (hlib : Lib1.Δ ⊑ Δ)
    (fid : ℕ) (ctx : Val) (g : α → β) (xs : List α)
    (h : ∀ a, Runs Δ B fid [ctx,toVal a] (toVal (g a)) 64) :
    Runs Δ B Lib1.fMap [.nat fid,ctx,toVal xs] (toVal (xs.map g)) (84*xs.length+6) := by
  apply (Lib1.map_runs hlib B fid ctx g (fun _ => 64) xs (fun a _ => h a)).mono
  have hs := sum_map_bound xs (fun _ => 64) 64 (fun _ _ => le_rfl)
  omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PositionAutomaton
section
namespace BackreferenceMatching
variable {q : ℕ}
private def Choice (rs : List (Reg q)) (w : Word q) : Prop :=
  ∃ r ∈ rs, w ∈ r.matches'
private theorem choice_append (rs ts : List (Reg q)) (w : Word q) :
    Choice (rs ++ ts) w ↔ Choice rs w ∨ Choice ts w := by
  simp only [Choice,List.mem_append]
  constructor
  · rintro ⟨r,(h | h),hw⟩
    · exact .inl ⟨r,h,hw⟩
    · exact .inr ⟨r,h,hw⟩
  · rintro (⟨r,h,hw⟩ | ⟨r,h,hw⟩)
    · exact ⟨r,.inl h,hw⟩
    · exact ⟨r,.inr h,hw⟩
private theorem choice_suffixes (f : Reg q) (rs : List (Reg q)) (w : Word q) :
    Choice (suffixes f rs) w ↔ ∃ u v, Choice rs u ∧ v ∈ f.matches' ∧ u ++ v = w := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,hu,v,hv,h⟩ := Language.mem_mul.mp h
    exact ⟨u,v,⟨r,hr,hu⟩,hv,h⟩
  · rintro ⟨u,v,⟨r,hr,hu⟩,hv,rfl⟩
    exact ⟨_,List.mem_map_of_mem hr,Language.append_mem_mul hu hv⟩
private theorem deriv_choice (r : Reg q) (a : Fin q) (w : Word q) :
    w ∈ (r.deriv a).matches' ↔ Choice (front r a) w := by
  induction r generalizing w with
  | zero | epsilon => simp [front,Choice,RegularExpression.deriv,RegularExpression.matches']
  | char b =>
    by_cases h : b = a <;> simp [front,h,Choice,RegularExpression.deriv,RegularExpression.matches']
  | plus e f ih₁ ih₂ =>
    change (_ ∨ _) ↔ Choice (front e a ++ front f a) w
    rw [choice_append,← ih₁,← ih₂]; rfl
  | comp e f ih₁ ih₂ =>
    have prod : w ∈ (RegularExpression.comp (e.deriv a) f).matches' ↔
        Choice (suffixes f (front e a)) w := by
      rw [choice_suffixes]
      change (w ∈ (e.deriv a).matches' * f.matches') ↔ _
      rw [Language.mem_mul]
      constructor
      · rintro ⟨u,hu,v,hv,eq⟩; exact ⟨u,v,(ih₁ _).mp hu,hv,eq⟩
      · rintro ⟨u,v,hu,hv,eq⟩; exact ⟨u,(ih₁ _).mpr hu,v,hv,eq⟩
    cases h : e.matchEpsilon with
    | false => simpa [front,RegularExpression.deriv,h] using prod
    | true =>
      simp only [front,RegularExpression.deriv,h,if_true,choice_append]
      exact or_congr prod (ih₂ _)
  | star e ih =>
    rw [front,choice_suffixes]
    change (w ∈ (e.deriv a).matches' * e.star.matches') ↔ _
    rw [Language.mem_mul]
    constructor
    · rintro ⟨u,hu,v,hv,eq⟩; exact ⟨u,v,(ih _).mp hu,hv,eq⟩
    · rintro ⟨u,v,hu,hv,eq⟩; exact ⟨u,(ih _).mpr hu,v,hv,eq⟩
theorem front_correct (r : Reg q) (a : Fin q) (w : Word q) :
    a :: w ∈ r.matches' ↔ ∃ t ∈ front r a, w ∈ t.matches' := by
  calc
    _ ↔ r.rmatch (a :: w) := (r.rmatch_iff_matches' _).symm
    _ ↔ (r.deriv a).rmatch w := Iff.rfl
    _ ↔ w ∈ (r.deriv a).matches' := (r.deriv a).rmatch_iff_matches' _
    _ ↔ _ := deriv_choice r a w
theorem front_mem_support (r : Reg q) (a : Fin q) {t : Reg q} (ht : t ∈ front r a) :
    t ∈ support r := by
  induction r generalizing t with
  | zero | epsilon => simp [front] at ht
  | char b =>
    by_cases h : b = a <;> simpa [front,support,h] using ht
  | plus e f ih₁ ih₂ =>
    exact List.mem_append.mpr ((List.mem_append.mp ht).imp ih₁ ih₂)
  | comp e f ih₁ ih₂ =>
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map_of_mem (ih₁ hv))
    · cases he : e.matchEpsilon with
      | false => simp [he] at h
      | true => exact List.mem_append_right _ (ih₂ (by simpa [he] using h))
  | star e ih =>
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact List.mem_map_of_mem (ih hv)
theorem support_closed (r : Reg q) {t v : Reg q} (ht : t ∈ support r) (a : Fin q)
    (hv : v ∈ front t a) : v ∈ support r := by
  induction r generalizing t v with
  | zero | epsilon => simp [support] at ht
  | char b =>
    simp only [support,List.mem_singleton] at ht
    subst t; simp [front] at hv
  | plus e f ih₁ ih₂ =>
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ (ih₁ h hv)
    · exact List.mem_append_right _ (ih₂ h hv)
  | comp e f ih₁ ih₂ =>
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        exact List.mem_append_left _ (List.mem_map_of_mem (ih₁ hu hz))
      · cases he : u.matchEpsilon with
        | false => simp [he] at h
        | true => exact List.mem_append_right _ (front_mem_support f a (by simpa [he] using h))
    · exact List.mem_append_right _ (ih₂ h hv)
  | star e ih =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (ih hu hz)
    · cases he : u.matchEpsilon with
      | false => simp [he] at h
      | true => exact front_mem_support e.star a (by simpa [he] using h)
theorem support_length (r : Reg q) : (support r).length ≤ regSize r := by
  induction r <;> simp_all [support,suffixes,regSize] <;> omega
private theorem front_has_position (r : Reg q) (i : Position r) {a : Fin q} {t : Reg q}
    (ht : t ∈ front (continuation r i) a) : ∃ j, continuation r j = t := by
  apply List.mem_iff_get.mp
  have hi : continuation r i ∈ positions r := List.get_mem _ _
  rcases List.mem_cons.mp hi with hi | hi
  · exact List.mem_cons_of_mem _ (front_mem_support _ _ (hi ▸ ht))
  · exact List.mem_cons_of_mem _ (support_closed r hi a ht)
theorem positionNFA_acceptsFrom (r : Reg q) (S : Set (Position r)) (w : Word q) :
    w ∈ (positionNFA r).acceptsFrom S ↔ ∃ i ∈ S, w ∈ (continuation r i).matches' := by
  induction w generalizing S with
  | nil =>
    rw [NFA.nil_mem_acceptsFrom]
    apply exists_congr; intro i; apply and_congr_right; intro _
    exact (continuation r i).rmatch_iff_matches' []
  | cons a w ih =>
    rw [NFA.cons_mem_acceptsFrom,ih]
    constructor
    · rintro ⟨j,hj,hw⟩
      obtain ⟨i,hi,step⟩ := (positionNFA r).mem_stepSet.mp hj
      exact ⟨i,hi,(front_correct _ _ _).mpr ⟨_,step,hw⟩⟩
    · rintro ⟨i,hi,h⟩
      obtain ⟨t,ht,hw⟩ := (front_correct _ _ _).mp h
      obtain ⟨j,hj⟩ := front_has_position r i ht
      exact ⟨j,(positionNFA r).mem_stepSet.mpr ⟨i,hi,by change continuation r j ∈ front (continuation r i) a; rw [hj]; exact ht⟩,
        hj.symm ▸ hw⟩
theorem positionNFA_correct (r : Reg q) : (positionNFA r).accepts = r.matches' := by
  ext w
  rw [NFA.accepts_eq_acceptsFrom_start,positionNFA_acceptsFrom]
  change (∃ i ∈ ({startPosition r} : Set _), w ∈ (continuation r i).matches') ↔ _
  constructor
  · rintro ⟨i,hi,hw⟩
    obtain rfl : i = startPosition r := hi
    exact hw
  · intro h
    exact ⟨startPosition r,Set.mem_singleton _,h⟩
theorem positionNFA_card (r : Reg q) : Fintype.card (Position r) ≤ regSize r + 1 := by
  simpa [positions] using Nat.add_le_add_right (support_length r) 1
end BackreferenceMatching
end

-- BackreferenceMatching.PositionPreprocessing
section
namespace BackreferenceMatching.PositionMatcher
variable {q : ℕ}
/-- Even nested stars yield polynomial-size syntax for an individual
position continuation. This matters when constructing the transition table. -/
theorem support_size (r t : Reg q) (hit : t∈support r) : regSize t ≤ (regSize r+1)^2 := by
  induction r generalizing t with
  | zero | epsilon => simp [support] at hit
  | char c =>
    obtain rfl : t=.epsilon := by simpa [support] using hit
    simp [regSize]
  | plus x y left right =>
    rcases List.mem_append.mp hit with h|h
    · exact (left _ h).trans (Nat.pow_le_pow_left (by simp only [regSize]; omega) _)
    · exact (right _ h).trans (Nat.pow_le_pow_left (by simp only [regSize]; omega) _)
  | comp x y left right =>
    rcases List.mem_append.mp hit with h|h
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp h
      have bound := left v mem
      simp only [regSize]
      nlinarith [Nat.zero_le (regSize x*regSize y),Nat.zero_le (regSize y*regSize y)]
    · exact (right _ h).trans (Nat.pow_le_pow_left (by simp only [regSize]; omega) _)
  | star x ih =>
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hit
    have bound := ih v mem
    simp only [regSize]
    nlinarith
theorem continuation_size (r : Reg q) (i : Position r) : regSize (continuation r i) ≤ (regSize r+1)^2 := by
  have h : continuation r i∈positions r := List.get_mem _ _
  rcases List.mem_cons.mp h with eq|tail
  · rw [eq]; nlinarith [Nat.zero_le ((regSize r)^2)]
  · exact support_size r _ tail
end BackreferenceMatching.PositionMatcher
end

-- BackreferenceMatching.PatternNullableProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
abbrev fNullable : ℕ := 82
abbrev fAttach : ℕ := 83
abbrev fContinuations : ℕ := 84
def nullableTm : Tm :=
  let e := Tm.var 0
  let tag := Tm.fst e
  let data := Tm.snd e
  let call u := Tm.call fNullable [u]
  let left := call (.fst data)
  let right := call (.snd data)
  .ite (.lt tag (.lit 3)) (.eq tag (.lit 1))
    (.ite (.eq tag (.lit 5)) (.lit 1)
      (.ite (.eq tag (.lit 3)) (.ite left (.lit 1) right) (.ite left right (.lit 0))))
theorem nullable_runs {q B : ℕ} {Δ : ℕ → Option Tm} (hf : Δ fNullable=some nullableTm) (limit : 6 < B) (r : Reg q) :
    Runs Δ B fNullable [regVal r] (toVal r.matchEpsilon) (120*regSize r) := by
  induction r with
  | zero | epsilon | char _ | star _ _ =>
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (first
       | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; simp; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
            apply EvLe.lit; omega; rfl) <;> assumption))
    · simp [regSize] <;> omega
  | plus x y ih jh | comp x y ih jh =>
    cases l : x.matchEpsilon <;> cases r : y.matchEpsilon
    all_goals rw [l] at ih; rw [r] at jh
    all_goals simp only [RegularExpression.matchEpsilon,l,r] at ⊢
    all_goals refine Runs.mk hf ?_; apply EvLe.mono
    all_goals try (first
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
                        apply EvLe.iteF; apply Runs.evle ?_ ?_;
                        (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
                        (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
                        (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
                        (on_goal 3 => assumption); rfl;
                        apply Runs.evle ?_ ?_;
                        (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
                        (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
                        (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
                        (on_goal 2 => assumption)) <;> assumption)
                   | (skip <;> assumption)
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
                        apply EvLe.iteT; apply Runs.evle ?_ ?_;
                        (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
                        (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
                        (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
                        (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl) <;> assumption)
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply Runs.evle ?_ ?_;
                        (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
                        (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
                        (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
                        (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl) <;> assumption)
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteT; apply Runs.evle ?_ ?_;
                        (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
                        (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
                        (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
                        (on_goal 3 => assumption); simp;
                        apply Runs.evle ?_ ?_;
                        (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
                        (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
                        (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
                        (on_goal 2 => assumption)) <;> assumption))
    all_goals simp [regSize] <;> omega
def attachTm : Tm := .cons (.lit 4) (.cons (.var 1) (.var 0))
theorem attach_runs {q B : ℕ} {Δ : ℕ → Option Tm} (hf : Δ fAttach=some attachTm) (limit : 5 < B) (a c : Reg q) :
    Runs Δ B fAttach [regVal c,regVal a] (regVal (.comp a c)) 64 := by
  refine Runs.mk hf ?_
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl)
  · omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PatternContinuationProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
theorem selected_all (r : Reg q) (a : ℕ) : selected r false a=support r := by
  induction r <;> simp_all [selected,support]
theorem selected_front (r : Reg q) (a : Fin q) : selected r true a.val=front r a := by
  induction r with
  | zero | epsilon => rfl
  | plus x y left right | star x left => simp_all [selected,front]
  | char ch => by_cases eq : ch=a <;> simp [selected,front,eq,Fin.val_inj]
  | comp x y lh rh => cases h : x.matchEpsilon <;> simp [selected,front,lh,rh,h]
theorem selected_size (r : Reg q) (m : Bool) (a : ℕ) : (selected r m a).length ≤ regSize r := by
  induction r with
  | zero | epsilon => simp [selected,regSize]
  | char ch => unfold selected; split <;> simp [regSize]
  | plus x y ih jh => simp [selected,regSize]; omega
  | star x ih => simp [selected,suffixes,regSize]; omega
  | comp x y ih jh =>
    simp only [selected,suffixes,List.length_append,List.length_map,regSize]
    split <;> simp_all <;> omega
def continuationsTm : Tm :=
  let e := Tm.var 0
  let mode := Tm.var 1
  let symbol := Tm.var 2
  let tag := Tm.fst e
  let data := Tm.snd e
  let x := Tm.fst data
  let y := Tm.snd data
  let call t := Tm.call fContinuations [t,mode,symbol]
  let attach c xs := Tm.call Lib1.fMap [.lit fAttach,c,xs]
  let append a b := Tm.call Lib1.fAppend [a,b]
  let nil := Tm.lit 0
  let eps := Tm.cons (.lit 1) nil
  let singleton := Tm.cons eps nil
  let nullable := Tm.call fNullable [x]
  let last := Tm.ite mode (.ite nullable (call y) nil) (call y)
  .ite (.lt tag (.lit 2)) nil
    (.ite (.eq tag (.lit 2)) (.ite mode (.ite (.eq data symbol) singleton nil) singleton)
      (.ite (.eq tag (.lit 3)) (append (call x) (call y))
        (.ite (.eq tag (.lit 4)) (append (attach y (call x)) last) (attach e (call data)))))
theorem selected_runs {B : ℕ} {Δ : ℕ → Option Tm} (lib : Lib1.Δ ⊑ Δ) (hc : Δ fContinuations=some continuationsTm)
    (hn : Δ fNullable=some nullableTm) (ha : Δ fAttach=some attachTm) (limit : 90 < B)
    (r : Reg q) (m : Bool) (a : ℕ) :
    Runs Δ B fContinuations [regVal r,toVal m,.nat a] (toVal (selected r m a)) (2000*(regSize r)^2) := by
  have fi : fAttach < B := by change 83 < B; omega
  have attach (c : Reg q) (xs : List (Reg q)) := map_callback_runs (B := B) lib fAttach (regVal c)
    (fun v : Reg q => v.comp c) xs (fun v => attach_runs ha (by omega) v c)
  induction r with
  | zero | epsilon =>
    cases m <;> refine Runs.mk hc ?_ <;> apply EvLe.mono
    all_goals first | ((first
                        | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             simp; apply EvLe.lit; omega; rfl) <;> assumption)
                        | (skip <;> assumption)); done) | (simp [regSize]; done)
  | char ch =>
    cases m <;> by_cases eq : ch.val=a
    all_goals simp [selected,eq]
    all_goals try subst a
    all_goals refine Runs.mk hc ?_; apply EvLe.mono
    all_goals try (first
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
                        apply EvLe.iteF; apply EvLe.var; rfl; rfl; apply EvLe.cons;
                        apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.lit);
                        (on_goal 5 => apply EvLe.lit); omega; rfl; omega; rfl; omega;
                        rfl) <;> assumption)
                   | (skip <;> assumption)
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
                        apply EvLe.iteT; apply EvLe.var; rfl; simp; apply EvLe.iteT;
                        apply EvLe.eq; apply EvLe.snd; apply EvLe.var;
                        (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp;
                        apply EvLe.cons; apply EvLe.cons; apply EvLe.lit;
                        (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.lit);
                        omega; rfl; omega; rfl; omega; rfl) <;> assumption)
                   | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
                        apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
                        (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
                        apply EvLe.iteT; apply EvLe.var; rfl; simp; apply EvLe.iteF;
                        apply EvLe.eq; apply EvLe.snd; apply EvLe.var;
                        (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
                        apply EvLe.lit; omega; rfl) <;> assumption))
    all_goals simp [regSize] <;> omega
  | plus x y ih jh =>
    have joined := Lib1.append_runs lib B (selected x m a) (selected y m a)
    have bound := selected_size x m a
    have eq : selected (x.plus y) m a=selected x m a++selected y m a := by rfl
    rw [eq]
    refine Runs.mk hc ?_; apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil);
       (on_goal 2 => assumption))
    · simp only [regSize]; ring_nf; omega
  | star x ih =>
    have mapped := attach x.star (selected x m a)
    have eq : selected x.star m a=(selected x m a).map (fun t => t.comp x.star) := by rfl
    have bound := selected_size x m a
    rw [eq]
    refine Runs.mk hc ?_; apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?_ ?_);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.var); (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
       (on_goal 10 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 7 => rfl);
       (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [regSize]; ring_nf; omega
  | comp x y ih jh =>
    have mapped := attach y (selected x m a)
    let last := if m && !x.matchEpsilon then [] else selected y m a
    have joined := Lib1.append_runs lib B ((selected x m a).map (fun t => t.comp y)) last
    have check := nullable_runs (B := B) hn (by omega) x
    have bound := selected_size x m a
    have eq : selected (x.comp y) m a=((selected x m a).map (fun t => t.comp y))++last := rfl
    rw [eq]
    cases m <;> cases h : x.matchEpsilon
    all_goals simp only [last,h,Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_eq_true,
      Bool.true_eq,if_true,if_false] at joined ⊢
    all_goals rw [h] at check
    all_goals refine Runs.mk hc ?_; apply EvLe.mono
    all_goals first | ((first
                        | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
                             apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; simp;
                             apply Runs.evle ?_ ?_;
                             (on_goal 4 => apply EvLL.cons);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.lit);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 6 => apply EvLe.snd);
                             (on_goal 6 => apply EvLe.snd);
                             (on_goal 6 => apply EvLe.var);
                             (on_goal 9 => apply EvLL.cons);
                             (on_goal 9 => apply Runs.evle ?_ ?_);
                             (on_goal 13 => apply EvLL.cons);
                             (on_goal 11 => apply EvLe.fst);
                             (on_goal 11 => apply EvLe.snd);
                             (on_goal 11 => apply EvLe.var);
                             (on_goal 14 => apply EvLL.cons);
                             (on_goal 14 => apply EvLe.var);
                             (on_goal 15 => apply EvLL.cons);
                             (on_goal 15 => apply EvLe.var);
                             (on_goal 16 => exact EvLL.nil); (on_goal 11 => rfl);
                             (on_goal 11 => rfl); (on_goal 11 => rfl);
                             (on_goal 11 => assumption);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => omega);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption);
                             (on_goal 2 => apply EvLL.cons);
                             (on_goal 2 => apply EvLe.iteF);
                             (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl);
                             (on_goal 2 => rfl);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 7 => apply EvLL.cons);
                             (on_goal 7 => apply EvLe.var);
                             (on_goal 8 => apply EvLL.cons);
                             (on_goal 8 => apply EvLe.var);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption);
                             (on_goal 2 => exact EvLL.nil);
                             (on_goal 2 => assumption)) <;> assumption)
                        | (skip <;> assumption)
                        | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
                             apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; simp;
                             apply Runs.evle ?_ ?_;
                             (on_goal 4 => apply EvLL.cons);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.lit);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 6 => apply EvLe.snd);
                             (on_goal 6 => apply EvLe.snd);
                             (on_goal 6 => apply EvLe.var);
                             (on_goal 9 => apply EvLL.cons);
                             (on_goal 9 => apply Runs.evle ?_ ?_);
                             (on_goal 13 => apply EvLL.cons);
                             (on_goal 11 => apply EvLe.fst);
                             (on_goal 11 => apply EvLe.snd);
                             (on_goal 11 => apply EvLe.var);
                             (on_goal 14 => apply EvLL.cons);
                             (on_goal 14 => apply EvLe.var);
                             (on_goal 15 => apply EvLL.cons);
                             (on_goal 15 => apply EvLe.var);
                             (on_goal 16 => exact EvLL.nil); (on_goal 11 => rfl);
                             (on_goal 11 => rfl); (on_goal 11 => rfl);
                             (on_goal 11 => assumption);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => omega);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption);
                             (on_goal 2 => apply EvLL.cons);
                             (on_goal 2 => apply EvLe.iteT);
                             (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl);
                             (on_goal 2 => simp); (on_goal 2 => apply EvLe.iteF);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.fst);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => assumption); (on_goal 2 => rfl);
                             (on_goal 2 => apply EvLe.lit);
                             (on_goal 4 => exact EvLL.nil); (on_goal 2 => omega);
                             (on_goal 2 => rfl); (on_goal 2 => assumption)) <;> assumption)
                        | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
                             apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; simp;
                             apply Runs.evle ?_ ?_;
                             (on_goal 4 => apply EvLL.cons);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.lit);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 6 => apply EvLe.snd);
                             (on_goal 6 => apply EvLe.snd);
                             (on_goal 6 => apply EvLe.var);
                             (on_goal 9 => apply EvLL.cons);
                             (on_goal 9 => apply Runs.evle ?_ ?_);
                             (on_goal 13 => apply EvLL.cons);
                             (on_goal 11 => apply EvLe.fst);
                             (on_goal 11 => apply EvLe.snd);
                             (on_goal 11 => apply EvLe.var);
                             (on_goal 14 => apply EvLL.cons);
                             (on_goal 14 => apply EvLe.var);
                             (on_goal 15 => apply EvLL.cons);
                             (on_goal 15 => apply EvLe.var);
                             (on_goal 16 => exact EvLL.nil); (on_goal 11 => rfl);
                             (on_goal 11 => rfl); (on_goal 11 => rfl);
                             (on_goal 11 => assumption);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => omega);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption);
                             (on_goal 2 => apply EvLL.cons);
                             (on_goal 2 => apply EvLe.iteT);
                             (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl);
                             (on_goal 2 => simp); (on_goal 2 => apply EvLe.iteT);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.fst);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => assumption); (on_goal 2 => simp);
                             (on_goal 2 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 7 => apply EvLL.cons);
                             (on_goal 7 => apply EvLe.var);
                             (on_goal 8 => apply EvLL.cons);
                             (on_goal 8 => apply EvLe.var);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption);
                             (on_goal 2 => exact EvLL.nil);
                             (on_goal 2 => assumption)) <;> assumption)); done) | (simp only [regSize,List.length_map]; ring_nf; omega)
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PatternRowProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
abbrev fMemberBit : ℕ := 85
abbrev fRowBits : ℕ := 86
abbrev fLetterBits : ℕ := 87
abbrev fNullableBit : ℕ := 88
theorem reg_val_size (r : Reg q) : sz r ≤ 3*regSize r := by
  induction r with
  | zero | epsilon | char _ => exact le_rfl
  | plus x y ih jh | comp x y ih jh =>
    change 1+(sz x+sz y+1)+1 ≤ 3*(regSize x+regSize y+1); omega
  | star x ih => change 1+sz x+1 ≤ 3*(regSize x+1); omega
theorem member_bit (xs : List (Reg q)) (r : Reg q) : memberBit xs r=true ↔ r∈xs := by
  simp only [memberBit,List.any_eq_true,beq_iff_eq]
  exact ⟨fun ⟨s,mem,eq⟩ => PositionMatcher.regCode_injective eq ▸ mem,fun h => ⟨r,h,rfl⟩⟩
def memberBitTm : Tm := .call Lib1.fMem [.var 1,.var 0]
def nullableBitTm : Tm := .call fNullable [.var 1]
def rowBitsTm : Tm :=
  let ctx := Tm.var 0
  let r := Tm.var 1
  .call Lib1.fMap [.lit fMemberBit,.call fContinuations [r,.lit 1,.fst ctx],.snd ctx]
def letterBitsTm : Tm :=
  let nodes := Tm.var 0
  let symbol := Tm.var 1
  .call Lib1.fFlatMap [.lit fRowBits,.cons symbol nodes,nodes]
theorem bool_nat_val (v : Bool) : toVal v=toVal v.toNat := by cases v <;> rfl
structure PatternFunctions (Δ : ℕ → Option Tm) : Prop where
  lib : Lib1.Δ ⊑ Δ
  nullable : Δ fNullable=some nullableTm
  attach : Δ fAttach=some attachTm
  front : Δ fContinuations=some continuationsTm
  member : Δ fMemberBit=some memberBitTm
  row : Δ fRowBits=some rowBitsTm
  letter : Δ fLetterBits=some letterBitsTm
  finalBit : Δ fNullableBit=some nullableBitTm
theorem map_uniform {α β : Type} [ToVal α] [ToVal β] {B : ℕ} {Δ : ℕ → Option Tm} (lib : Lib1.Δ ⊑ Δ)
    (fid : ℕ) (ctx : Val) (g : α → β) (xs : List α) (C : ℕ)
    (cb : ∀ a∈xs, Runs Δ B fid [ctx,toVal a] (toVal (g a)) C) :
    Runs Δ B Lib1.fMap [.nat fid,ctx,toVal xs] (toVal (xs.map g)) ((C+20)*xs.length+6) := by
  apply (Lib1.map_runs lib B fid ctx g (fun _ => C) xs cb).mono
  have bound := sum_map_bound xs (fun _ => C) C (fun _ _ => le_rfl)
  rw [Nat.add_mul]; omega
theorem flat_uniform {α β : Type} [ToVal α] [ToVal β] {B : ℕ} {Δ : ℕ → Option Tm} (lib : Lib1.Δ ⊑ Δ)
    (fid : ℕ) (ctx : Val) (g : α → List β) (xs : List α) (C L : ℕ)
    (cb : ∀ a∈xs, Runs Δ B fid [ctx,toVal a] (toVal (g a)) C) (len : ∀ a∈xs, (g a).length ≤ L) :
    Runs Δ B Lib1.fFlatMap [.nat fid,ctx,toVal xs] (toVal (xs.flatMap g)) ((C+10*L+20)*xs.length+8) := by
  apply (Lib1.flatMap_runs lib B fid ctx g (fun _ => C) xs cb).mono
  have h := sum_map_bound xs (fun a => C+10*(g a).length+20) (C+10*L+20) (fun a hit => by have := len a hit; omega)
  omega
theorem member_runs {B : ℕ} {Δ : ℕ → Option Tm} (p : PatternFunctions Δ) (large : 90 < B)
    (xs : List (Reg q)) (r : Reg q) :
    Runs Δ B fMemberBit [toVal xs,regVal r] (toVal (memberBit xs r).toNat)
      ((90*regSize r+24)*(xs.length+1)+20) := by
  have query := Lib1.mem_runs p.lib B (by omega) r xs _ (member_bit xs r)
  rw [bool_nat_val] at query
  refine Runs.mk p.member ?_; apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · have h := reg_val_size r
    nlinarith [Nat.mul_le_mul_right (xs.length+1) (Nat.mul_le_mul_left 30 h)]
def rowBudget (H N : ℕ) := 2000*H^2+((90*H+24)*(H+1)+40)*N+40
theorem row_runs {B H : ℕ} {Δ : ℕ → Option Tm} (p : PatternFunctions Δ) (large : 90 < B)
    (xs : List (Reg q)) (r : Reg q) (a : ℕ) (source : regSize r ≤ H) (targets : ∀ t∈xs, regSize t ≤ H) :
    Runs Δ B fRowBits [toVal (a,xs),regVal r] (toVal (rowBits xs a r)) (rowBudget H xs.length) := by
  let F := selected r true a
  have front := selected_runs p.lib p.front p.nullable p.attach large r true a
  have size : F.length ≤ H := (selected_size r true a).trans source
  let C := (90*H+24)*(H+1)+20
  have collect := map_uniform (B := B) p.lib fMemberBit (toVal F) (fun t => (memberBit F t).toNat) xs C (fun t hit => by
    apply (member_runs p large F t).mono
    exact Nat.add_le_add_right (Nat.mul_le_mul (by have := targets t hit; omega) (by omega)) 20)
  have fid : fMemberBit < B := by change 85 < B; omega
  refine Runs.mk p.row ?_; apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply Runs.evle ?_ ?_); (on_goal 8 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.lit);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.var);
     (on_goal 11 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => omega); (on_goal 6 => rfl);
     (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · dsimp [rowBudget,C]
    have sq := Nat.pow_le_pow_left source 2
    ring_nf at sq ⊢
    omega
theorem rows_runs {B H : ℕ} {Δ : ℕ → Option Tm} (p : PatternFunctions Δ) (large : 90 < B)
    (xs : List (Reg q)) (a : ℕ) (sizes : ∀ t∈xs, regSize t ≤ H) :
    Runs Δ B fLetterBits [toVal xs,.nat a] (toVal (letterRows xs a))
      ((rowBudget H xs.length+10*xs.length+20)*xs.length+20) := by
  have group := flat_uniform (B := B) p.lib fRowBits (toVal (a,xs)) (rowBits xs a) xs (rowBudget H xs.length) xs.length
    (fun t h => row_runs p large xs t a (sizes t h) sizes) (fun _ _ => by simp [rowBits])
  have fid : fRowBits < B := by change 86 < B; omega
  refine Runs.mk p.letter ?_; apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var); (on_goal 9 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PatternTablesProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
abbrev fPatternTable : ℕ := 89
def patternTableTm : Tm :=
  let r := Tm.var 0
  let support := Tm.call fContinuations [r,.lit 0,.lit 0]
  let all := Tm.cons r support
  let xs := Tm.var 0
  let letters := Tm.call Lib1.fRange [.var 2]
  let accepting := Tm.call Lib1.fMap [.lit fNullableBit,.lit 0,xs]
  let moves := Tm.call Lib1.fFlatMap [.lit fLetterBits,xs,letters]
  .letE all (.cons (.call Lib1.fLength [xs]) (.call Lib1.fAppend [accepting,moves]))
theorem nullable_bit_runs {B : ℕ} {Δ : ℕ → Option Tm} (p : PatternFunctions Δ) (large : 90 < B) (r : Reg q) :
    Runs Δ B fNullableBit [.nat 0,regVal r] (toVal r.matchEpsilon.toNat) (120*regSize r+10) := by
  have check := nullable_runs (B := B) p.nullable (by omega) r
  rw [bool_nat_val] at check
  refine Runs.mk p.finalBit ?_; apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega
theorem letter_rows_length (xs : List (Reg q)) (a : ℕ) : (letterRows xs a).length=xs.length*xs.length := by
  simp [letterRows,List.length_flatMap,Function.comp_def,rowBits]
def letterBudget (H N : ℕ) := (rowBudget H N+10*N+20)*N+20
def patternBudget (q s n : ℕ) :=
  let H := (s+1)^2
  2000*s^2+(120*H+30)*n+(letterBudget H n+10*(n*n)+20)*q+100*(q+n+1)+100
theorem pattern_runs {Δ : ℕ → Option Tm} {B : ℕ} (p : PatternFunctions Δ) (body : Δ fPatternTable=some patternTableTm)
    (r : Reg q) (large : 90 < B) (alphabet : q+2 < B) (length : 8*(positions r).length+8 < B) :
    Runs Δ B fPatternTable [regVal r,.nat q] (toVal (patternWords r)) (patternBudget q (regSize r) (positions r).length) := by
  let xs := positions r
  let H := (regSize r+1)^2
  have size (t : Reg q) (mem : t∈xs) : regSize t ≤ H := by
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
    rw [←eq]; exact PositionMatcher.continuation_size r i
  have sup := selected_runs (B := B) p.lib p.front p.nullable p.attach large r false 0
  rw [selected_all] at sup
  have count := Lib1.length_runs p.lib B xs length
  have syms := Lib1.range_runs p.lib B q alphabet
  have fin := map_uniform (B := B) p.lib fNullableBit (.nat 0) (fun x : Reg q => x.matchEpsilon.toNat) xs (120*H+10)
    (fun t h => (nullable_bit_runs p large t).mono (by have := size t h; omega))
  have table := flat_uniform (B := B) p.lib fLetterBits (toVal xs) (letterRows xs) (List.range q) (letterBudget H xs.length)
    (xs.length*xs.length) (fun a _ => rows_runs p large xs a size) (fun a _ => (letter_rows_length xs a).le)
  have glue := Lib1.append_runs p.lib B (finals xs) (transitionWords r)
  have id₁ : fNullableBit < B := by change 88 < B; omega
  have id₂ : fLetterBits < B := by change 87 < B; omega
  refine Runs.mk body ?_; apply EvLe.mono
  · (apply EvLe.letE; apply EvLe.cons; apply EvLe.var;
     (on_goal 2 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.lit); (on_goal 9 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => omega);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply Runs.evle ?_ ?_); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 2 => apply Runs.evle ?_ ?_);
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply Runs.evle ?_ ?_);
     (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.lit);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
     (on_goal 10 => exact EvLL.nil); (on_goal 5 => omega); (on_goal 5 => rfl);
     (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => assumption);
     (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply Runs.evle ?_ ?_);
     (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply Runs.evle ?_ ?_);
     (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
     (on_goal 11 => exact EvLL.nil); (on_goal 10 => rfl); (on_goal 10 => assumption);
     (on_goal 8 => exact EvLL.nil); (on_goal 5 => omega); (on_goal 5 => rfl); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => exact EvLL.nil); (on_goal 3 => assumption); rfl)
  · simp only [patternBudget,finals,List.length_map,List.length_range]
    change _ ≤ 2000*regSize r^2+(120*H+30)*xs.length+
      (letterBudget H xs.length+10*(xs.length*xs.length)+20)*q+100*(q+xs.length+1)+100
    ring_nf; omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PatternInputTables
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
theorem flat_get {A B : Type} (xs : List A) (f : A → List B) (L : ℕ) (size : ∀ a∈xs, (f a).length=L)
    (i : Fin xs.length) (j : ℕ) (bound : j < L) : (xs.flatMap f)[i.val*L+j]?=(f xs[i.val])[j]? := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    have width := size x (by simp)
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero,List.flatMap_cons]
      exact List.getElem?_append_left (by omega)
    | succ i =>
      simp only [Fin.val_succ,List.getElem_cons_succ,List.flatMap_cons,Nat.succ_mul]
      rw [List.getElem?_append_right (show (f x).length ≤ i.val*L+L+j by omega)]
      have sub : i.val*L+L+j-(f x).length=i.val*L+j := by omega
      rw [sub]; exact ih (fun t ht => size t (by simp [ht])) i
theorem row_bit (r : Reg q) (a : Fin q) (i j : Position r) :
    (rowBits (positions r) a.val (continuation r i))[j.val]?=some (PositionMatcher.edge r i a j).toNat := by
  simp only [rowBits,List.getElem?_map,List.getElem?_eq_getElem j.isLt,Option.map_some,selected_front]
  rfl
theorem transition_entry (r : Reg q) (a : Fin q) (i j : Position r) :
    let n := (positions r).length
    (transitionWords r)[a.val*(n*n)+(i.val*n+j.val)]?=some (PositionMatcher.edge r i a j).toNat := by
  intro n
  let pos : Fin (List.range q).length := ⟨a.val,by simpa using a.isLt⟩
  have key : (List.range q)[pos.val]=a.val := by simp [pos]
  have fit : i.val*n+j.val < n*n := by
    have lim := Nat.mul_le_mul_right n i.isLt
    change (i.val+1)*n ≤ n*n at lim
    rw [Nat.succ_mul] at lim
    have small : j.val < n := j.isLt
    omega
  have syms := flat_get (List.range q) (letterRows (positions r)) (n*n)
    (fun _ _ => letter_rows_length ..) pos _ fit
  rw [key] at syms
  have states := flat_get (positions r) (rowBits (positions r) a.val) n
    (fun t _ => by simp [n,rowBits]) i j.val j.isLt
  exact syms.trans (states.trans (row_bit r a i j))
theorem table_edge (r : Reg q) (a : Fin q) (i j : Position r) :
    let n := (positions r).length
    (patternWords r)[1+n+(a.val*(n*n)+(i.val*n+j.val))]?=some (PositionMatcher.edge r i a j).toNat := by
  intro n
  let off := a.val*(n*n)+(i.val*n+j.val)
  change (patternWords r)[1+n+off]?=_
  rw [show 1+n+off=(n+off)+1 by omega]
  simp only [patternWords,List.getElem?_cons_succ]
  have len : (finals (positions r)).length=n := by simp [finals,n]
  rw [List.getElem?_append_right (show (finals (positions r)).length ≤ n+off by omega),len,
    show n+off-n=off by omega]
  exact transition_entry r a i j
theorem transition_words_length (r : Reg q) : (transitionWords r).length=q*((positions r).length*(positions r).length) := by
  simp [transitionWords,List.length_flatMap,Function.comp_def,letter_rows_length]
theorem pattern_words_length (r : Reg q) : (patternWords r).length=1+(positions r).length+q*((positions r).length*(positions r).length) := by
  simp [patternWords,finals,transition_words_length]; omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.WordRAM.Frame
section
namespace Lax808846Proofs.Imp
instance : DecidablePred Com.reads := Com.decReads
end Lax808846Proofs.Imp
namespace Lax808846Proofs.Reasoning
open Lax808846Proofs.Imp
end Lax808846Proofs.Reasoning
end

-- BackreferenceMatching.ArrayIteration
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem read_scalar {B : ℕ} {s : Env} {i : String} {v : ℕ} (eq : s.vars i=v) (fit : v < B) :
    (Lax808846Proofs.Imp.Expr.var i).evalB B s=some v := by
  simpa only [eq] using evalB_var (σ := s) (x := i) (by rwa [eq] : s.vars i < B)
theorem advance {B : ℕ} (s : Env) (i : String) (a : ℕ) (value : s.vars i=a) (fit : a+1 < B) :
    Lax808846Proofs.Reasoning.Run B (next i) s (s.setVar i (a+1)) 4 :=
  Lax808846Proofs.Reasoning.Run.assign (evalB_bin (op := .add) (read_scalar value (by omega))
    (evalB_lit (by omega : 1 < B)) fit)
/-- A counted loop costs one comparison and one bounded increment in
addition to the certified body cost. The invariant includes the arrays
being built and any preserved input cells. -/
theorem up_from {B n C : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (small : n < B)
    (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s →
      ∃ z, Lax808846Proofs.Reasoning.Run B body s z C ∧ z.vars idx=k ∧ I (k+1) (z.setVar idx (k+1)))
    (k : ℕ) (hk : k ≤ n) (s : Env) (inv : I k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (up idx lim body) s t ((C+8)*(n-k)+4) ∧ I n t := by
  generalize hd : n-k=d
  induction d generalizing k s with
  | zero =>
    have eq : k=n := by omega
    subst k
    have p := counter n s inv
    have cond := evalB_condLt (read_scalar p.1 small) (read_scalar p.2 small)
    exact ⟨s,Lax808846Proofs.Reasoning.Run.while_false (c := .seq body (next idx)) (by simpa using cond),inv⟩
  | succ d ih =>
    have lt : k < n := by omega
    have p := counter k s inv
    have cond := evalB_condLt (read_scalar p.1 (lt.trans small)) (read_scalar p.2 small)
    have yes : (Cond.lt (.var idx) (.var lim)).evalB B s=some true := by simpa [lt] using cond
    obtain ⟨z,r,pos,step⟩ := item k lt s inv
    have inc := advance (B := B) z idx k pos (by omega)
    obtain ⟨t,tail,last⟩ := ih (k+1) (by omega) (z.setVar idx (k+1)) step (by omega)
    obtain ⟨a,ha,head⟩ := r.seq inc
    obtain ⟨b,hb,rest⟩ := tail
    have all := BigStepB.while_true yes head rest
    refine ⟨t,⟨_,?_,all⟩,last⟩
    change 1+3+a+b ≤ (C+8)*(d+1)+4
    rw [Nat.mul_add]; omega
theorem for_range {B n C : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (small : n < B)
    (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s →
      ∃ z, Lax808846Proofs.Reasoning.Run B body s z C ∧ z.vars idx=k ∧ I (k+1) (z.setVar idx (k+1)))
    (s : Env) (init : I 0 (s.setVar idx 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (forRange idx lim body) s t ((C+8)*n+6) ∧ I n t := by
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := idx) (evalB_lit (σ := s) (by omega : 0 < B))
  obtain ⟨t,r,last⟩ := up_from idx lim body I small counter item 0 (by omega) _ init
  exact ⟨t,(zero.seq r).mono (by change 2+((C+8)*(n-0)+4) ≤ _; rw [Nat.sub_zero]; omega),last⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.BooleanReduction
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem bool_word (b : Bool) {B : ℕ} (one : 1 < B) : b.toNat < B := by cases b <;> simp <;> omega
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.DyadicSubstrings
section
namespace BackreferenceMatching.SubstringIndex
variable {α : Type} [DecidableEq α]
/-- Equal keys receive the same in-range name. The definition also fixes the
default used for a suffix extending past the end of the text. -/
def compress (keys : List α) : List ℕ := keys.map keys.idxOf
def lookup (row : List ℕ) (i : ℕ) : ℕ := row[i]?.getD row.length
def pairKeys (row : List ℕ) (d : ℕ) : List (ℕ × ℕ) :=
  (List.range row.length).map (fun i => (lookup row i, lookup row (i+d)))
/-- Row k stores names for all blocks of length 2^k. Each row has one entry
per text position, regardless of the alphabet and of k. -/
def names (text : List α) : ℕ → List ℕ
  | 0 => compress text
  | k+1 => compress (pairKeys (names text k) (2^k))
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.DyadicLCE
section
namespace BackreferenceMatching.SubstringIndex
variable {α : Type}
def namedQuery [DecidableEq α] (w : List α) (k i j : ℕ) : Bool :=
  decide (i+2^k ≤ w.length ∧ j+2^k ≤ w.length ∧ lookup (names w k) i=lookup (names w k) j)
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RadixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem Window.setVar {s : Env} {a : String} {n : ℕ} {ws : Fin n → ℕ} (h : Window s a n ws)
    (k : String) (v : ℕ) : Window (s.setVar k v) a n ws := ⟨h.size,h.get⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPlacement
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem Window.copy {s t : Env} {k : String} {n : ℕ} {f : Fin n → ℕ} (w : Window s k n f)
    (same : t.arrs k=s.arrs k) : Window t k n f := ⟨by simpa only [same] using w.size,fun i => by rw [same]; exact w.get i⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.ArrayTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
theorem array_length {B K : ℕ} {c : Com} {s t : Env} (run : Lax808846Proofs.Reasoning.Run B c s t K) (a : String) :
    (t.arrs a).length=(s.arrs a).length := by
  obtain ⟨k,cost,big⟩ := run.bigStep
  clear run cost
  induction big with
  | skip | assign | while_false | read | write => rfl
  | store => simp only [Env.setArr]; split <;> simp_all
  | seq _ _ ih jh | while_true _ _ _ ih jh => exact jh.trans ih
  | ite_true _ _ ih | ite_false _ _ ih => exact ih
/-- A tabulation can read every array other than its destination, and every
scalar other than its loop counter. -/
structure Unchanged (src s : Env) (dst : String) : Prop where
  scalar : ∀ x, x≠"index" → s.vars x=src.vars x
  array : ∀ x, x≠dst → s.arrs x=src.arrs x
theorem tabulate_native {B n : ℕ} (dst : String) (addr value : Lax808846Proofs.Imp.Expr) (s : Env)
    (address result : Fin n → ℕ) (length : s.vars "length"=n) (cap : n < B)
    (space : ∀ i, address i < (s.arrs dst).length) (distinct : Function.Injective address)
    (reads : ∀ (i : Fin n) t, t.vars "index"=i.val → Unchanged s t dst →
      addr.evalB B t=some (address i) ∧ value.evalB B t=some (result i)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (tabulate dst addr value) s t ((9+addr.size+value.size)*n+6) ∧
      (∀ i, (t.arrs dst)[address i]?=some (result i)) ∧
      ∀ j, (∀ i, address i≠j) → (t.arrs dst)[j]?=(s.arrs dst)[j]? := by
  let I (k : ℕ) (u : Env) := u.vars "index"=k ∧ Unchanged s u dst ∧ (u.arrs dst).length=(s.arrs dst).length ∧
    (∀ j : Fin n, j.val < k → (u.arrs dst)[address j]?=some (result j)) ∧
    ∀ j, (∀ i : Fin n, i.val < k → address i≠j) → (u.arrs dst)[j]?=(s.arrs dst)[j]?
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,⟨fun x ne => by simp [Env.setVar,ne],fun _ _ => rfl⟩,
    rfl,fun _ lt => by omega,fun _ _ => rfl⟩
  have counters k u (h : I k u) : u.vars "index"=k ∧ u.vars "length"=n :=
    ⟨h.1,(h.2.1.scalar _ (by decide)).trans length⟩
  let body := Com.store dst addr value
  have item k (inside : k < n) u (h : I k u) :
      ∃ z, Lax808846Proofs.Reasoning.Run B body u z (1+addr.size+value.size) ∧
        z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,inside⟩
    let z := u.setArr dst (address i) (result i)
    obtain ⟨ha,hv⟩ := reads i u h.1 h.2.1
    have room : address i < (u.arrs dst).length := by rw [h.2.2.1]; exact space i
    have arr : z.arrs dst=(u.arrs dst).set (address i) (result i) := by simp [z,Env.setArr]
    refine ⟨z,Lax808846Proofs.Reasoning.Run.store ha hv room,h.1,by simp,⟨?_,?_⟩,?_,?_,?_⟩
    · intro x ne; simpa [z,Env.setVar,ne] using h.2.1.scalar x ne
    · intro x ne; simpa [z,Env.setArr,ne] using h.2.1.array x ne
    · change (z.arrs dst).length=_; simpa [arr] using h.2.2.1
    · intro j bound
      change (z.arrs dst)[address j]?=_
      rw [arr]
      by_cases eq : i=j
      · subst j; exact List.getElem?_set_self room
      · rw [List.getElem?_set_ne (fun e => eq (distinct e))]
        exact h.2.2.2.1 j (by have ne : j.val≠k := fun a => eq (Fin.ext a.symm); omega)
    · intro j untouched
      change (z.arrs dst)[j]?=_
      rw [arr,List.getElem?_set_ne (untouched i (by change k < k+1; omega))]
      exact h.2.2.2.2 j (fun i hi => untouched i (by omega))
  obtain ⟨t,run,final⟩ := for_range "index" "length" body I cap counters item s init
  exact ⟨t,run.mono (by rw [show 1+addr.size+value.size+8=9+addr.size+value.size by omega]),fun i => final.2.2.2.1 i i.isLt,fun j h => final.2.2.2.2 j (fun i _ => h i)⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ArrayGather
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
/-- Pointwise evaluation while the destination array is being written. -/
def ReadAt (B : ℕ) (dst : String) (s : Env) {n : ℕ} (e : Lax808846Proofs.Imp.Expr) (f : Fin n → ℕ) :=
  ∀ (i : Fin n) (t : Env), t.vars "index"=i.val → Unchanged s t dst → e.evalB B t=some (f i)
variable {B n : ℕ} {dst : String} {s : Env}
theorem ReadAt.index (h : n < B) : ReadAt B dst s (.var "index") (fun i : Fin n => i.val) :=
  fun i _ iv _ => read_scalar iv (i.isLt.trans h)
theorem ReadAt.scalar (x : String) (a : ℕ) (dif : x≠"index") (eq : s.vars x=a) (fit : a < B) :
    ReadAt B dst s (.var x) (fun _ : Fin n => a) := fun _ _ _ same => read_scalar ((same.scalar x dif).trans eq) fit
theorem ReadAt.lit (x : ℕ) (fit : x < B) : ReadAt B dst s (.lit x) (fun _ : Fin n => x) :=
  fun _ _ _ _ => evalB_lit fit
theorem ReadAt.get {m : ℕ} {x : String} {idx : Fin n → Fin m} {v : Fin m → ℕ}
    {e : Lax808846Proofs.Imp.Expr} (r : ReadAt B dst s e (fun i => (idx i).val))
    (arr : Window s x m v) (dif : x≠dst) (fit : ∀ i, v (idx i) < B) :
    ReadAt B dst s (.get x e) (fun i => v (idx i)) := by
  intro i t pos same
  have entry := arr.get (idx i)
  rw [←same.array x dif] at entry
  exact evalB_get (r i t pos same) entry (fit i)
theorem ReadAt.bin {x y : Fin n → ℕ} {e f : Lax808846Proofs.Imp.Expr}
    (op : Bop) (l : ReadAt B dst s e x) (r : ReadAt B dst s f y) (fit : ∀ i, op.apply (x i) (y i) < B) :
    ReadAt B dst s (.bin op e f) (fun i => op.apply (x i) (y i)) :=
  fun i t p eq => evalB_bin (l i t p eq) (r i t p eq) (fit i)
theorem map_native (dst : String) (v : Fin n → ℕ) (e : Lax808846Proofs.Imp.Expr)
    (len : s.vars "length"=n) (small : n < B) (space : n ≤ (s.arrs dst).length) (read : ReadAt B dst s e v) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (tabulate dst (.var "index") e) s t ((10+e.size)*n+6) ∧ Window t dst n v := by
  obtain ⟨t,run,cells,_⟩ := tabulate_native dst (.var "index") e s Fin.val v len small
    (fun i => i.isLt.trans_le space) Fin.val_injective
    (fun i t p eq => ⟨ReadAt.index small i t p eq,read i t p eq⟩)
  exact ⟨t,run,by rw [array_length run]; exact space,cells⟩
theorem copy_range {srcName dstName : String} {v : Fin n → ℕ} (ne : srcName≠dstName)
    (src : Window s srcName n v) (fit : ∀ i, v i < B) (len : s.vars "length"=n) (small : n < B)
    (space : n ≤ (s.arrs dstName).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (copyRange srcName dstName) s t (12*n+6) ∧ Window t dstName n v :=
  map_native dstName v _ len small space ((ReadAt.index small).get (idx := id) src ne fit)
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.PatternPorts
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Functional
theorem window_slice {s : Env} {bank : String} {w : List ℕ}
    (t : Window s bank w.length (fun i => w[i.val])) (u xs v : List ℕ) (parts : w=u++xs++v) (i a : ℕ)
    (entry : xs[i]?=some a) : (s.arrs bank)[u.length+i]?=some a := by
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp entry
  have total : u.length+i < w.length := by rw [parts]; simp only [List.length_append]; omega
  have get := t.get ⟨u.length+i,total⟩
  have right : w[u.length+i]?=some a := by
    rw [parts,List.getElem?_append_left (by simp; omega : u.length+i < (u++xs).length)]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact entry
  exact get.trans ((List.getElem?_eq_getElem total).symm.trans right)
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeMatrixIndex
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
theorem log_capacity_le (n : ℕ) : logCapacity n ≤ 2*(n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    have small : 2^(n+1).log2 ≤ n+1 := Nat.log2_self_le (Nat.succ_ne_zero n)
    change 2^((n+1).log2+1) ≤ 2*((n+1)+1)
    rw [pow_succ]; omega
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.AutomataOperations
section
namespace BackreferenceMatching.Automata
variable {α S T : Type}
theorem from_states (M : NFA α S) (A : Set S) (w : List α) :
    w ∈ M.acceptsFrom A ↔ ∃ s ∈ A, w ∈ M.acceptsFrom {s} := by
  constructor
  · rintro ⟨t,ht,hr⟩
    obtain ⟨s,hs,h⟩ := M.mem_evalFrom_iff_exists.mp hr
    exact ⟨s,hs,t,ht,h⟩
  · rintro ⟨s,hs,t,ht,hr⟩
    exact ⟨t,ht,M.mem_evalFrom_iff_exists.mpr ⟨s,hs,hr⟩⟩
theorem from_cons (M : NFA α S) (s : S) (a : α) (w : List α) :
    a :: w ∈ M.acceptsFrom {s} ↔ ∃ t ∈ M.step s a, w ∈ M.acceptsFrom {t} := by
  rw [NFA.cons_mem_acceptsFrom,NFA.stepSet_singleton,from_states]
theorem from_nil (M : NFA α S) (s : S) : [] ∈ M.acceptsFrom {s} ↔ s ∈ M.accept := by
  rw [NFA.nil_mem_acceptsFrom]
  simp
theorem start_cons (M : NFA α S) (a : α) (w : List α) :
    a :: w ∈ M.accepts ↔ ∃ t ∈ M.stepSet M.start a, w ∈ M.acceptsFrom {t} := by
  rw [NFA.accepts_eq_acceptsFrom_start,NFA.cons_mem_acceptsFrom,from_states]
/-- Concatenation with no epsilon transitions. A transition out of an accepting
left state may consume the first letter of the right-hand word. -/
def appendNFA (M : NFA α S) (N : NFA α T) : NFA α (S ⊕ T) where
  start := fun st => match st with | .inl s => s ∈ M.start | .inr _ => False
  accept := fun st => match st with
    | .inl s => s ∈ M.accept ∧ [] ∈ N.accepts
    | .inr t => t ∈ N.accept
  step st a next := match st,next with
    | .inl s,.inl u => u ∈ M.step s a
    | .inl s,.inr t => s ∈ M.accept ∧ t ∈ N.stepSet N.start a
    | .inr _,.inl _ => False
    | .inr s,.inr t => t ∈ N.step s a
theorem appendNFA_right (M : NFA α S) (N : NFA α T) (t : T) (w : List α) :
    w ∈ (appendNFA M N).acceptsFrom {.inr t} ↔ w ∈ N.acceptsFrom {t} := by
  induction w generalizing t with
  | nil => rw [from_nil,from_nil]; rfl
  | cons a w ih =>
    rw [from_cons,from_cons]
    constructor
    · rintro ⟨s,hs,hw⟩
      cases s with
      | inl _ => exact False.elim hs
      | inr s => exact ⟨s,hs,(ih s).mp hw⟩
    · rintro ⟨s,hs,hw⟩; exact ⟨.inr s,hs,(ih s).mpr hw⟩
theorem appendNFA_left (M : NFA α S) (N : NFA α T) (s : S) (w : List α) :
    w ∈ (appendNFA M N).acceptsFrom {.inl s} ↔
      ∃ u v, w = u ++ v ∧ u ∈ M.acceptsFrom {s} ∧ v ∈ N.accepts := by
  induction w generalizing s with
  | nil =>
    rw [from_nil]
    constructor
    · rintro ⟨hs,hn⟩; exact ⟨[],[],rfl,(from_nil ..).mpr hs,hn⟩
    · rintro ⟨u,v,h,hs,hn⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
      exact ⟨(from_nil ..).mp hs,hn⟩
  | cons a w ih =>
    rw [from_cons]
    constructor
    · rintro ⟨t,ht,hw⟩
      cases t with
      | inl t =>
        obtain ⟨u,v,rfl,hu,hv⟩ := (ih t).mp hw
        exact ⟨a :: u,v,rfl,(from_cons ..).mpr ⟨t,ht,hu⟩,hv⟩
      | inr t =>
        obtain ⟨hs,ht⟩ := ht
        exact ⟨[],a :: w,rfl,(from_nil ..).mpr hs,
          (start_cons ..).mpr ⟨t,ht,(appendNFA_right ..).mp hw⟩⟩
    · rintro ⟨u,v,he,hu,hv⟩
      cases u with
      | nil =>
        change a :: w = v at he
        subst v
        obtain ⟨t,ht,hw⟩ := (start_cons ..).mp hv
        exact ⟨.inr t,And.intro ((from_nil ..).mp hu) ht,(appendNFA_right ..).mpr hw⟩
      | cons x xs =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        obtain ⟨t,ht,hw⟩ := (from_cons ..).mp hu
        exact ⟨.inl t,ht,(ih t).mpr ⟨xs,v,rfl,hw,hv⟩⟩
theorem appendNFA_accepts (M : NFA α S) (N : NFA α T) (w : List α) :
    w ∈ (appendNFA M N).accepts ↔ ∃ u v, w = u ++ v ∧ u ∈ M.accepts ∧ v ∈ N.accepts := by
  rw [NFA.accepts_eq_acceptsFrom_start,from_states]
  constructor
  · rintro ⟨s,hs,hw⟩
    cases s with
    | inr _ => exact False.elim hs
    | inl s =>
      obtain ⟨u,v,rfl,hu,hv⟩ := (appendNFA_left ..).mp hw
      exact ⟨u,v,rfl,(from_states M M.start u).mpr ⟨s,hs,hu⟩,hv⟩
  · rintro ⟨u,v,rfl,hu,hv⟩
    obtain ⟨s,hs,hw⟩ := (from_states M M.start u).mp hu
    exact ⟨.inl s,hs,(appendNFA_left ..).mpr ⟨u,v,rfl,hw,hv⟩⟩
def pairTo (M : NFA α S) (N : NFA α T) (i : S) (j : T) : NFA α (S × T) where
  start := M.start ×ˢ N.start
  accept := {(i,j)}
  step st a := M.step st.1 a ×ˢ N.step st.2 a
theorem pair_step (M : NFA α S) (N : NFA α T) (i : S) (j : T)
    (A : Set S) (B : Set T) (a : α) :
    (pairTo M N i j).stepSet (A ×ˢ B) a = M.stepSet A a ×ˢ N.stepSet B a := by
  ext st
  rw [NFA.mem_stepSet]
  constructor
  · rintro ⟨⟨u,v⟩,⟨ha,hb⟩,hu,hv⟩
    exact ⟨M.mem_stepSet.mpr ⟨u,ha,hu⟩,N.mem_stepSet.mpr ⟨v,hb,hv⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,hu,he⟩ := M.mem_stepSet.mp ha
    obtain ⟨v,hv,hf⟩ := N.mem_stepSet.mp hb
    exact ⟨(u,v),⟨hu,hv⟩,he,hf⟩
theorem pair_evalFrom (M : NFA α S) (N : NFA α T) (i : S) (j : T)
    (A : Set S) (B : Set T) (w : List α) :
    (pairTo M N i j).evalFrom (A ×ˢ B) w = M.evalFrom A w ×ˢ N.evalFrom B w := by
  induction w generalizing A B with
  | nil => rfl
  | cons a w ih => rw [NFA.evalFrom_cons,NFA.evalFrom_cons,NFA.evalFrom_cons,pair_step,ih]
end BackreferenceMatching.Automata
end

-- BackreferenceMatching.UnaryPowerAutomata
section
namespace BackreferenceMatching.Repetition
open Automata
variable {α S : Type}
/-- Read one whole block as one unary letter. Prefix and suffix words are
absorbed into the start and accepting sets of the original automaton. -/
def blockNFA (M : NFA α S) (pre root post : List α) : NFA Unit S where
  start := M.eval pre
  accept := {s | post ∈ M.acceptsFrom {s}}
  step s _ := M.evalFrom {s} root
theorem block_step (M : NFA α S) (pre root post : List α) (T : Set S) :
    (blockNFA M pre root post).stepSet T () = M.evalFrom T root := by
  ext s
  exact NFA.mem_stepSet.trans M.mem_evalFrom_iff_exists.symm
theorem block_eval (M : NFA α S) (pre root post : List α) (T : Set S) (n : ℕ) :
    (blockNFA M pre root post).evalFrom T (List.replicate n ()) = M.evalFrom T (copies n root) := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,copies_succ,NFA.evalFrom_cons,block_step,ih,NFA.evalFrom_append]
theorem block_accepts (M : NFA α S) (pre root post : List α) (n : ℕ) :
    List.replicate n () ∈ (blockNFA M pre root post).accepts ↔
      pre++copies n root++post ∈ M.accepts := by
  change (∃ t, post ∈ M.acceptsFrom {t} ∧
    t ∈ (blockNFA M pre root post).evalFrom (M.eval pre) _) ↔ _
  rw [block_eval,NFA.accepts_eq_acceptsFrom_start,NFA.append_mem_acceptsFrom,NFA.evalFrom_append]
  exact (exists_congr (fun _ => and_comm)).trans (from_states M (M.evalFrom (M.eval pre) (copies n root)) post).symm
def slice (d i : ℕ) (T : Set S) : Set (Fin (d+1) × S) := {x | x.1=phase d i ∧ x.2∈T}
/-- Advance the original automaton once per full group of d+1 letters. Each
intermediate phase has a single outgoing transition per state. -/
def dilate (A : NFA Unit S) (d : ℕ) : NFA Unit (Fin (d+1) × S) where
  start := slice d 0 A.start
  accept := slice d 0 A.accept
  step v _ := slice d (v.1.val+1)
    (if v.1.val=d then A.step v.2 () else {v.2})
theorem dilate_step (A : NFA Unit S) (d n : ℕ) (T : Set S) :
    (dilate A d).stepSet (slice d n T) () =
      slice d (n+1) (if n%(d+1)=d then A.stepSet T () else T) := by
  have phaseEq : phase d ((phase d n).val+1)=phase d (n+1) := by
    apply Fin.ext
    change (n%(d+1)+1)%(d+1)=(n+1)%(d+1)
    exact Nat.mod_add_mod _ _ _
  ext z
  rw [NFA.mem_stepSet]
  constructor
  · rintro ⟨⟨j,s⟩,⟨rfl,hs⟩,ht⟩
    change z.1=phase d ((phase d n).val+1) ∧ z.2∈(if (phase d n).val=d then A.step s () else {s}) at ht
    refine ⟨ht.1.trans phaseEq,?_⟩
    by_cases h : n%(d+1)=d
    · rw [if_pos h]
      exact A.mem_stepSet.mpr ⟨s,hs,by simpa [phase,h] using ht.2⟩
    · rw [if_neg h]
      have he : z.2=s := by simpa [phase,h] using ht.2
      exact he ▸ hs
  · rintro ⟨hz,hs⟩
    by_cases h : n%(d+1)=d
    · rw [if_pos h] at hs
      obtain ⟨s,hm,he⟩ := A.mem_stepSet.mp hs
      exact ⟨(phase d n,s),⟨rfl,hm⟩,hz.trans phaseEq.symm,by simpa [phase,h] using he⟩
    · rw [if_neg h] at hs
      exact ⟨(phase d n,z.2),⟨rfl,hs⟩,hz.trans phaseEq.symm,by simp [phase,h]⟩
theorem dilate_eval (A : NFA Unit S) (d n : ℕ) :
    (dilate A d).eval (List.replicate n ()) =
      slice d n (A.eval (List.replicate (n/(d+1)) ())) := by
  induction n with
  | zero => simp [NFA.eval,dilate]
  | succ n ih =>
    have last (k : ℕ) : List.replicate (k+1) ()=List.replicate k ()++[()] := by
      exact List.replicate_add ..
    change (dilate A d).evalFrom _ _ = _
    rw [last,NFA.evalFrom_append,NFA.evalFrom_singleton]
    change (dilate A d).stepSet ((dilate A d).eval (List.replicate n ())) ()=_
    rw [ih,dilate_step]
    by_cases wrap : n%(d+1)=d
    · rw [if_pos wrap]
      have div : (n+1)/(d+1)=n/(d+1)+1 := by
        have decomp := Nat.mod_add_div n (d+1)
        have eq : n+1=(n/(d+1)+1)*(d+1) := by nlinarith
        rw [eq,Nat.mul_div_cancel _ (by omega)]
      rw [div,last]
      simp only [NFA.eval,NFA.evalFrom_append,NFA.evalFrom_singleton]
    · rw [if_neg wrap]
      have rem : n%(d+1) < d+1 := Nat.mod_lt _ (by omega)
      have div : (n+1)/(d+1)=n/(d+1) := by
        have hlt : n%(d+1)+1 < d+1 := by omega
        have eq : n+1=(n%(d+1)+1)+(d+1)*(n/(d+1)) := by have := Nat.mod_add_div n (d+1); omega
        rw [eq,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hlt,Nat.zero_add]
      rw [div]
theorem dilate_accepts (A : NFA Unit S) (d n : ℕ) :
    List.replicate n () ∈ (dilate A d).accepts ↔
      ∃ j, n=(d+1)*j ∧ List.replicate j () ∈ A.accepts := by
  change (∃ t ∈ slice d 0 A.accept, t ∈ (dilate A d).eval (List.replicate n ())) ↔ _
  rw [dilate_eval]
  constructor
  · rintro ⟨⟨i,s⟩,⟨hi,haccept⟩,hj,hreach⟩
    have hm : n%(d+1)=0 := by
      have eq := congrArg Fin.val (hj.symm.trans hi)
      simpa [phase] using eq
    exact ⟨n/(d+1),by have h := Nat.mod_add_div n (d+1); omega,s,haccept,hreach⟩
  · rintro ⟨j,rfl,s,ha,hr⟩
    refine ⟨(phase d 0,s),⟨rfl,ha⟩,?_,?_⟩
    · apply Fin.ext; simp [phase]
    · simpa using hr
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.UnaryBitTables
section
namespace BackreferenceMatching.Repetition
open Automata
structure UnaryBits.Correct {S : Type} (U : UnaryBits S) (A : NFA Unit S) : Prop where
  initial : ∀ s, U.start s=true ↔ s∈A.start
  final : ∀ s, U.accept s=true ↔ s∈A.accept
  move : ∀ s t, U.edge s t=true ↔ t∈A.step s ()
  firstStep : ∀ t, U.first t=true ↔ t∈A.stepSet A.start ()
  nullable : U.empty=true ↔ []∈A.accepts
namespace UnaryBits
variable {S T : Type}
private theorem empty_spec (A : NFA Unit S) : []∈A.accepts ↔ ∃ s∈A.start, s∈A.accept := by
  change (∃ s∈A.accept, s∈A.evalFrom A.start []) ↔ _
  simp only [NFA.evalFrom_nil]
  exact exists_congr (fun _ => and_comm)
theorem append_correct {U : UnaryBits S} {V : UnaryBits T} {A : NFA Unit S} {B : NFA Unit T}
    (a : U.Correct A) (b : V.Correct B) : (U.append V).Correct (appendNFA A B) := by
  constructor
  · intro s; cases s with
    | inl x => exact a.initial x
    | inr y => change false=true ↔ False; simp
  · intro s; cases s with
    | inl x => change (U.accept x && V.empty)=true ↔ x∈A.accept ∧ []∈B.accepts; simp [a.final,b.nullable]
    | inr y => exact b.final y
  · intro s t
    cases s with
    | inl u =>
      cases t with
      | inl v => exact a.move u v
      | inr v => change (U.accept u && V.first v)=true ↔ u∈A.accept ∧ v∈B.stepSet B.start (); simp [a.final,b.firstStep]
    | inr u =>
      cases t with
      | inl v => change false=true ↔ False; simp
      | inr v => exact b.move u v
  · intro t
    cases t with
    | inl x =>
      rw [NFA.mem_stepSet]
      change U.first x=true ↔ _
      rw [a.firstStep,NFA.mem_stepSet]
      constructor
      · rintro ⟨v,initial,edge⟩; exact ⟨.inl v,initial,edge⟩
      · rintro ⟨v,initial,edge⟩; cases v with
        | inl v => exact ⟨v,initial,edge⟩
        | inr v => exact False.elim initial
    | inr y =>
      rw [NFA.mem_stepSet]
      change (U.empty && V.first y)=true ↔ _
      rw [Bool.and_eq_true,a.nullable,empty_spec,b.firstStep]
      constructor
      · rintro ⟨⟨v,initial,final⟩,edge⟩; exact ⟨.inl v,initial,final,edge⟩
      · rintro ⟨v,initial,edge⟩; cases v with
        | inl v => exact ⟨⟨v,initial,edge.1⟩,edge.2⟩
        | inr v => exact False.elim initial
  · change (U.empty && V.empty)=true ↔ _
    rw [Bool.and_eq_true,a.nullable,b.nullable,appendNFA_accepts]
    constructor
    · rintro ⟨u,v⟩; exact ⟨[],[],by simp,u,v⟩
    · rintro ⟨x,y,eq,l,r⟩
      have ends : x=[] ∧ y=[] := List.append_eq_nil_iff.mp eq.symm
      exact ⟨ends.1 ▸ l,ends.2 ▸ r⟩
theorem stretch_correct [DecidableEq S] {A : NFA Unit S} {U : UnaryBits S} (a : U.Correct A) (d : ℕ) :
    (U.stretch d).Correct (dilate A d) := by
  constructor
  · intro s; simp [stretch,dilate,slice,a.initial]
  · intro s; simp [stretch,dilate,slice,a.final]
  · intro s t; by_cases last : s.1.val=d <;> simp [stretch,dilate,slice,last,a.move]
  · intro t
    change _ ↔ t∈(dilate A d).stepSet (slice d 0 A.start) ()
    rw [dilate_step]
    by_cases wrap : d=0 <;> simp [stretch,slice,wrap,eq_comm (a := 0),a.firstStep,a.initial]
  · change U.empty=true ↔ _
    rw [a.nullable,empty_spec,empty_spec]
    constructor
    · rintro ⟨s,hs,ha⟩; exact ⟨(phase d 0,s),⟨rfl,hs⟩,rfl,ha⟩
    · rintro ⟨s,hs,ha⟩; exact ⟨s.2,hs.2,ha.2⟩
end UnaryBits
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.BlockBitTables
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
theorem block_bits_correct (r : Reg q) (pre root post : Word q) (P R T : BitMatrix (positions r).length)
    (p : MatrixReads r P pre) (m : MatrixReads r R root) (t : MatrixReads r T post) :
    (blockBits r P R T).Correct (blockNFA (positionNFA r) pre root post) := by
  let U := blockBits r P R T
  let A := blockNFA (positionNFA r) pre root post
  have start (i : Position r) : U.start i=true ↔ i∈A.start := p _ i
  have stop (i : Position r) : U.accept i=true ↔ i∈A.accept := by
    change _ ↔ ∃ j∈(positionNFA r).accept, j∈(positionNFA r).evalFrom {i} post
    simp only [U,blockBits,Vector.getElem_ofFn,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
    exact exists_congr fun j => (and_congr (t i j) Iff.rfl).trans and_comm
  have move (i j : Position r) : U.edge i j=true ↔ j∈A.step i () := m i j
  refine ⟨start,stop,move,?_,?_⟩
  · intro j
    rw [NFA.mem_stepSet]
    simp only [blockBits,Vector.getElem_ofFn,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
    exact exists_congr (fun i => and_congr (start i) (move i j))
  · change _ ↔ ∃ j∈A.accept, j∈A.evalFrom A.start []
    rw [NFA.evalFrom_nil]
    change (List.finRange _).any (fun i => U.start i && U.accept i)=true ↔ _
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
    exact exists_congr (fun i => (and_congr (start i) (stop i)).trans and_comm)
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.MatrixRangeIndex
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
namespace MatrixRangeIndex
theorem identity_reads (r : Reg q) : MatrixReads r 1 [] := by
  intro i j
  change (BitMatrix.identity _).bit i j=true ↔ _
  simp [BitMatrix.identity,eq_comm]
theorem accepts_iff (r : Reg q) (P : BitMatrix (positions r).length) (v : Word q) (h : MatrixReads r P v) :
    accepts r P=true ↔ v∈r.matches' := by
  rw [←positionNFA_correct]
  change (List.finRange _).any _=true ↔ ∃ j∈(positionNFA r).accept,j∈(positionNFA r).evalFrom {(startPosition r)} v
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
  exact exists_congr (fun j => (and_congr (h _ j) Iff.rfl).trans and_comm)
theorem empty_iff (x y z : Reg q) (w : Word q) (X : MatrixRangeIndex x w) (Z : MatrixRangeIndex z w) :
    emptyRepeat x y z w X Z=true ↔ []∈y.matches' ∧ ∃ a c, a∈x.matches' ∧ c∈z.matches' ∧ w=a++c := by
  have eps : y.matchEpsilon=true ↔ []∈y.matches' := y.rmatch_iff_matches' []
  simp only [emptyRepeat,Bool.and_eq_true,eps,List.any_eq_true,List.mem_range]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨i,_,a,c⟩
    refine ⟨w.take i,w.drop i,by simpa using (accepts_iff _ _ _ (X.valid 0 i)).mp a,?_,(List.take_append_drop i w).symm⟩
    simpa only [List.take_of_length_le (show (w.drop i).length ≤ w.length by simp)] using (accepts_iff _ _ _ (Z.valid i w.length)).mp c
  · rintro ⟨a,c,left,right,rfl⟩
    refine ⟨a.length,by simp, (accepts_iff _ _ _ (X.valid 0 a.length)).mpr (by simpa using left),?_⟩
    apply (accepts_iff _ _ _ (Z.valid a.length (a++c).length)).mpr
    simpa [List.take_of_length_le (show c.length ≤ a.length+c.length by omega)] using right
end MatrixRangeIndex
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.MaximalLocalPowers
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
theorem copies_mul (a j : ℕ) (u : List α) : copies a (copies j u) = copies (a*j) u := by
  induction a with
  | zero => simp
  | succ a ih => rw [copies_succ,ih,Nat.succ_mul,Nat.add_comm,copies_add]
theorem primitive_root (u : List α) (h : u≠[]) :
    ∃ θ j, Primitive θ ∧ 0 < j ∧ u=copies j θ := by
  classical
  by_cases hp : ∃ (v : List α) (r : ℕ), 2 ≤ r ∧ u=copies r v
  · obtain ⟨v,r,hr,he⟩ := hp
    have hu : 0 < u.length := List.length_pos_iff.mpr h
    have hl : u.length = r*v.length := by rw [he,copies_length]
    have vv : 0 < v.length := by
      by_contra! hn
      have hz : v.length=0 := by omega
      rw [hz,Nat.mul_zero] at hl
      omega
    have hv := List.length_pos_iff.mp vv
    have hlt : v.length < u.length := by nlinarith [Nat.mul_le_mul_right v.length hr]
    obtain ⟨θ,j,hθ,hj,eq⟩ := primitive_root v hv
    exact ⟨θ,r*j,hθ,Nat.mul_pos (by omega) hj,by rw [he,eq,copies_mul]⟩
  · exact ⟨u,1,⟨h,hp⟩,by decide,(copies_one u).symm⟩
termination_by u.length
private theorem peel_left (θ u : List α) (hθ : θ≠[]) :
    ∃ a i, u=a++copies i θ ∧ ¬ ∃ b, a=b++θ := by
  classical
  by_cases h : ∃ v, u=v++θ
  · obtain ⟨v,he⟩ := h
    have hlt : v.length < u.length := by rw [he,List.length_append]; have := List.length_pos_iff.mpr hθ; omega
    obtain ⟨a,i,hi,hn⟩ := peel_left θ v hθ
    exact ⟨a,i+1,by rw [he,hi,copies_add,copies_one,List.append_assoc],hn⟩
  · exact ⟨u,0,by simp,h⟩
termination_by u.length
private theorem peel_right (θ u : List α) (hθ : θ≠[]) :
    ∃ a i, u=copies i θ++a ∧ ¬ ∃ b, a=θ++b := by
  classical
  by_cases h : ∃ v, u=θ++v
  · obtain ⟨v,he⟩ := h
    have hlt : v.length < u.length := by rw [he,List.length_append]; have := List.length_pos_iff.mpr hθ; omega
    obtain ⟨a,i,hi,hn⟩ := peel_right θ v hθ
    exact ⟨a,i+1,by rw [he,hi,copies_succ,List.append_assoc],hn⟩
  · exact ⟨u,0,by simp,h⟩
termination_by u.length
/-- A maximal local power, including its alignment within the text. Maximality
is measured by adding one more full copy at either end. -/
structure LocalPower (w : List α) where
  leftPart : List α
  root : List α
  rightPart : List α
  exponent : ℕ
  primitive : Primitive root
  atLeastTwo : 2 ≤ exponent
  decomposition : w = leftPart ++ copies exponent root ++ rightPart
  leftMax : ¬ ∃ p, leftPart=p++root
  rightMax : ¬ ∃ s, rightPart=root++s
/-- A nonempty repeated match sits on a maximal primitive local power. The
empty match is possible exactly when the expression for the repeated block
accepts the empty word and the other two expressions split the text. -/
theorem maximal_power_iff {q : ℕ} (x y z : Reg q) (w : Word q) (r : ℕ) (hr : 2 ≤ r) :
    RepeatedBlock x y z r w ↔
      ([] ∈ y.matches' ∧ ∃ a c, a ∈ x.matches' ∧ c ∈ z.matches' ∧ w=a++c) ∨
      ∃ (P : LocalPower w) (i j k : ℕ), 0 < j ∧ i+r*j+k=P.exponent ∧
        P.leftPart++copies i P.root ∈ x.matches' ∧
        copies j P.root ∈ y.matches' ∧ copies k P.root++P.rightPart ∈ z.matches' := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hw⟩
    change w=a++copies r b++c at hw
    by_cases he : b=[]
    · subst b
      have hn : copies r ([] : Word q) = [] := List.length_eq_zero_iff.mp (by simp)
      exact Or.inl ⟨hb,a,c,ha,hc,by simpa [hn] using hw⟩
    · obtain ⟨θ,j,hθ,hj,rfl⟩ := primitive_root b he
      obtain ⟨p,i,ha',hp⟩ := peel_left θ a hθ.1
      obtain ⟨s,k,hc',hs⟩ := peel_right θ c hθ.1
      let e := i+r*j+k
      have he₂ : 2 ≤ e := by have := Nat.mul_le_mul_left r hj; dsimp [e]; omega
      have split : w=p++copies e θ++s := by
        simpa [e,ha',hc',copies_mul,copies_add,List.append_assoc] using hw
      let P : LocalPower w := ⟨p,θ,s,e,hθ,he₂,split,hp,hs⟩
      exact Or.inr ⟨P,i,j,k,hj,rfl,ha' ▸ ha,hb,hc' ▸ hc⟩
  · rintro (⟨hy,a,c,ha,hc,hw⟩|⟨P,i,j,k,_,he,ha,hb,hc⟩)
    · refine ⟨a,[],c,ha,hy,hc,?_⟩
      change w = a++copies r []++c
      have hn : copies r ([] : Word q) = [] := List.length_eq_zero_iff.mp (by simp)
      simpa [hn] using hw
    · refine ⟨P.leftPart++copies i P.root,copies j P.root,copies k P.root++P.rightPart,ha,hb,hc,?_⟩
      change w=(P.leftPart++copies i P.root)++copies r (copies j P.root)++(copies k P.root++P.rightPart)
      simpa [←he,copies_mul,copies_add,List.append_assoc] using P.decomposition
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.LocalPowerMatcher
section
namespace BackreferenceMatching.Repetition
open Automata
private theorem unary_length (w : List Unit) : w=List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x; simpa [List.replicate_succ] using congrArg (List.cons ()) ih
private theorem append_unary {S T : Type} (A : NFA Unit S) (B : NFA Unit T) (n : ℕ) :
    List.replicate n () ∈ (appendNFA A B).accepts ↔
      ∃ i j, n=i+j ∧ List.replicate i () ∈ A.accepts ∧ List.replicate j () ∈ B.accepts := by
  rw [appendNFA_accepts]
  constructor
  · rintro ⟨u,v,he,hu,hv⟩
    exact ⟨u.length,v.length,by simpa using congrArg List.length he,
      unary_length u ▸ hu,unary_length v ▸ hv⟩
  · rintro ⟨i,j,rfl,hi,hj⟩
    exact ⟨_,_,List.replicate_add ..,hi,hj⟩
variable {q : ℕ}
/-- Read the exponent of one maximal local power in unary. The middle
automaton consumes one copy of the primitive root per d+1 input steps. -/
def localNFA (x y z : Reg q) (d : ℕ) (pre root post : Word q) :
    NFA Unit (LocalState x y z d) :=
  appendNFA (blockNFA (positionNFA x) pre root [])
    (appendNFA (dilate (blockNFA (positionNFA y) [] root []) d)
      (blockNFA (positionNFA z) [] root post))
theorem local_accepts (x y z : Reg q) (d n : ℕ) (pre root post : Word q) :
    List.replicate n () ∈ (localNFA x y z d pre root post).accepts ↔
      ∃ i j k, i+(d+1)*j+k=n ∧ pre++copies i root ∈ x.matches' ∧
        copies j root ∈ y.matches' ∧ copies k root++post ∈ z.matches' := by
  simp only [localNFA,append_unary,dilate_accepts,block_accepts,List.nil_append,List.append_nil,positionNFA_correct]
  constructor
  · rintro ⟨i,t,he,hx,r,k,he',⟨j,hr,hy⟩,hz⟩
    exact ⟨i,j,k,by omega,hx,hy,hz⟩
  · rintro ⟨i,j,k,he,hx,hy,hz⟩
    exact ⟨i,(d+1)*j+k,by omega,hx,(d+1)*j,k,rfl,⟨j,rfl,hy⟩,hz⟩
/-- The complete local-power test includes the match whose repeated word is
empty. All other successful matches use one of the maximal alignments. -/
theorem repeated_iff_local (x y z : Reg q) (d : ℕ) (hd : 1 ≤ d) (w : Word q) :
    RepeatedBlock x y z (d+1) w ↔
      ([] ∈ y.matches' ∧ ∃ a c, a ∈ x.matches' ∧ c ∈ z.matches' ∧ w=a++c) ∨
      ∃ P : LocalPower w, List.replicate P.exponent () ∈
        (localNFA x y z d P.leftPart P.root P.rightPart).accepts := by
  constructor
  · intro h
    rcases (maximal_power_iff x y z w _ (by omega)).mp h with h|⟨P,i,j,k,_,he,hx,hy,hz⟩
    · exact Or.inl h
    · exact Or.inr ⟨P,(local_accepts ..).mpr ⟨i,j,k,he,hx,hy,hz⟩⟩
  · rintro (empty|⟨P,accept⟩)
    · exact (maximal_power_iff x y z w _ (by omega)).mpr (Or.inl empty)
    · obtain ⟨i,j,k,he,hx,hy,hz⟩ := (local_accepts ..).mp accept
      refine ⟨P.leftPart++copies i P.root,copies j P.root,copies k P.root++P.rightPart,hx,hy,hz,?_⟩
      change w = (P.leftPart++copies i P.root)++copies (d+1) (copies j P.root)++(copies k P.root++P.rightPart)
      simpa only [←he,copies_mul,copies_add,List.append_assoc] using P.decomposition
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.LocalPowerTransitions
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
/-- Each state can transition only into one particular middle phase. The
list of possible successors is therefore independent of the repetition
exponent, including transitions across either concatenation boundary. -/
theorem step_one_phase (x y z : Reg q) (d : ℕ) (pre root post : Word q)
    (s t : LocalState x y z d) (ht : t∈(localNFA x y z d pre root post).step s ()) :
    ∃ u : PhaseFree x y z, enterPhase d (nextPhase s) u=t := by
  cases t with
  | inl a => exact ⟨.inl a,rfl⟩
  | inr t =>
    cases t with
    | inr c => exact ⟨.inr (.inr c),rfl⟩
    | inl t =>
      obtain ⟨p,b⟩ := t
      refine ⟨.inr (.inl b),?_⟩
      have eq : p=phase d (nextPhase s) := by
        cases s with
        | inl a =>
          let X := blockNFA (positionNFA x) pre root []
          let Y := dilate (blockNFA (positionNFA y) [] root []) d
          let Z := blockNFA (positionNFA z) [] root post
          change a∈X.accept ∧ Sum.inl (p,b)∈(appendNFA Y Z).stepSet (appendNFA Y Z).start () at ht
          obtain ⟨before,hb,edge⟩ := NFA.mem_stepSet.mp ht.2
          cases before with
          | inr c => exact False.elim hb
          | inl st =>
            obtain ⟨p',b'⟩ := st
            change p'=phase d 0 ∧ _ at hb
            change p=phase d (p'.val+1) ∧ _ at edge
            simpa [nextPhase,hb.1,phase] using edge.1
        | inr s =>
          cases s with
          | inr c => exact False.elim ht
          | inl pair => exact ht.1
      cases eq
      rfl
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.SparseUnaryScan
section
namespace BackreferenceMatching.Repetition
namespace SparseUnary
variable {S : Type} {n k : ℕ}
theorem mark_spec (next : Vector Bool n) (choices : List (Fin n × Bool)) (j : Fin n) :
    (mark next choices)[j.val]=true ↔ next[j.val]=true ∨ (j,true)∈choices := by
  induction choices generalizing next with
  | nil => simp [mark]
  | cons v vs ih =>
    obtain ⟨i,b⟩ := v
    change (mark (if b then next.set i.val true else next) vs)[j.val]=true ↔ _
    rw [ih]
    cases b with
    | false => simp
    | true =>
      by_cases eq : i=j
      · subst j; simp
      · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
        simp [Vector.getElem_set,ne,eq,Ne.symm eq,Ne.symm ne]
private theorem fold_marks {X : Type} (f : X → List (Fin n × Bool)) (sources : List X) (next : Vector Bool n) (j : Fin n) :
    (sources.foldl (fun a i => mark a (f i)) next)[j.val]=true ↔
      next[j.val]=true ∨ ∃ i∈sources, (j,true)∈f i := by
  induction sources generalizing next with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih,mark_spec]
    simp only [List.mem_cons]
    grind
theorem scan_spec (active : Vector Bool n) (dest : Fin n → Fin k → Fin n) (edge : Fin n → Fin n → Bool)
    (cover : ∀ i j, edge i j=true → ∃ a, dest i a=j) (j : Fin n) :
    (scan active dest edge)[j.val]=true ↔ ∃ i, active[i.val]=true ∧ edge i j=true := by
  rw [scan,fold_marks]
  simp only [Vector.getElem_replicate,Bool.false_eq_true,false_or,List.mem_finRange,true_and]
  apply exists_congr; intro i
  by_cases on : active[i.val]=true
  · simp only [choices,on,if_true,List.mem_map,List.mem_finRange,true_and,Prod.mk.injEq]
    exact ⟨fun ⟨a,eq,edge⟩ => eq ▸ edge,fun hit => by obtain ⟨a,same⟩ := cover i j hit; exact ⟨a,same,by simpa [same] using hit⟩⟩
  · simp [choices,on]
theorem eval_spec {A : NFA Unit S} {U : UnaryBits S} (ok : U.Correct A) (E : S ≃ Fin n)
    (dest : Fin n → Fin k → Fin n) (cover : ∀ i j, U.edge (E.symm i) (E.symm j)=true → ∃ a, dest i a=j)
    (iters : ℕ) : evaluate U E dest iters=true ↔ List.replicate iters ()∈A.accepts := by
  let start := Vector.ofFn fun i => U.start (E.symm i)
  let edge := fun i j => U.edge (E.symm i) (E.symm j)
  have good (d : ℕ) (j : Fin n) : ((fun v => scan v dest edge)^[d] start)[j.val]=true ↔
      E.symm j∈A.eval (List.replicate d ()) := by
    induction d generalizing j with
    | zero => simpa [start,NFA.eval] using ok.initial (E.symm j)
    | succ d ih =>
      rw [Function.iterate_succ_apply',scan_spec _ _ _ cover]
      have seq : List.replicate (d+1) ()=List.replicate d ()++[()] := List.replicate_add ..
      rw [seq,NFA.eval,NFA.evalFrom_append,NFA.evalFrom_singleton,NFA.mem_stepSet]
      constructor
      · rintro ⟨i,live,arc⟩; exact ⟨E.symm i,(ih i).mp live,(ok.move ..).mp arc⟩
      · rintro ⟨s,live,arc⟩
        refine ⟨E s,(ih _).mpr (by simpa [NFA.eval] using live),(ok.move ..).mpr (by simpa using arc)⟩
  change (List.finRange n).any _=true ↔ ∃ j∈A.accept, j∈A.eval _
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨i,live,accept⟩; exact ⟨E.symm i,(ok.final _).mp accept,(good _ i).mp live⟩
  · rintro ⟨j,accept,live⟩; exact ⟨E j,(good _ _).mpr (by simpa using live),(ok.final _).mpr (by simpa using accept)⟩
end SparseUnary
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodGrid
section
namespace BackreferenceMatching.Repetition
theorem grid_after {i p : ℕ} (hp : 0 < p) :
    p∣gridAfter i p ∧ i ≤ gridAfter i p ∧ gridAfter i p < i+p := by
  have mod := Nat.mod_add_div i p
  have rem := Nat.mod_lt i hp
  by_cases hdiv : i%p=0
  · simp only [gridAfter,hdiv,if_pos]
    refine ⟨dvd_mul_left ..,?_,?_⟩ <;> rw [Nat.mul_comm] <;> omega
  · simp only [gridAfter,hdiv,if_false]
    refine ⟨dvd_mul_left ..,?_,?_⟩ <;> rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (i/p) p] <;> omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodBands
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
theorem extents_exist (w : List α) (p b : ℕ) : ∃ l r, LeftExtent w p b l ∧ RightExtent w p b r := by
  classical
  have L : ∃ t, t=b ∨ ¬Agrees w p (b-t-1) := ⟨b,Or.inl rfl⟩
  have R : ∃ t, ¬Agrees w p (b+t) := ⟨w.length,fun h => by have := h.1; omega⟩
  let l := Nat.find L
  let r := Nat.find R
  have lb : l ≤ b := Nat.find_min' L (Or.inl rfl)
  refine ⟨l,r,⟨lb,?_,Nat.find_spec L⟩,?_,Nat.find_spec R⟩
  · intro i low high
    have t : b-i-1 < l := by omega
    exact Classical.byContradiction fun bad => Nat.find_min L t (Or.inr (by simpa only [show b-(b-i-1)-1=i by omega] using bad))
  · intro i low high
    have t : i-b < r := by omega
    exact Classical.byContradiction fun bad => Nat.find_min R t (by simpa only [show b+(i-b)=i by omega] using bad)
def bandAt {w : List α} {p b l r : ℕ} (left : LeftExtent w p b l) (right : RightExtent w p b r) :
    AgreementBand w p where
  lo := b-l
  hi := b+r
  order := by omega
  agrees := fun i hlo hhi => by
    by_cases h : i < b
    · exact left.2.1 i hlo h
    · exact right.1 i (by omega) hhi
  leftStop := left.2.2.imp (fun e => by omega) id
  rightStop := right.2
theorem AgreementBand.contains {w : List α} {p : ℕ} (B : AgreementBand w p) {i j b : ℕ}
    (inside : B.lo ≤ b ∧ b < B.hi) (atp : i ≤ b ∧ b < j) (ok : ∀ x, i ≤ x → x < j → Agrees w p x) :
    B.lo ≤ i ∧ j ≤ B.hi := by
  constructor
  · by_contra! bad
    rcases B.leftStop with hz|stop
    · omega
    · exact stop (ok _ (by omega) (by omega))
  · by_contra! bad
    exact B.rightStop (ok _ (by omega) bad)
theorem AgreementBand.unique {w : List α} {p : ℕ} (A B : AgreementBand w p) {b : ℕ}
    (ha : A.lo ≤ b ∧ b < A.hi) (hb : B.lo ≤ b ∧ b < B.hi) : A.lo=B.lo ∧ A.hi=B.hi := by
  have h := A.contains ha hb B.agrees
  have j := B.contains hb ha A.agrees
  omega
/-- Every run of at least p comparisons is seen at one canonical grid point.
The same two extension queries at that point recover its exact boundaries. -/
theorem canonical_probe {w : List α} {p i j : ℕ} (hp : 0 < p) (size : i+p ≤ j)
    (ok : ∀ x, i ≤ x → x < j → Agrees w p x) :
    ∃ (A : AgreementBand w p) (b : ℕ), p∣b ∧ A.lo ≤ i ∧ j ≤ A.hi ∧
      b=gridAfter A.lo p ∧ A.lo ≤ b ∧ b < A.hi ∧
      ∀ l r (hl : LeftExtent w p b l) (hr : RightExtent w p b r),
        (bandAt hl hr).lo=A.lo ∧ (bandAt hl hr).hi=A.hi := by
  obtain ⟨l,r,hl,hr⟩ := extents_exist w p i
  let A := bandAt hl hr
  have a : A.lo ≤ i := by change i-l ≤ i; omega
  have t := ok i (by omega) (by omega)
  have pos : 0 < r := by
    by_contra! h
    have fail := hr.2
    apply fail; rwa [show i+r=i by omega]
  have ai : A.lo ≤ i ∧ i < A.hi := ⟨a,by change i < i+r; omega⟩
  obtain ⟨low,high⟩ := A.contains ai (show i ≤ i ∧ i < j by omega) ok
  obtain ⟨div,start,last⟩ := grid_after (i := A.lo) hp
  let b := gridAfter A.lo p
  have inBand : A.lo ≤ b ∧ b < A.hi := ⟨start,by change gridAfter A.lo p < _ ; omega⟩
  refine ⟨A,b,div,low,high,rfl,inBand.1,inBand.2,?_⟩
  intro u v left right
  have seen := A.agrees b inBand.1 inBand.2
  have rv : 0 < v := by by_contra! z; have stop := right.2; exact stop (by rwa [show b+v=b by omega])
  apply AgreementBand.unique (bandAt left right) A (b := b) _ inBand
  change b-u ≤ b ∧ b < b+v
  omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodBandPowers
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
namespace LocalPower
theorem word_bounds {w : List α} (P : LocalPower w) :
    P.leftPart.length+P.exponent*P.root.length+P.rightPart.length=w.length := by
  have e := congrArg List.length P.decomposition
  simpa only [List.length_append,copies_length] using e.symm
theorem middle_slice {w : List α} (P : LocalPower w) (i j : ℕ) (fits : i+j ≤ P.exponent) :
    BackreferenceMatching.SubstringIndex.slice w (P.leftPart.length+i*P.root.length) (j*P.root.length)=copies j P.root := by
  let k := P.exponent-(i+j)
  have eq : P.exponent=i+(j+k) := by dsimp [k]; omega
  have whole : w=(P.leftPart++copies i P.root)++(copies j P.root++(copies k P.root++P.rightPart)) := by
    simpa only [eq,copies_add,List.append_assoc] using P.decomposition
  refine (congrArg (fun text => BackreferenceMatching.SubstringIndex.slice text (P.leftPart.length+i*P.root.length) (j*P.root.length)) whole).trans ?_
  rw [BackreferenceMatching.SubstringIndex.slice,←copies_length i P.root,←List.length_append,List.drop_left,←copies_length j P.root,List.take_left]
theorem periodic_chars {w : List α} (P : LocalPower w) :
    let a := P.leftPart.length
    let p := P.root.length
    ∀ x, a ≤ x → x < a+(P.exponent-1)*p → Agrees w p x := by
  intro a p
  have ex := P.atLeastTwo
  let j := P.exponent-1
  have total : P.exponent=j+1 := by dsimp [j]; omega
  have fit := P.word_bounds
  rw [total,Nat.succ_mul] at fit
  apply (shift_slices w a (j*p) p (by change a+j*p+p ≤ w.length; dsimp [a,p]; omega)).mp
  have left := P.middle_slice 0 j (by omega)
  have right := P.middle_slice 1 j (by omega)
  simpa only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] using left.trans (by simpa only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] using right.symm)
theorem root_at {w : List α} (P : LocalPower w) (i : ℕ) (hi : i < P.exponent) :
    BackreferenceMatching.SubstringIndex.slice w (P.leftPart.length+i*P.root.length) P.root.length=P.root := by
  simpa only [Nat.one_mul,copies_one] using P.middle_slice i 1 (by omega)
theorem aligned_window {w : List α} (P : LocalPower w) (A : AgreementBand w P.root.length)
    (start : A.lo ≤ P.leftPart.length) (finish : P.leftPart.length+(P.exponent-1)*P.root.length ≤ A.hi) :
    P.leftPart.length < A.lo+P.root.length ∧ A.hi < P.leftPart.length+P.exponent*P.root.length := by
  let a := P.leftPart.length
  let p := P.root.length
  let j := P.exponent-1
  have pp : 0 < p := List.length_pos_iff.mpr P.primitive.1
  have ex := P.atLeastTwo
  have ej : P.exponent=j+1 := by dsimp [j]; omega
  have ep : P.exponent*p=j*p+p := by rw [ej,Nat.succ_mul]
  have fit : a+P.exponent*p+P.rightPart.length=w.length := P.word_bounds
  have jp : p ≤ j*p := by
    have jj : 1 ≤ j := by dsimp [j]; omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p jj
  change A.lo ≤ a at start
  change a+j*p ≤ A.hi at finish
  change a < A.lo+p ∧ A.hi < a+P.exponent*p
  constructor
  · by_contra! neg
    have pa : p ≤ a := by omega
    have eq := (shift_slices w (a-p) p p (by omega)).mpr
      (fun x h₁ h₂ => A.agrees x (by omega) (by omega))
    rw [show a-p+p=a by omega] at eq
    have root : BackreferenceMatching.SubstringIndex.slice w a p=P.root := by simpa only [Nat.zero_mul,Nat.add_zero] using P.root_at 0 (by omega)
    have cut : w.take a=P.leftPart := by
      refine (congrArg (List.take a) P.decomposition).trans ?_
      simp [a,List.append_assoc]
    have head : BackreferenceMatching.SubstringIndex.slice w (a-p) p=P.root := eq.trans root
    apply P.leftMax
    refine ⟨w.take (a-p),?_⟩
    rw [←cut,←head,BackreferenceMatching.SubstringIndex.slice,←List.take_add,show a-p+p=a by omega]
  · by_contra! neg
    have off : a+j*p+p ≤ A.hi := by omega
    have last := A.agrees (a+j*p+p-1) (by omega) (by omega)
    have bound := last.1
    change a+j*p+p-1+p < w.length at bound
    have eq := (shift_slices w (a+j*p) p p (by omega)).mpr
      (fun x h₁ h₂ => A.agrees x (by omega) (by omega))
    have root : BackreferenceMatching.SubstringIndex.slice w (a+j*p) p=P.root := P.root_at j (by omega)
    have suffix : w.drop (a+P.exponent*p)=P.rightPart := by
      refine (congrArg (List.drop (a+P.exponent*p)) P.decomposition).trans ?_
      change (P.leftPart++copies P.exponent P.root++P.rightPart).drop
        (P.leftPart.length+P.exponent*P.root.length)=P.rightPart
      rw [←copies_length,←List.length_append,List.drop_left]
    have rightPos : a+j*p+p=a+P.exponent*p := by omega
    rw [rightPos,root,BackreferenceMatching.SubstringIndex.slice,suffix] at eq
    exact P.rightMax ⟨P.rightPart.drop p,by rw [eq,List.take_append_drop]⟩
end LocalPower
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodEnumeration
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
def bandExponent {w : List α} {p : ℕ} (A : AgreementBand w p) (i : ℕ) := (A.hi-i)/p+1
theorem exponent_eq {i j p e : ℕ} (hp : 0 < p) (he : 0 < e)
    (lo : i+(e-1)*p ≤ j) (hi : j < i+e*p) : (j-i)/p+1=e := by
  have first : e-1 ≤ (j-i)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have last : (j-i)/p < e := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  omega
/-- The generated start offsets, the root length, and the computed exponent
recover every maximal aligned power, including ones touching the text ends. -/
theorem LocalPower.generated {w : List α} (P : LocalPower w) :
    let p := P.root.length
    let i := P.leftPart.length
    ∃ (A : AgreementBand w p) (b : ℕ), p∣b ∧ b=gridAfter A.lo p ∧ b < A.hi ∧
      A.lo ≤ i ∧ i < A.lo+p ∧ i+p ≤ A.hi ∧ bandExponent A i=P.exponent ∧ BackreferenceMatching.SubstringIndex.slice w i p=P.root := by
  intro p i
  have hp : 0 < p := List.length_pos_iff.mpr P.primitive.1
  have he := P.atLeastTwo
  have lp : p ≤ (P.exponent-1)*p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ P.exponent-1 by omega)
  obtain ⟨A,b,hb,low,high,canonical,_,inside,_⟩ := canonical_probe (i := i) (j := i+(P.exponent-1)*p) hp
    (by omega) P.periodic_chars
  obtain ⟨left,right⟩ := P.aligned_window A low high
  exact ⟨A,b,hb,canonical,inside,low,left,by omega,exponent_eq hp (by omega) high right,
    by simpa only [Nat.zero_mul,Nat.add_zero] using P.root_at 0 (by omega)⟩
theorem band_power {w : List α} {p i : ℕ} (A : AgreementBand w p) (hp : 0 < p)
    (low : A.lo ≤ i) (left : i < A.lo+p) (square : i+p ≤ A.hi) (prim : Primitive (BackreferenceMatching.SubstringIndex.slice w i p)) :
    ∃ P : LocalPower w, P.leftPart=w.take i ∧ P.root=BackreferenceMatching.SubstringIndex.slice w i p ∧
      P.exponent=bandExponent A i ∧ P.rightPart=w.drop (i+P.exponent*p) := by
  let d := (A.hi-i)/p
  let root := BackreferenceMatching.SubstringIndex.slice w i p
  have prod : d*p ≤ A.hi-i := Nat.div_mul_le_self .. 
  have maxProd : A.hi-i < (d+1)*p := by
    have m := Nat.mod_add_div (A.hi-i) p
    have mr := Nat.mod_lt (A.hi-i) hp
    rw [Nat.mul_comm p] at m
    change A.hi-i < ((A.hi-i)/p+1)*p; rw [Nat.add_mul,Nat.one_mul]; omega
  have dp : 1 ≤ d := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hd : i+d*p ≤ A.hi := by omega
  have upper : A.hi < i+(d+1)*p := by omega
  have hiPos : 0 < A.hi := by omega
  have endCell := (A.agrees (A.hi-1) (by omega) (by omega)).1
  have bound : A.hi+p ≤ w.length := by omega
  have fits : i+(d+1)*p ≤ w.length := by rw [Nat.add_mul,Nat.one_mul]; omega
  have rl : root.length=p := by simp [root,BackreferenceMatching.SubstringIndex.slice]; omega
  have run := (shift_slices w i (d*p) p (by omega)).mpr (fun x a b => A.agrees x (by omega) (by omega))
  have power := take_power (s := w.drop i) d p (by simpa [BackreferenceMatching.SubstringIndex.slice,List.drop_drop] using run)
  change (w.drop i).take ((d+1)*p)=copies (d+1) root at power
  have eq : w=w.take i++copies (d+1) root++w.drop (i+(d+1)*p) := by
    rw [←power,←List.drop_drop,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have leftMax : ¬∃ u, w.take i=u++root := by
    rintro ⟨u,e⟩
    have len := congrArg List.length e
    simp only [List.length_take,List.length_append,rl,Nat.min_eq_left (by omega : i ≤ w.length)] at len
    have before : BackreferenceMatching.SubstringIndex.slice w (i-p) p=root := by
      have which := congrArg (List.drop (i-p)) e
      rw [show i-p=u.length by omega,List.drop_left] at which
      simpa only [BackreferenceMatching.SubstringIndex.slice,show i-p=u.length by omega,List.drop_take,show i-u.length=p by omega] using which
    have cells := (shift_slices w (i-p) p p (by omega)).mp (by rwa [show i-p+p=i by omega])
    rcases A.leftStop with zero|stop
    · omega
    · by_cases z : A.lo=0
      · omega
      · exact stop (cells (A.lo-1) (by omega) (by omega))
  have rightMax : ¬∃ v, w.drop (i+(d+1)*p)=root++v := by
    rintro ⟨v,e⟩
    have remain := congrArg List.length e
    simp only [List.length_drop,List.length_append,rl] at remain
    have endRoot : BackreferenceMatching.SubstringIndex.slice w (i+(d+1)*p) p=root := by rw [BackreferenceMatching.SubstringIndex.slice,e,←rl,List.take_left]
    have prev : BackreferenceMatching.SubstringIndex.slice w (i+d*p) p=root := by
      rw [eq,BackreferenceMatching.SubstringIndex.slice,show d*p=(copies d root).length by rw [copies_length,rl]]
      have l : (w.take i).length=i := by simp; omega
      rw [copies_add d 1 root,copies_one,
        show i+(copies d root).length=((w.take i)++copies d root).length by simp [l],
        ←List.append_assoc,List.append_assoc (w.take i++copies d root),List.drop_left,←rl,List.take_left]
    have add : i+d*p+p=i+(d+1)*p := by rw [Nat.add_mul,Nat.one_mul]; omega
    have cells := (shift_slices w (i+d*p) p p (by omega)).mp (by rw [add,prev,endRoot])
    exact A.rightStop (cells A.hi hd (by omega))
  exact ⟨⟨w.take i,root,w.drop (i+(d+1)*p),d+1,prim,by omega,eq,leftMax,rightMax⟩,rfl,rfl,rfl,rfl⟩
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.BandRotations
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
theorem Primitive.rotate {u : List α} (h : Primitive u) (k : ℕ) : Primitive (u.rotate k) := by
  have up := List.length_pos_iff.mpr h.1
  let z : Fin (u.rotate k).length := ⟨0,by simpa using up⟩
  apply (primitive_iff_unique_rotation z).mpr
  intro j eq
  have jl : j.val < u.length := by simpa using j.isLt
  let j' : Fin u.length := ⟨j.val,jl⟩
  let z' : Fin u.length := ⟨0,up⟩
  have same : (u.rotate j.val).rotate k=u.rotate k := by
    simpa only [List.rotate_rotate,Nat.add_comm j.val k,z,List.rotate_zero,Nat.add_zero] using eq
  have uq := h.rotation_injective (a₁ := j') (a₂ := z') (by simpa [j',z'] using (List.rotate_eq_rotate.mp same))
  have v : j'.val=z'.val := congrArg (fun i : Fin u.length => i.val) uq
  exact Fin.ext v
theorem primitive_rotate {u : List α} (k : ℕ) : Primitive (u.rotate k) ↔ Primitive u := by
  refine ⟨?_,fun h => h.rotate k⟩
  intro h
  have nz : u≠[] := fun e => h.1 (by simp [e])
  have pos := List.length_pos_iff.mpr nz
  let r := k%u.length
  have hr : r < u.length := Nat.mod_lt _ pos
  have same : u.rotate r=u.rotate k := List.rotate_mod .. 
  rw [←same] at h
  have p := h.rotate (u.length-r)
  simpa only [List.rotate_rotate,show r+(u.length-r)=u.length by omega,List.rotate_length] using p
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PowerProbes
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
def LocalPower.record {w : List α} (P : LocalPower w) : PowerRecord := ⟨P.leftPart.length,P.root.length,P.exponent⟩
theorem mem_alignments (lo hi p i : ℕ) (wide : lo+p ≤ hi) :
    i∈alignments lo hi p ↔ lo ≤ i ∧ i < lo+p ∧ i+p ≤ hi := by
  simp only [alignments,List.mem_map,List.mem_range,lt_min_iff]
  constructor
  · rintro ⟨a,⟨h,k⟩,rfl⟩; omega
  · rintro ⟨h,k,l⟩; exact ⟨i-lo,⟨by omega,by omega⟩,by omega⟩
private theorem band_space {w : List α} {p : ℕ} (A : AgreementBand w p) (hp : 0 < p) (wide : A.lo+p ≤ A.hi) :
    A.hi+p ≤ w.length := by
  have b := (A.agrees (A.hi-1) (by omega) (by omega)).1
  omega
theorem probe_sound {w : List α} (D : PowerIndex w) (p b : ℕ) (hp : 0 < p) (rec : PowerRecord)
    (h : rec∈probeRecords D p b) : ∃ P : LocalPower w, P.record=rec := by
  dsimp only [probeRecords] at h
  split at h
  · rename_i good
    obtain ⟨fit,_,wide,prim⟩ := good
    let A := bandAt (D.left_ok p b fit) (D.right_ok p b fit)
    change A.lo+p ≤ A.hi at wide
    change D.isPrimitive A.lo p=true at prim
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨low,left,square⟩ := (mem_alignments A.lo A.hi p i wide).mp mem
    have endOK := band_space A hp wide
    have first := (D.primitive_ok p A hp wide).mp prim
    have rot := band_rotations A hp wide (i-A.lo) (by omega)
    rw [show A.lo+(i-A.lo)=i by omega] at rot
    have here : Primitive (BackreferenceMatching.SubstringIndex.slice w i p) := by rw [rot]; exact first.rotate (i-A.lo)
    obtain ⟨P,loc,root,exp,_⟩ := band_power A hp low left square here
    refine ⟨P,?_⟩
    unfold LocalPower.record
    rw [loc,root,exp]
    have pos : (w.take i).length=i := by simp; omega
    have width : (BackreferenceMatching.SubstringIndex.slice w i p).length=p := by simp [BackreferenceMatching.SubstringIndex.slice]; omega
    rw [pos,width]; rfl
  · simp at h
theorem all_records {w : List α} (D : PowerIndex w) (rec : PowerRecord) :
    rec∈records D ↔ ∃ P : LocalPower w, P.record=rec := by
  constructor
  · intro h
    obtain ⟨u,_,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,hh⟩ := List.mem_flatMap.mp hit
    exact probe_sound D (u+1) _ (by omega) rec hh
  · rintro ⟨P,rfl⟩
    let i := P.leftPart.length
    let p := P.root.length
    have hp : 0 < p := List.length_pos_iff.mpr P.primitive.1
    obtain ⟨A,b,div,canon,inside,low,left,square,exp,root⟩ := P.generated
    have wide : A.lo+p ≤ A.hi := by omega
    have space := band_space A hp wide
    have fit : b+p ≤ w.length := by omega
    let E := bandAt (D.left_ok p b fit) (D.right_ok p b fit)
    have start := (grid_after (i := A.lo) hp).2.1
    have ab : A.lo ≤ b ∧ b < A.hi := ⟨by rwa [canon],inside⟩
    have nzd : 0 < D.right p b := by
      by_contra! z
      have fail := (D.right_ok p b fit).2
      exact fail (by simpa only [show b+D.right p b=b by omega] using A.agrees b ab.1 ab.2)
    have eb : E.lo ≤ b ∧ b < E.hi := by change b-D.left p b ≤ b ∧ b < b+D.right p b; omega
    obtain ⟨sameL,sameR⟩ := E.unique A eb ab
    have firstP : Primitive (BackreferenceMatching.SubstringIndex.slice w A.lo p) := by
      have rot := band_rotations A hp wide (i-A.lo) (by omega)
      rw [show A.lo+(i-A.lo)=i by omega,root] at rot
      exact (primitive_rotate (i-A.lo)).mp (rot ▸ P.primitive)
    have bool := (D.primitive_ok p A hp wide).mpr firstP
    have found : P.record∈probeRecords D p b := by
      change b-D.left p b=A.lo at sameL
      change b+D.right p b=A.hi at sameR
      have take : b+p ≤ w.length ∧ b=gridAfter A.lo p ∧ A.lo+p ≤ A.hi ∧ D.isPrimitive A.lo p=true := ⟨fit,canon,wide,bool⟩
      simp only [probeRecords,sameL,sameR,if_pos take]
      refine List.mem_map.mpr ⟨i,(mem_alignments A.lo A.hi p i wide).mpr ⟨low,left,square⟩,?_⟩
      exact congrArg (PowerRecord.mk i p) exp
    have m : b/p*p=b := Nat.div_mul_cancel div
    have count : b/p < w.length/p+1 := by have small := Nat.div_le_div_right (show b ≤ w.length by omega) (c := p); omega
    apply List.mem_flatMap.mpr
    refine ⟨p-1,List.mem_range.mpr (by omega),?_⟩
    simp only [show p-1+1=p by omega]
    exact List.mem_flatMap.mpr ⟨b/p,List.mem_range.mpr count,by rw [m]; exact found⟩
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.ConcretePowers
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (extend namedQuery)
variable {α : Type} [DecidableEq α]
theorem LocalPower.restore {w : List α} (P : LocalPower w) :
    w.take P.record.start=P.leftPart ∧ SubstringIndex.slice w P.record.start P.record.period=P.root ∧
    w.drop (P.record.start+P.record.exponent*P.record.period)=P.rightPart := by
  have left := congrArg (List.take P.leftPart.length) P.decomposition
  have right := congrArg (List.drop (P.leftPart.length+P.exponent*P.root.length)) P.decomposition
  refine ⟨by simpa [LocalPower.record,List.append_assoc] using left,?_,?_⟩
  · simpa only [LocalPower.record,Nat.zero_mul,Nat.add_zero] using P.root_at 0 (by have := P.atLeastTwo; omega)
  · change w.drop (P.leftPart.length+P.exponent*P.root.length)=P.rightPart
    exact right.trans (by rw [←copies_length,←List.length_append,List.drop_left])
theorem matching_by_records {q : ℕ} (x y z : Reg q) (d : ℕ) (hd : 1 ≤ d) (w : Word q) (D : PowerIndex w) :
    RepeatedBlock x y z (d+1) w ↔
      ([]∈y.matches' ∧ ∃ a c, a∈x.matches' ∧ c∈z.matches' ∧ w=a++c) ∨
      ∃ r∈records D, List.replicate r.exponent () ∈ (localNFA x y z d
        (w.take r.start) (SubstringIndex.slice w r.start r.period) (w.drop (r.start+r.exponent*r.period))).accepts := by
  rw [repeated_iff_local x y z d hd w]
  apply or_congr_right
  constructor
  · rintro ⟨P,yes⟩
    obtain ⟨l,m,r⟩ := P.restore
    exact ⟨P.record,(all_records D _).mpr ⟨P,rfl⟩,by rwa [l,m,r]⟩
  · rintro ⟨r,hit,yes⟩
    obtain ⟨P,rfl⟩ := (all_records D r).mp hit
    obtain ⟨l,m,z⟩ := P.restore
    exact ⟨P,by rwa [l,m,z] at yes⟩
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.RecordDecision
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
theorem local_bits_correct (x y z : Reg q) (d : ℕ) (w : Word q) (r : PowerRecord)
    (X : MatrixRangeIndex x w) (Y : MatrixRangeIndex y w) (Z : MatrixRangeIndex z w) :
    (localBits x y z d w r X Y Z).Correct (localNFA x y z d (w.take r.start)
      (SubstringIndex.slice w r.start r.period) (w.drop (r.start+r.exponent*r.period))) := by
  unfold localBits localNFA
  apply UnaryBits.append_correct
  · exact block_bits_correct x _ _ _ _ _ _ (by simpa using X.valid 0 r.start)
      (X.valid r.start r.period) (MatrixRangeIndex.identity_reads x)
  · apply UnaryBits.append_correct
    · apply UnaryBits.stretch_correct
      exact block_bits_correct y _ _ _ _ _ _ (MatrixRangeIndex.identity_reads y)
        (Y.valid r.start r.period) (MatrixRangeIndex.identity_reads y)
    · apply block_bits_correct z _ _ _ _ _ _ (MatrixRangeIndex.identity_reads z) (Z.valid r.start r.period)
      have endOK : (w.drop (r.start+r.exponent*r.period)).length ≤ w.length := by simp
      simpa only [List.take_of_length_le endOK] using Z.valid (r.start+r.exponent*r.period) w.length
theorem run_record_iff (x y z : Reg q) (d : ℕ) (w : Word q) (r : PowerRecord)
    (X : MatrixRangeIndex x w) (Y : MatrixRangeIndex y w) (Z : MatrixRangeIndex z w) :
    runRecord x y z d w r X Y Z=true ↔ List.replicate r.exponent ()∈(localNFA x y z d (w.take r.start)
      (SubstringIndex.slice w r.start r.period) (w.drop (r.start+r.exponent*r.period))).accepts := by
  let E := numberStates x y z d
  let K := numberCandidates x y z
  have model := local_bits_correct x y z d w r X Y Z
  apply SparseUnary.eval_spec model
  intro i j edge
  obtain ⟨t,eq⟩ := step_one_phase _ _ _ _ _ _ _ (E.symm i) (E.symm j) ((model.move _ _).mp edge)
  refine ⟨K t,?_⟩
  change E (enterPhase d _ (K.symm (K t)))=j
  rw [K.symm_apply_apply,eq,E.apply_symm_apply]
theorem decide_records_iff (x y z : Reg q) (d : ℕ) (hd : 1 ≤ d) (w : Word q) (D : PowerIndex w)
    (X : MatrixRangeIndex x w) (Y : MatrixRangeIndex y w) (Z : MatrixRangeIndex z w) :
    decideRecords x y z d w D X Y Z=true ↔ RepeatedBlock x y z (d+1) w := by
  rw [matching_by_records x y z d hd w D]
  simp only [decideRecords,Bool.or_eq_true,MatrixRangeIndex.empty_iff,List.any_eq_true,run_record_iff]
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.CompactRecord
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
namespace CompactBlocks
end CompactBlocks
private theorem block_edge (r : Reg q) (P R T : BitMatrix (positions r).length) (i j : Position r) :
    (blockBits r P R T).edge i j=R.bit i j := rfl
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.MatchContext
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
def preserves (c : Com) (regs banks : List String) : Bool :=
  regs.all (fun name => decide (name∉c.wvars)) && banks.all (fun name => decide (name∉c.warrs))
theorem preserve_vars {B K : ℕ} {c : Com} {s t : Env} {regs banks : List String}
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (test : preserves c regs banks=true) :
    ∀ x∈regs,t.vars x=s.vars x := by
  rw [preserves,Bool.and_eq_true] at test
  exact fun x hx => run.frame_var _ (of_decide_eq_true (List.all_eq_true.mp test.1 x hx))
theorem preserve_arrays {B K : ℕ} {c : Com} {s t : Env} {regs banks : List String}
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (test : preserves c regs banks=true) :
    ∀ x∈banks,t.arrs x=s.arrs x := by
  rw [preserves,Bool.and_eq_true] at test
  exact fun x hx => run.frame_arr _ (of_decide_eq_true (List.all_eq_true.mp test.2 x hx))
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.DualSuffixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem reflect_letters {B q : ℕ} (w : List (Fin q)) (s : Env) (size : s.vars "length"=w.length)
    (fit : w.length+1 < B) (alphabet : q < B) (room : w.length ≤ (s.arrs "mirrorLetters").length)
    (chars : Window s "letters" w.length (fun i => w[i.val].val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B reflectLetters s t (16*w.length+6) ∧
      Window t "mirrorLetters" w.reverse.length (fun i => w.reverse[i.val].val) := by
  let rev (i : Fin w.length) : Fin w.length := ⟨w.length-1-i.val,by have := i.isLt; omega⟩
  have index := ReadAt.index (dst := "mirrorLetters") (s := s) (show w.length < B by omega)
  have len := ReadAt.scalar (dst := "mirrorLetters") (n := w.length) "length" _ (by decide) size (show w.length < B by omega)
  have base := len.bin .sub (ReadAt.lit 1 (by omega : 1 < B)) (fun _ => (show w.length-1 < B by omega))
  have offset := base.bin .sub index (fun i => (show w.length-1-i.val < B by omega))
  have cell := ReadAt.get (idx := rev) offset chars (by decide) (fun i => (w[(rev i).val]).isLt.trans alphabet)
  obtain ⟨t,run,result⟩ := map_native "mirrorLetters" _ _ size (by omega) room cell
  refine ⟨t,run,?_⟩
  have bound := result.size
  constructor
  · simpa using bound
  · intro i
    let j : Fin w.length := ⟨i.val,by simpa using i.isLt⟩
    have val := result.get j
    rw [List.getElem_reverse]
    simpa [rev,j] using val
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.FunctionalParser
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun
open ToVal
variable {q : ℕ}
def fParse : ℕ := 66
/-- Prefix parsing returns a pair consisting of the syntax tree and the first
unconsumed input cell. A caller can parse several expressions consecutively. -/
def parseTm : Tm :=
  let v := Tm.var
  let tag := Tm.fst (v 0)
  let tail := Tm.snd (v 0)
  let recur a := Tm.call fParse [a]
  let one := Tm.cons (.cons tag (.lit 0)) tail
  let two := Tm.cons (.cons tag (.fst tail)) (.snd tail)
  let unary := Tm.letE (recur tail)
    (.cons (.cons (.fst (v 1)) (.fst (v 0))) (.snd (v 0)))
  let capture := Tm.letE (recur (.snd tail))
    (.cons (.cons (.fst (v 1)) (.cons (.fst (.snd (v 1))) (.fst (v 0)))) (.snd (v 0)))
  let binary := Tm.letE (recur tail) (.letE (recur (.snd (v 0)))
    (.cons (.cons (.fst (v 2)) (.cons (.fst (v 1)) (.fst (v 0)))) (.snd (v 0))))
  .ite (.lt tag (.lit 2)) one
    (.ite (.eq tag (.lit 2)) two (.ite (.lt tag (.lit 5)) binary
      (.ite (.eq tag (.lit 5)) unary (.ite (.eq tag (.lit 6)) capture two))))
theorem parse_runs {Δ : ℕ → Option Tm} {B : ℕ} (hf : Δ fParse = some parseTm) (hB : 7 < B)
    (names : List ℕ) (e : Expr q) (tail : List ℕ) :
    Runs Δ B fParse [toVal (exprCodeWith names e ++ tail)]
      (.cons (exprVal (rename names.idxOf e)) (toVal tail)) (128 * e.size) := by
  induction e generalizing tail with
  | zero | eps | letter _ | read _ =>
    simp only [exprCodeWith, List.cons_append, List.nil_append]
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (first
       | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; simp; apply EvLe.cons; apply EvLe.cons; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.snd);
            (on_goal 5 => apply EvLe.var); rfl; omega; rfl; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
            apply EvLe.cons; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
            (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLe.snd);
            (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var); rfl; rfl; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
            apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.cons;
            apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
            (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
            (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd);
            (on_goal 6 => apply EvLe.var); rfl; rfl; rfl) <;> assumption))
    · simp [Expr.size] <;> omega
  | alt e f ih₁ ih₂ | seq e f ih₁ ih₂ =>
    have hl := ih₁ (exprCodeWith names f ++ tail)
    have hr := ih₂ tail
    simp only [exprCodeWith, List.cons_append, List.append_assoc]
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp; apply EvLe.letE;
       apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?_ ?_;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.cons; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.fst);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.var); rfl; rfl; rfl; rfl)
    · simp [Expr.size] <;> omega
  | star e ih | capture _ e ih =>
    have hr := ih tail
    simp only [exprCodeWith, List.cons_append]
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (first
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq;
            apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
            simp; apply EvLe.letE; apply Runs.evle ?_ ?_;
            (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
            (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
            (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.cons; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
            (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var); rfl; rfl; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
            apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp; apply EvLe.letE;
            apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
            (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
            (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
            (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.cons; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
            (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
            (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
            (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var); rfl; rfl; rfl; rfl) <;> assumption))
    · simp [Expr.size] <;> omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PatternBatchProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
abbrev fPatternBatch : ℕ := 90
abbrev fPatternMain : ℕ := 91
def patternBatchTm : Tm :=
  let parse := Tm.call fParse [.var 0]
  let table := Tm.call fPatternTable [.fst (.var 0),.var 3]
  let remaining := Tm.call fPatternBatch [.snd (.var 0),.sub (.var 2) (.lit 1),.var 3]
  .ite (.lt (.lit 0) (.var 1)) (.letE parse (.call Lib1.fAppend [table,remaining])) (.lit 0)
def patternEntry (q arity : ℕ) := Tm.call fPatternBatch [.var 0,.lit arity,.lit q]
def patternFunctions (q arity : ℕ) : List (ℕ × Tm) :=
  [(fParse,parseTm),(fNullable,nullableTm),(fAttach,attachTm),(fContinuations,continuationsTm),
   (fMemberBit,memberBitTm),(fRowBits,rowBitsTm),(fLetterBits,letterBitsTm),(fNullableBit,nullableBitTm),
   (fPatternTable,patternTableTm),(fPatternBatch,patternBatchTm),(fPatternMain,patternEntry q arity)]
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.WordBounds
section
namespace BackreferenceMatching
theorem scale_fits (n : ℕ) : n+2 < 2^(logFactor n) := by
  simpa [logFactor,Nat.add_comm] using (Nat.lt_log2_self (n := n+2))
theorem polynomial_fits (c d n : ℕ) :
    c * (n+2)^d < 2^(wordBits (c+d) n) := by
  let l := logFactor n
  have hl : 1 ≤ l := by dsimp [l,logFactor]; omega
  have hbase : n+2 ≤ 2^l := (scale_fits n).le
  have hc : c < 2^(c*l+ l) := by
    exact (Nat.lt_two_pow_self (n := c)).trans_le
      (Nat.pow_le_pow_right (by decide) (by nlinarith : c ≤ c*l+l))
  have hpow := Nat.pow_le_pow_left hbase d
  calc
    c * (n+2)^d ≤ c * (2^l)^d := Nat.mul_le_mul_left c hpow
    _ < 2^(c*l+l) * (2^l)^d :=
      Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = 2^(wordBits (c+d) n) := by
      rw [← pow_mul,← pow_add]
      congr 1
      unfold wordBits
      change c*l+l+l*d = (c+d+1)*l
      ring
/-- The same uniform program fits at logarithmic word length whenever all
its intermediate values are bounded by a fixed input polynomial. -/
theorem polynomial_layout_fits (L : Lax808846Proofs.Compile.Layout) (c d : ℕ) :
    ∃ a, ∀ n B, 1 < B → B ≤ c*(n+2)^d → L.FitsWords B (wordBits a n) := by
  let k := L.temps+2+L.scalars.length+L.arrays.length+1
  refine ⟨k*c+d,?_⟩
  intro n B hB hpoly
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hsize : L.span B ≤ k*B := by
    unfold Lax808846Proofs.Compile.Layout.span
    dsimp [k]
    nlinarith [Nat.mul_le_mul_left (L.temps+2+L.scalars.length) (show 1 ≤ B by omega)]
  have hfit : k*B < 2^(wordBits (k*c+d) n) := calc
    k*B ≤ k*(c*(n+2)^d) := Nat.mul_le_mul_left _ hpoly
    _ = (k*c)*(n+2)^d := (Nat.mul_assoc ..).symm
    _ < _ := polynomial_fits .. 
  have hBmul : B ≤ k*B := by simpa using Nat.mul_le_mul_right B hk
  exact ⟨hB,hBmul.trans hfit.le,hsize.trans hfit.le⟩
end BackreferenceMatching
end

-- BackreferenceMatching.PolynomialBounds
section
namespace BackreferenceMatching
/-- A uniform bound, including the empty input. The same coefficients can
be used for native time, array capacity, or an intermediate word. -/
def PolynomialBound (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ n, f n ≤ C*(n+1)^d
theorem PolynomialBound.constant (a : ℕ) : PolynomialBound (fun _ => a) := ⟨a,0,by simp⟩
theorem PolynomialBound.variable : PolynomialBound (fun n => n) := ⟨1,1,by simp⟩
theorem PolynomialBound.add {f g : ℕ → ℕ} (left : PolynomialBound f) (right : PolynomialBound g) :
    PolynomialBound (fun n => f n+g n) := by
  obtain ⟨a,d,h⟩ := left
  obtain ⟨b,e,j⟩ := right
  refine ⟨a+b,d+e,fun n => ?_⟩
  have p : (n+1)^d ≤ (n+1)^(d+e) := Nat.pow_le_pow_right (by omega) (by omega)
  have r : (n+1)^e ≤ (n+1)^(d+e) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h n).trans (Nat.mul_le_mul_left _ p)) ((j n).trans (Nat.mul_le_mul_left _ r))
theorem PolynomialBound.mul {f g : ℕ → ℕ} (left : PolynomialBound f) (right : PolynomialBound g) :
    PolynomialBound (fun n => f n*g n) := by
  obtain ⟨a,d,h⟩ := left; obtain ⟨b,e,j⟩ := right
  exact ⟨a*b,d+e,fun n => by calc
    _ ≤ (a*(n+1)^d)*(b*(n+1)^e) := Nat.mul_le_mul (h n) (j n)
    _ = _ := by rw [pow_add]; ring⟩
theorem PolynomialBound.pow {f : ℕ → ℕ} (h : PolynomialBound f) (d : ℕ) : PolynomialBound (fun n => (f n)^d) := by
  induction d with
  | zero => simpa using constant 1
  | succ d ih => simpa only [pow_succ] using ih.mul h
theorem PolynomialBound.of_le {f g : ℕ → ℕ} (h : PolynomialBound g) (le : ∀ n, f n ≤ g n) : PolynomialBound f := by
  obtain ⟨a,d,ha⟩ := h; exact ⟨a,d,fun n => (le n).trans (ha n)⟩
theorem PolynomialBound.positive {f : ℕ → ℕ} (h : PolynomialBound f) :
    ∃ C d, 1 ≤ C ∧ 1 ≤ d ∧ ∀ n, f n ≤ C*(n+1)^d := by
  obtain ⟨a,b,bound⟩ := h
  exact ⟨a+1,b+1,by omega,by omega,fun n => (bound n).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))⟩
end BackreferenceMatching
end

-- BackreferenceMatching.RamInputLength
section
namespace BackreferenceMatching.InputRAM
open Lax808846.Ram Lax808846Proofs.Imp Lax808846Proofs.Compile
open Lax808846Proofs.Simulation Lax808846Proofs.Machine
/-- Make the physical input length available before the first sequential read. -/
def compileWithLength (L : Layout) (x : String) (c : Com) : Program :=
  .inputLength (L.varAddr x) :: (compile L c 1 ++ [.halt])
/-- Compiling a program that knows the array length costs exactly one extra
initialization instruction. The first ordinary read still sees the first input word. -/
theorem compileWithLength_runsTo {L : Layout} {B bits : ℕ} {name : String} {c : Com}
    {ext : String → ℕ} {input : List ℕ} {final : Env} {k : ℕ}
    (hf : L.FitsWords B bits) (hx : name ∈ L.scalars) (hok : Com.Ok L c)
    (hi : ∀ v ∈ input, v < B) (hlen : input.length < B)
    (hr : BigStepB B c ((initEnv ext input).setVar name input.length) final k) :
    ∃ t ≤ L.const*k+2, RunsTo bits (compileWithLength L name c) input final.out t := by
  let p := compileWithLength L name c
  let s := initState input
  let start : State := {s with pc := 1, mem := setCell bits s.mem (L.varAddr name) input.length}
  have ha := L.varAddr_lt_two_pow hf hx
  have step₀ : run bits p 1 s = some start := by
    rw [run_one (ins := .inputLength (L.varAddr name)) (by rfl)]
    rfl
  have rep₀ := represents_initState L ext input
  have rep : Represents L ((initEnv ext input).setVar name input.length) start := by
    refine ⟨?_,?_,rfl,rfl⟩
    · intro y hy
      change setCell bits s.mem (L.varAddr name) input.length (L.varAddr y) = if y=name then _ else _
      by_cases he : y = name
      · subst y
        rw [setCell_self _ ha (hlen.trans_le hf.bound),if_pos rfl]
      · rw [setCell_of_ne _ _ ha (fun h => he (varAddr_inj L hy hx h)),if_neg he]
        exact rep₀.vars y hy
    · intro a hA i hI
      change setCell bits s.mem (L.varAddr name) input.length (L.arrAddr a i) = _
      rw [setCell_of_ne _ _ ha (Ne.symm (varAddr_ne_arrAddr L hx i))]
      exact rep₀.arrs a hA i hI
  have fits : Fits p 1 (compile L c 1) := by
    intro i hi'
    rw [show 1+i=i+1 by omega]
    change (compile L c 1 ++ [Instr.halt])[i]? = _
    rw [List.getElem?_append_left hi']
  obtain ⟨j,u,hj,hu,hpc,hrep⟩ :=
    compile_correct hf hr hok hi 1 start rfl rep fits
  have hhalt : p[u.pc]? = some Instr.halt := by
    rw [hpc,show 1+size L c = size L c+1 by omega]
    change (compile L c 1 ++ [Instr.halt])[size L c]? = _
    rw [List.getElem?_append_right (by simp)]
    simp
  refine ⟨1+j+1,by omega,1+j,u,run_trans step₀ hu,?_,hrep.out,?_⟩
  · rw [step_eq,hhalt]; rfl
  · rw [terminalCost_of_getElem? hhalt]
end BackreferenceMatching.InputRAM
end

-- BackreferenceMatching.BufferedCommands
section
namespace BackreferenceMatching.Buffered
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def privateName (x : String) := String.ofList ('V'::x.toList)
theorem private_inj : Function.Injective privateName := by
  intro x y eq
  have h := congrArg String.toList eq
  apply String.toList_injective
  simpa [privateName] using h
theorem private_ne (x y : String) (first : y.toList.head?≠some 'V') : privateName x≠y := by
  intro eq; apply first; rw [←eq]; simp [privateName]
def expression : Lax808846Proofs.Imp.Expr → Lax808846Proofs.Imp.Expr
  | .lit n => .lit n
  | .var x => .var (privateName x)
  | .get a i => .get (privateName a) (expression i)
  | .bin op l r => .bin op (expression l) (expression r)
def condition : Cond → Cond
  | .eq l r => .eq (expression l) (expression r)
  | .lt l r => .lt (expression l) (expression r)
def command : Com → Com
  | .skip => .skip
  | .assign x e => .assign (privateName x) (expression e)
  | .store a i e => .store (privateName a) (expression i) (expression e)
  | .seq c d => .seq (command c) (command d)
  | .ite b c d => .ite (condition b) (command c) (command d)
  | .while b c => .while (condition b) (command c)
  | .read x => .seq (.assign (privateName x) (.get "argWords" (.var "argCursor"))) (next "argCursor")
  | .write e => .seq (.store "returnWords" (.var "returnCount") (expression e)) (next "returnCount")
@[simp] theorem expr_size (e : Lax808846Proofs.Imp.Expr) : (expression e).size=e.size := by
  induction e <;> simp_all [expression,Lax808846Proofs.Imp.Expr.size]
@[simp] theorem cond_size (c : Cond) : (condition c).size=c.size := by cases c <;> simp [condition,Cond.size]
/-- Source arrays occupy prefixes of private host banks. The host can give
a polynomial subroutine more physical address space than its local proof uses. -/
structure HeapView (s t : Env) : Prop where
  scalar : ∀ x, t.vars (privateName x)=s.vars x
  room : ∀ x, (s.arrs x).length ≤ (t.arrs (privateName x)).length
  cell : ∀ (x : String) (i v : ℕ), (s.arrs x)[i]?=some v → (t.arrs (privateName x))[i]?=some v
theorem expression_ok {A B : ℕ} {s t : Env} {v : ℕ} (le : A ≤ B) (h : HeapView s t) (e : Lax808846Proofs.Imp.Expr)
    (get : e.evalB A s=some v) : (expression e).evalB B t=some v := by
  induction e generalizing v with
  | lit k =>
    rw [Lax808846Proofs.Imp.Expr.evalB,fit_eq_some] at get
    obtain ⟨rfl,small⟩ := get; exact evalB_lit (small.trans_le le)
  | var x =>
    rw [Lax808846Proofs.Imp.Expr.evalB,fit_eq_some] at get
    obtain ⟨rfl,small⟩ := get; exact read_scalar (h.scalar x) (small.trans_le le)
  | get a i ih =>
    rw [Lax808846Proofs.Imp.Expr.evalB,Option.bind_eq_some_iff] at get
    obtain ⟨k,hk,g⟩ := get
    rw [Option.bind_eq_some_iff] at g
    obtain ⟨u,hu,ok⟩ := g
    rw [fit_eq_some] at ok
    obtain ⟨rfl,small⟩ := ok
    exact evalB_get (ih hk) (h.cell a k _ hu) (small.trans_le le)
  | bin op x y ix iy =>
    rw [Lax808846Proofs.Imp.Expr.evalB,Option.bind_eq_some_iff] at get
    obtain ⟨a,ha,g⟩ := get
    rw [Option.bind_eq_some_iff] at g
    obtain ⟨b,hb,ok⟩ := g
    rw [fit_eq_some] at ok
    obtain ⟨rfl,small⟩ := ok
    exact evalB_bin (ix ha) (iy hb) (small.trans_le le)
theorem condition_ok {A B : ℕ} {s t : Env} {v : Bool} (le : A ≤ B) (h : HeapView s t) (c : Cond)
    (get : c.evalB A s=some v) : (condition c).evalB B t=some v := by
  cases c with
  | eq x y | lt x y =>
    rw [Cond.evalB,Option.bind_eq_some_iff] at get
    obtain ⟨a,ha,other⟩ := get
    rw [Option.map_eq_some_iff] at other
    obtain ⟨b,hb,rfl⟩ := other
    first | exact evalB_condEq (expression_ok le h x ha) (expression_ok le h y hb)
          | exact evalB_condLt (expression_ok le h x ha) (expression_ok le h y hb)
theorem HeapView.assign {s t : Env} (h : HeapView s t) (x : String) (v : ℕ) :
    HeapView (s.setVar x v) (t.setVar (privateName x) v) := by
  refine ⟨?_,h.room,h.cell⟩
  intro y
  by_cases eq : y=x
  · subst y; simp
  · have ne : privateName y≠privateName x := fun g => eq (private_inj g)
    simpa [Env.setVar,eq,ne] using h.scalar y
theorem HeapView.store {s t : Env} (h : HeapView s t) (x : String) (i v : ℕ) (valid : i < (s.arrs x).length) :
    HeapView (s.setArr x i v) (t.setArr (privateName x) i v) := by
  refine ⟨h.scalar,?_,?_⟩
  · intro k
    by_cases eq : k=x
    · subst k; simpa [Env.setArr] using h.room x
    · have ne : privateName k≠privateName x := fun g => eq (private_inj g)
      simpa [Env.setArr,eq,ne] using h.room k
  · intro k j u get
    by_cases eq : k=x
    · subst k
      simp only [Env.setArr,ite_true,ite_self,if_pos rfl] at get ⊢
      by_cases here : i=j
      · subst j; rw [List.getElem?_set_self valid] at get
        rw [List.getElem?_set_self (valid.trans_le (h.room x))]; exact get
      · rw [List.getElem?_set_ne here] at get ⊢; exact h.cell x j u get
    · have ne : privateName k≠privateName x := fun g => eq (private_inj g)
      simpa [Env.setArr,ne] using h.cell k j u (by simpa [Env.setArr,eq] using get)
end BackreferenceMatching.Buffered
end

-- BackreferenceMatching.BufferedPorts
section
namespace BackreferenceMatching.Buffered
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure Ports (input : List ℕ) (s t : Env) : Prop where
  inputBank : Window t "argWords" input.length (fun i => input[i.val])
  cursor : t.vars "argCursor" ≤ input.length
  tape : s.inp=input.drop (t.vars "argCursor")
  outputCount : t.vars "returnCount"=s.out.length
  outputBank : ∀ (i v : ℕ), s.out[i]?=some v → (t.arrs "returnWords")[i]?=some v
theorem Ports.keep {s t u v : Env} {input : List ℕ} (p : Ports input s t) (si : u.inp=s.inp) (so : u.out=s.out)
    (cursor : v.vars "argCursor"=t.vars "argCursor") (count : v.vars "returnCount"=t.vars "returnCount")
    (inA : v.arrs "argWords"=t.arrs "argWords") (outA : v.arrs "returnWords"=t.arrs "returnWords") : Ports input u v :=
  ⟨p.inputBank.copy inA,cursor ▸ p.cursor,si.trans (p.tape.trans (congrArg input.drop cursor.symm)),
   count.trans (p.outputCount.trans (congrArg List.length so.symm)),fun i x eq => by rw [outA]; exact p.outputBank i x (so ▸ eq)⟩
structure MachineView (input : List ℕ) (s t : Env) extends HeapView s t, Ports input s t : Prop
theorem MachineView.assign {input : List ℕ} {s t : Env} (h : MachineView input s t) (x : String) (v : ℕ) :
    MachineView input (s.setVar x v) (t.setVar (privateName x) v) :=
  ⟨h.toHeapView.assign x v,h.toPorts.keep rfl rfl (by simp [Env.setVar,Ne.symm (private_ne x "argCursor" (by decide))])
    (by simp [Env.setVar,Ne.symm (private_ne x "returnCount" (by decide))]) rfl rfl⟩
theorem MachineView.store {input : List ℕ} {s t : Env} (h : MachineView input s t) (x : String) (i v : ℕ)
    (fit : i < (s.arrs x).length) : MachineView input (s.setArr x i v) (t.setArr (privateName x) i v) :=
  ⟨h.toHeapView.store x i v fit,h.toPorts.keep rfl rfl rfl rfl
    (by simp [Env.setArr,Ne.symm (private_ne x "argWords" (by decide))])
    (by simp [Env.setArr,Ne.symm (private_ne x "returnWords" (by decide))])⟩
private theorem heap_scalar {s t : Env} (h : HeapView s t) (x : String) (v : ℕ) (fresh : ∀ k, privateName k≠x) :
    HeapView s (t.setVar x v) :=
  ⟨fun k => by simpa [Env.setVar,fresh k] using h.scalar k,h.room,h.cell⟩
private theorem heap_array {s t : Env} (h : HeapView s t) (x : String) (i v : ℕ) (fresh : ∀ k, privateName k≠x) :
    HeapView s (t.setArr x i v) :=
  ⟨h.scalar,fun k => by simpa [Env.setArr,fresh k] using h.room k,fun k j z hz => by simpa [Env.setArr,fresh k] using h.cell k j z hz⟩
theorem read_port {B v : ℕ} {tail input : List ℕ} {s t : Env} (x : String) (h : MachineView input s t)
    (read : s.inp=v::tail) (size : input.length < B) (words : ∀ z∈input, z < B) :
    ∃ u, Lax808846Proofs.Reasoning.Run B (command (.read x)) t u 7 ∧
      MachineView input {s.setVar x v with inp:=tail} u := by
  let k := t.vars "argCursor"
  have pop : input.drop k=v::tail := h.tape.symm.trans read
  have lt : k < input.length := by
    by_contra! fail
    rw [List.drop_eq_nil_of_le fail] at pop; simp at pop
  have eq : input[k]=v := by
    have both := (List.getElem_cons_drop lt).trans pop
    exact (List.cons.inj both).1
  have following : tail=input.drop (k+1) := ((List.cons.inj ((List.getElem_cons_drop lt).trans pop)).2).symm
  have get := evalB_get (read_scalar (show t.vars "argCursor"=k from rfl) (lt.trans size))
    (h.inputBank.get ⟨k,lt⟩) (words _ (List.getElem_mem lt))
  rw [eq] at get
  have one := Lax808846Proofs.Reasoning.Run.assign (x := privateName x) get
  let a := t.setVar (privateName x) v
  have view := h.assign x v
  have index : a.vars "argCursor"=k := by simp [a,Env.setVar,Ne.symm (private_ne x "argCursor" (by decide)),k]
  have next := advance (B := B) a "argCursor" _ index (by omega)
  let u := a.setVar "argCursor" (k+1)
  have heap := heap_scalar view.toHeapView "argCursor" (k+1) (fun j => private_ne j _ (by decide))
  refine ⟨u,one.seq next,⟨⟨heap.scalar,heap.room,heap.cell⟩,view.inputBank.setVar ..,by simp [u]; omega,?_,?_,view.outputBank⟩⟩
  · simpa [u] using following
  · change a.vars "returnCount"=s.out.length; exact view.outputCount
theorem write_port {A B v : ℕ} {s t : Env} {input : List ℕ} (e : Lax808846Proofs.Imp.Expr)
    (le : A ≤ B) (h : MachineView input s t) (word : e.evalB A s=some v) (fit : s.out.length+1 < B)
    (room : s.out.length < (t.arrs "returnWords").length) :
    ∃ u, Lax808846Proofs.Reasoning.Run B (command (.write e)) t u (6+e.size) ∧ MachineView input {s with out:=s.out++[v]} u := by
  let k := s.out.length
  have set := Lax808846Proofs.Reasoning.Run.store (a := "returnWords") (read_scalar h.outputCount (show k < B by dsimp [k]; omega))
    (expression_ok le h.toHeapView e word) room
  let a := t.setArr "returnWords" k v
  have next := advance (B := B) a "returnCount" k h.outputCount fit
  let u := a.setVar "returnCount" (k+1)
  have heap := heap_scalar (heap_array h.toHeapView "returnWords" k v (fun j => private_ne j _ (by decide)))
    "returnCount" (k+1) (fun j => private_ne j _ (by decide))
  refine ⟨u,(set.seq next).mono (by simp [Lax808846Proofs.Imp.Expr.size]; omega),
    ⟨⟨heap.scalar,heap.room,heap.cell⟩,?_,h.cursor,h.tape,by simp [u,k],?_⟩⟩
  · exact h.inputBank.copy (by simp [u,a,Env.setArr])
  · intro i z found
    change (u.arrs "returnWords")[i]?=some z
    have arr : u.arrs "returnWords"=(t.arrs "returnWords").set k v := by simp [u,a,Env.setArr]
    rw [arr]
    by_cases old : i < s.out.length
    · rw [List.getElem?_set_ne (show k≠i by dsimp [k]; omega)]
      exact h.outputBank i z (by simpa [List.getElem?_append_left old] using found)
    · obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp found
      have pos : i=s.out.length := by simp at inside; omega
      subst i
      have same : v=z := by simpa using found
      rw [←same]; exact List.getElem?_set_self room
end BackreferenceMatching.Buffered
end

-- BackreferenceMatching.BufferedSimulation
section
namespace BackreferenceMatching.Buffered
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem output_growth {A k : ℕ} {c : Com} {s u : Env} (h : BigStepB A c s u k) : u.out.length ≤ s.out.length+k := by
  induction h with
  | skip | assign _ | store _ _ _ | while_false _ | read _ | write _ =>
    simp [Env.setVar,Env.setArr] <;> omega
  | seq _ _ h j | while_true _ _ _ h j => omega
  | ite_true _ _ h | ite_false _ _ h => omega
/-- Simulate with private arrays and explicit input/output pointers. In
particular, reading a polynomial-size pattern does not scan the surrounding
text, and reading the subroutine's output does not touch the real input tape. -/
theorem simulate {A B k : ℕ} {input : List ℕ} {c : Com} {s u : Env} (le : A ≤ B) (size : input.length < B)
    (words : ∀ z∈input, z < B) (h : BigStepB A c s u k) (t : Env) (view : MachineView input s t)
    (fit : s.out.length+k < B) (room : s.out.length+k ≤ (t.arrs "returnWords").length) :
    ∃ v, Lax808846Proofs.Reasoning.Run B (command c) t v (7*k) ∧ MachineView input u v := by
  induction h generalizing t with
  | skip => exact ⟨t,Lax808846Proofs.Reasoning.Run.skip.mono (by decide),view⟩
  | @assign s x e v he =>
    have op := Lax808846Proofs.Reasoning.Run.assign (x := privateName x) (expression_ok le view.toHeapView e he)
    exact ⟨_,op.mono (by simp only [expr_size]; omega),view.assign x v⟩
  | @store s a i e k v hi hv valid =>
    have op := Lax808846Proofs.Reasoning.Run.store (a := privateName a) (expression_ok le view.toHeapView i hi)
      (expression_ok le view.toHeapView e hv) (valid.trans_le (view.room a))
    exact ⟨_,op.mono (by simp only [expr_size]; omega),view.store a k v valid⟩
  | @seq c d s m u k l left right head tail =>
    obtain ⟨v,one,hv⟩ := head t view (by omega) (by omega)
    have growth := output_growth left
    obtain ⟨z,two,hz⟩ := tail v hv (by omega) (by rw [array_length one]; omega)
    exact ⟨z,(one.seq two).mono (by omega),hz⟩
  | @ite_true guard c d s u k yes left ih =>
    obtain ⟨v,sub,next⟩ := ih t view (by omega) (by omega)
    have run := Lax808846Proofs.Reasoning.Run.ite_true (d := command d) (condition_ok le view.toHeapView guard yes) sub
    exact ⟨v,run.mono (by rw [cond_size]; omega),next⟩
  | @ite_false guard c d s u k no right ih =>
    obtain ⟨v,sub,next⟩ := ih t view (by omega) (by omega)
    have run := Lax808846Proofs.Reasoning.Run.ite_false (c := command c) (condition_ok le view.toHeapView guard no) sub
    exact ⟨v,run.mono (by rw [cond_size]; omega),next⟩
  | @while_true guard c s m u k l yes left right head tail =>
    obtain ⟨v,one,hv⟩ := head t view (by omega) (by omega)
    have growth := output_growth left
    obtain ⟨z,two,hz⟩ := tail v hv (by omega) (by rw [array_length one]; omega)
    obtain ⟨i,ic,first⟩ := one
    obtain ⟨j,jc,more⟩ := two
    have run := BigStepB.while_true (condition_ok le view.toHeapView guard yes) first more
    exact ⟨z,⟨_,by rw [cond_size]; omega,run⟩,hz⟩
  | @while_false guard c s no =>
    have op := Lax808846Proofs.Reasoning.Run.while_false (c := command c) (condition_ok le view.toHeapView guard no)
    exact ⟨t,op.mono (by rw [cond_size]; omega),view⟩
  | @read s x v tail read =>
    exact read_port x view read size words
  | @write s e v expr =>
    obtain ⟨z,op,newView⟩ := write_port e le view expr (by omega) (by omega)
    exact ⟨z,op.mono (by omega),newView⟩
theorem run {A B K : ℕ} {input : List ℕ} {c : Com} {s u : Env} (le : A ≤ B) (size : input.length < B)
    (words : ∀ z∈input, z < B) (h : Lax808846Proofs.Reasoning.Run A c s u K) (t : Env) (view : MachineView input s t)
    (fit : s.out.length+K < B) (room : s.out.length+K ≤ (t.arrs "returnWords").length) :
    ∃ v, Lax808846Proofs.Reasoning.Run B (command c) t v (7*K) ∧ MachineView input u v := by
  obtain ⟨k,lk,big⟩ := h
  obtain ⟨v,exec,memory⟩ := simulate le size words big t view (by omega) (by omega)
  exact ⟨v,exec.mono (by omega),memory⟩
end BackreferenceMatching.Buffered
end

-- BackreferenceMatching.PatternNative
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram ToVal
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def preparePrivate : Com := .seq (.assign (Buffered.privateName "tot") (.var "argCount"))
  (.seq (.assign "argCursor" (.lit 0)) (.assign "returnCount" (.lit 0)))
structure FreshPrivate (s : Env) (extent : ℕ) : Prop where
  scalars : ∀ x, s.vars (Buffered.privateName x)=0
  space : ∀ x, extent ≤ (s.arrs (Buffered.privateName x)).length
  zero : ∀ x i, i < extent → (s.arrs (Buffered.privateName x))[i]?=some 0
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.BufferedFrame
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
def quiet : Com → Bool
  | .write _ => false
  | .seq c d | .ite _ c d => quiet c && quiet d
  | .while _ c => quiet c
  | _ => true
theorem quiet_ok (c : Com) : quiet c=true → c.NoWrite := by
  induction c with
  | skip | assign | store | read => intro _; trivial
  | write => simp [quiet]
  | seq _ _ ih jh | ite _ _ _ ih jh =>
    simp only [quiet,Bool.and_eq_true,Com.NoWrite]; rintro ⟨l,r⟩; exact ⟨ih l,jh r⟩
  | «while» _ _ ih => exact ih
theorem quiet_out {B K : ℕ} {s t : Env} {c : Com} (run : Lax808846Proofs.Reasoning.Run B c s t K) (ok : quiet c=true) :
    t.out=s.out := run.out_eq (quiet_ok c ok)
end BackreferenceMatching.ArrayRAM
namespace BackreferenceMatching.Buffered
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.Functional
theorem command_quiet (c : Com) : quiet (command c)=true := by induction c <;> simp_all [quiet,command,next]
theorem public_scalar (c : Com) (x : String) (name : x.toList.head?≠some 'V') (cursor : x≠"argCursor") (output : x≠"returnCount") :
    x∉(command c).wvars := by
  have ne (v : String) : x≠privateName v := (private_ne v x name).symm
  induction c <;> simp_all [command,Com.wvars,next]
theorem public_array (c : Com) (x : String) (name : x.toList.head?≠some 'V') (output : x≠"returnWords") :
    x∉(command c).warrs := by
  have ne (v : String) : x≠privateName v := (private_ne v x name).symm
  induction c <;> simp_all [command,Com.warrs,next]
end BackreferenceMatching.Buffered
end

-- BackreferenceMatching.EliminatePivot
section
namespace BackreferenceMatching.StateElimination
variable {S α : Type}
abbrev Relation (S α : Type) := S → S → List α → Prop
def ClosedAt (R : Relation S α) (k : S) :=
  ∀ i j u v,R i k u → R k j v → R i j (u++v)
def via (R : Relation S α) (k i j : S) (w : List α) :=
  R i j w ∨ ∃ (a : List α) (loops : List (List α)) (b : List α),R i k a ∧ (∀ h∈loops,R k k h) ∧ R k j b ∧ w=a++loops.flatten++b
private theorem ending (R : Relation S α) (k i : S) {w : List α} (p : via R k i k w) :
    ∃ (a : List α) (loops : List (List α)),R i k a ∧ (∀ h∈loops,R k k h) ∧ w=a++loops.flatten := by
  rcases p with direct|⟨a,l,b,first,cycle,last,rfl⟩
  · exact ⟨w,[],direct,by simp,by simp⟩
  · refine ⟨a,l++[b],first,?_,by simp [List.append_assoc]⟩
    intro h mem
    rcases List.mem_append.mp mem with old|new
    · exact cycle h old
    · simpa only [List.mem_singleton.mp new] using last
private theorem starting (R : Relation S α) (k j : S) {w : List α} (p : via R k k j w) :
    ∃ (loops : List (List α)) (b : List α),(∀ h∈loops,R k k h) ∧ R k j b ∧ w=loops.flatten++b := by
  rcases p with direct|⟨a,l,b,first,cycle,last,rfl⟩
  · exact ⟨[],w,by simp,direct,by simp⟩
  · refine ⟨a::l,b,?_,last,by simp [List.append_assoc]⟩
    intro h mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact first
    · exact cycle h old
theorem closed_pivot (R : Relation S α) (k : S) : ClosedAt (via R k) k := by
  intro i j u v first last
  obtain ⟨a,l,edge,left,rfl⟩ := ending R k i first
  obtain ⟨t,b,right,exit,rfl⟩ := starting R k j last
  refine Or.inr ⟨a,l++t,b,edge,?_,exit,by simp [List.append_assoc]⟩
  intro h mem
  exact (List.mem_append.mp mem).elim (left h) (right h)
theorem keep_closed (R : Relation S α) (v k : S) (old : ClosedAt R v) : ClosedAt (via R k) v := by
  intro i j u w first second
  rcases first with d|⟨a,l,b,ent,loops,exit,rfl⟩ <;>
    rcases second with e|⟨g,t,h,ent₂,loops₂,exit₂,rfl⟩
  · exact Or.inl (old _ _ _ _ d e)
  · exact Or.inr ⟨u++g,t,h,old _ _ _ _ d ent₂,loops₂,exit₂,by simp [List.append_assoc]⟩
  · exact Or.inr ⟨a,l,b++w,ent,loops,old _ _ _ _ exit e,by simp [List.append_assoc]⟩
  · refine Or.inr ⟨a,l++(b++g)::t,h,ent,?_,exit₂,by simp [List.append_assoc]⟩
    intro z mem
    rcases List.mem_append.mp mem with fromL|fromT
    · exact loops z fromL
    · rcases List.mem_cons.mp fromT with rfl|tail
      · exact old _ _ _ _ exit ent₂
      · exact loops₂ z tail
theorem via_sound {R P : Relation S α} (k : S) (includeR : ∀ i j w,R i j w → P i j w)
    (closed : ClosedAt P k) : ∀ i j w,via R k i j w → P i j w := by
  intro i j w h
  rcases h with direct|⟨a,l,b,first,cycle,last,rfl⟩
  · exact includeR _ _ _ direct
  · have suffix (l : List (List α)) (ok : ∀ h∈l,R k k h) : P k j (l.flatten++b) := by
      induction l with
      | nil => simpa using includeR _ _ _ last
      | cons v l ih =>
        have more := ih (fun h mem => ok h (.tail _ mem))
        simpa [List.append_assoc] using closed k j v _ (includeR _ _ _ (ok _ (.head _))) more
    simpa [List.append_assoc] using closed i j a _ (includeR _ _ _ first) (suffix l cycle)
def step (E : S → S → RegularExpression α) (k i j : S) : RegularExpression α :=
  .plus (E i j) (.comp (.comp (E i k) (.star (E k k))) (E k j))
theorem step_correct (E : S → S → RegularExpression α) (k i j : S) (w : List α) :
    w∈(step E k i j).matches' ↔ via (fun a b v => v∈(E a b).matches') k i j w := by
  change w∈(E i j).matches'+((E i k).matches'*(E k k).star.matches')*(E k j).matches' ↔ _
  rw [Language.mem_add,via]
  apply or_congr Iff.rfl
  rw [Language.mem_mul]
  constructor
  · rintro ⟨_,pre,b,last,rfl⟩
    obtain ⟨a,first,_,loops,rfl⟩ := Language.mem_mul.mp pre
    obtain ⟨l,rfl,all⟩ := Language.mem_kstar.mp loops
    exact ⟨a,l,b,first,all,last,rfl⟩
  · rintro ⟨a,l,b,first,loops,last,rfl⟩
    exact ⟨_,Language.append_mem_mul first (Language.join_mem_kstar loops),b,last,rfl⟩
end BackreferenceMatching.StateElimination
end

-- BackreferenceMatching.EliminationRegex
section
namespace BackreferenceMatching.StateElimination
variable {S : Type} {q : ℕ}
def choice : List (Reg q) → Reg q
  | [] => .zero
  | e::es => .plus e (choice es)
theorem choice_correct (es : List (Reg q)) (w : Word q) : w∈(choice es).matches' ↔ ∃ e∈es,w∈e.matches' := by
  induction es with
  | nil => simp [choice,RegularExpression.matches']
  | cons e es ih =>
    change (w∈e.matches' ∨ w∈(choice es).matches') ↔ _
    rw [ih]
    simp
def edges [DecidableEq S] (edge : S → Fin q → S → Bool) (i j : S) : Reg q :=
  .plus (if i=j then .epsilon else .zero) (choice (((List.finRange q).filter (fun a => edge i a j)).map .char))
theorem edges_correct [DecidableEq S] (edge : S → Fin q → S → Bool) (i j : S) (w : Word q) :
    w∈(edges edge i j).matches' ↔ (i=j ∧ w=[]) ∨ ∃ a,edge i a j=true ∧ w=[a] := by
  change (w∈(if i=j then RegularExpression.epsilon else .zero : Reg q).matches' ∨ w∈(choice _).matches') ↔ _
  rw [choice_correct]
  have singleton (a : Fin q) : w∈({[a]} : Language (Fin q)) ↔ w=[a] := Iff.rfl
  by_cases same : i=j <;> simp [same,RegularExpression.matches',singleton]
def expand (base : S → S → Reg q) : List S → S → S → Reg q
  | [] => base
  | k::ks => step (expand base ks) k
def denotes (E : S → S → Reg q) : Relation S (Fin q) := fun i j w => w∈(E i j).matches'
theorem denotes_step (E : S → S → Reg q) (k : S) : denotes (step E k)=via (denotes E) k := by
  funext a b w
  exact propext (step_correct E k a b w)
theorem base_in (base : S → S → Reg q) (pivots : List S) {i j : S} {w : Word q} (e : denotes base i j w) :
    denotes (expand base pivots) i j w := by
  induction pivots with
  | nil => exact e
  | cons k ks ih => rw [expand,denotes_step]; exact Or.inl ih
theorem expand_closed (base : S → S → Reg q) (pivots : List S) {v : S} (h : v∈pivots) :
    ClosedAt (denotes (expand base pivots)) v := by
  induction pivots with
  | nil => simp at h
  | cons k ks ih =>
    rw [expand,denotes_step]
    rcases List.mem_cons.mp h with rfl|mem
    · exact closed_pivot _ _
    · exact keep_closed _ _ _ (ih mem)
theorem expand_sound (base : S → S → Reg q) (pivots : List S) (P : Relation S (Fin q))
    (direct : ∀ i j w,denotes base i j w → P i j w) (paste : ∀ k,ClosedAt P k) :
    ∀ i j w,denotes (expand base pivots) i j w → P i j w := by
  induction pivots with
  | nil => exact direct
  | cons k ks ih => rw [expand,denotes_step]; exact via_sound k ih (paste k)
theorem graph_paths [DecidableEq S] (M : NFA (Fin q) S) (edge : S → Fin q → S → Bool)
    (spec : ∀ i a j,edge i a j=true ↔ j∈M.step i a) (pivots : List S) (all : ∀ v,v∈pivots) (i j : S) (w : Word q) :
    w∈(expand (edges edge) pivots i j).matches' ↔ j∈M.evalFrom {i} w := by
  let P : Relation S (Fin q) := fun i j u => j∈M.evalFrom {i} u
  have direct (i j : S) (u : Word q) (h : denotes (edges edge) i j u) : P i j u := by
    rcases (edges_correct edge i j u).mp h with ⟨rfl,rfl⟩|⟨a,ok,rfl⟩
    · simp [P]
    · exact M.mem_evalFrom_iff_nonempty_path.mpr ⟨.cons j i j a [] ((spec i a j).mp ok) (.nil j)⟩
  have join (k : S) : ClosedAt P k := by
    intro i j a b left right
    change j∈M.evalFrom {i} (a++b)
    rw [NFA.evalFrom_append]
    exact M.mem_evalFrom_iff_exists.mpr ⟨k,left,right⟩
  constructor
  · exact expand_sound (edges edge) pivots P direct join i j w
  · intro h
    obtain ⟨walk⟩ := M.mem_evalFrom_iff_nonempty_path.mp h
    clear h
    induction walk with
    | nil k => exact base_in (edges edge) pivots ((edges_correct edge k k []).mpr (Or.inl ⟨rfl,rfl⟩))
    | cons t s u a v ok trail ih =>
      have first := base_in (edges edge) pivots ((edges_correct edge s t [a]).mpr (Or.inr ⟨_,(spec s a t).mpr ok,rfl⟩))
      exact expand_closed (edges edge) pivots (all t) s u [a] v first ih
theorem choice_bound (es : List (Reg q)) (A : ℕ) (sizes : ∀ e∈es,regSize e ≤ A) :
    regSize (choice es) ≤ 1+(A+1)*es.length := by
  induction es with
  | nil => simp [choice,regSize]
  | cons e es ih =>
    have first := sizes e (.head _)
    have tail := ih (fun v hv => sizes v (.tail _ hv))
    simp only [choice,regSize,List.length_cons,Nat.mul_succ]
    omega
theorem edges_size [DecidableEq S] (edge : S → Fin q → S → Bool) (i j : S) : regSize (edges edge i j) ≤ 2*q+3 := by
  let letters := ((List.finRange q).filter (fun a => edge i a j)).map RegularExpression.char
  have each (e : Reg q) (h : e∈letters) : regSize e ≤ 1 := by obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; rfl
  have count : letters.length ≤ q := by simpa [letters] using List.length_filter_le (fun a => edge i a j) (List.finRange q)
  have estimate := choice_bound letters 1 each
  change regSize (if i=j then RegularExpression.epsilon else .zero : Reg q)+regSize (choice letters)+1 ≤ 2*q+3
  split <;> simp only [regSize] <;> omega
theorem expanded_size (base : S → S → Reg q) (A : ℕ) (initial : ∀ i j,regSize (base i j)+2 ≤ A)
    (pivots : List S) (i j : S) : regSize (expand base pivots i j)+2 ≤ 4^pivots.length*A := by
  induction pivots generalizing i j with
  | nil => simpa [expand] using initial i j
  | cons k ks ih =>
    have h₁ := ih i j
    have h₂ := ih i k
    have h₃ := ih k k
    have h₄ := ih k j
    simp only [expand,step,regSize,List.length_cons,pow_succ]
    nlinarith only [h₁,h₂,h₃,h₄]
end BackreferenceMatching.StateElimination
end

-- BackreferenceMatching.ABCBDDecomposition
section
namespace BackreferenceMatching
variable {q : ℕ} {S T : Type}
/-- Remove the common prefix. At the first mismatch an exhausted right word
has an absent next letter, so no extra alphabet symbol is required. -/
theorem splitCommonPrefix {α : Type} [DecidableEq α] (c d : List α) :
    ∃ v l r, c = v ++ l ∧ d = v ++ r ∧ (l = [] ∨ l.head? ≠ r.head?) := by
  induction c generalizing d with
  | nil => exact ⟨[],[],d,rfl,rfl,.inl rfl⟩
  | cons a c ih =>
    cases d with
    | nil => exact ⟨[],a :: c,[],rfl,rfl,.inr (by simp)⟩
    | cons b d =>
      by_cases h : a = b
      · subst b
        obtain ⟨v,l,r,hl,hr,hd⟩ := ih d
        exact ⟨a :: v,l,r,by simp [hl],by simp [hr],hd⟩
      · exact ⟨[],a :: c,b :: d,rfl,rfl,.inr (by simpa using h)⟩
theorem nfa_split (M : NFA (Fin q) S) (u v : Word q) :
    u ++ v ∈ M.accepts ↔ ∃ i ∈ M.eval u, v ∈ M.acceptsFrom {i} := by
  constructor
  · rintro ⟨f,hf,hr⟩
    rw [NFA.eval,NFA.evalFrom_append] at hr
    obtain ⟨i,hi,hv⟩ := M.mem_evalFrom_iff_exists.mp hr
    exact ⟨i,hi,f,hf,hv⟩
  · rintro ⟨i,hi,f,hf,hv⟩
    refine ⟨f,hf,?_⟩
    rw [NFA.eval,NFA.evalFrom_append]
    exact M.mem_evalFrom_iff_exists.mpr ⟨i,hi,hv⟩
/-- Extend a copy by a word that takes both automata to prescribed states. -/
def extendedCopy (B : Language (Fin q)) (M : NFA (Fin q) S) (N : NFA (Fin q) T)
    (i : S) (j : T) : Language (Fin q) :=
  {t | ∃ b v, b ∈ B ∧ i ∈ M.eval v ∧ j ∈ N.eval v ∧ t = b ++ v}
def squareCase (A B : Language (Fin q)) (M : NFA (Fin q) S) (N : NFA (Fin q) T)
    (w : Word q) : Prop :=
  ∃ i ∈ M.accept, ∃ j a t d, a ∈ A ∧ t ∈ extendedCopy B M N i j ∧
    d ∈ N.acceptsFrom {j} ∧ w = a ++ t ++ t ++ d
def branchingCase (A B : Language (Fin q)) (M : NFA (Fin q) S) (N : NFA (Fin q) T)
    (w : Word q) : Prop :=
  ∃ i j a t c d, a ∈ A ∧ t ∈ extendedCopy B M N i j ∧ c ∈ M.acceptsFrom {i} ∧
    d ∈ N.acceptsFrom {j} ∧ (c ++ t ++ d).head? ≠ d.head? ∧ w = a ++ t ++ c ++ t ++ d
/-- The main decomposition of Section 5, with end of input represented by none. -/
theorem abcbd_decomposition (p : Branch q) (M : NFA (Fin q) S) (N : NFA (Fin q) T)
    (hM : M.accepts = p.middle.matches') (hN : N.accepts = p.last.matches') (w : Word q) :
    ABCBD p w ↔ squareCase p.first.matches' p.copy.matches' M N w ∨
      branchingCase p.first.matches' p.copy.matches' M N w := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩
    rw [← hM] at hc
    rw [← hN] at hd
    obtain ⟨v,l,r,rfl,rfl,hnext⟩ := splitCommonPrefix c d
    obtain ⟨i,hi,hleft⟩ := (nfa_split M v l).mp hc
    obtain ⟨j,hj,hright⟩ := (nfa_split N v r).mp hd
    have ht : b ++ v ∈ extendedCopy p.copy.matches' M N i j := ⟨b,v,hb,hi,hj,rfl⟩
    cases l with
    | nil =>
      left
      obtain ⟨i',hi',hacc⟩ := (NFA.nil_mem_acceptsFrom M).mp hleft
      rw [show i' = i from hi'] at hacc
      exact ⟨i,hacc,j,a,b ++ v,r,ha,ht,hright,by simp [List.append_assoc]⟩
    | cons l ls =>
      right
      exact ⟨i,j,a,b ++ v,l :: ls,r,ha,ht,hleft,hright,
        by simpa using hnext,by simp [List.append_assoc]⟩
  · rintro (⟨i,hfinal,j,a,t,d,ha,⟨b,v,hb,hi,hj,rfl⟩,hd,rfl⟩ |
        ⟨i,j,a,t,c,d,ha,⟨b,v,hb,hi,hj,rfl⟩,hc,hd,_,rfl⟩)
    · refine ⟨a,b,v,v ++ d,ha,hb,?_,?_,by simp [List.append_assoc]⟩
      · rw [← hM]; exact ⟨i,hfinal,hi⟩
      · rw [← hN]; exact (nfa_split N _ _).mpr ⟨j,hj,hd⟩
    · refine ⟨a,b,v ++ c,v ++ d,ha,hb,?_,?_,by simp [List.append_assoc]⟩
      · rw [← hM]; exact (nfa_split M _ _).mpr ⟨i,hi,hc⟩
      · rw [← hN]; exact (nfa_split N _ _).mpr ⟨j,hj,hd⟩
theorem abcbd_position_decomposition (p : Branch q) (w : Word q) :
    ABCBD p w ↔
      squareCase p.first.matches' p.copy.matches' (positionNFA p.middle) (positionNFA p.last) w ∨
      branchingCase p.first.matches' p.copy.matches' (positionNFA p.middle) (positionNFA p.last) w :=
  abcbd_decomposition p _ _ (positionNFA_correct _) (positionNFA_correct _) w
end BackreferenceMatching
end

-- BackreferenceMatching.ExtendedRegex
section
namespace BackreferenceMatching
open StateElimination
variable {q : ℕ}
def statePairs (c d : Reg q) : List (Position c × Position d) :=
  (List.finRange (positions c).length).flatMap fun i => (List.finRange (positions d).length).map (Prod.mk i)
theorem statePairs_all (c d : Reg q) (s : Position c × Position d) : s∈statePairs c d := by
  obtain ⟨i,j⟩ := s
  simp [statePairs]
@[simp] theorem statePairs_size (c d : Reg q) : (statePairs c d).length=(positions c).length*(positions d).length := by
  simp [statePairs,List.length_flatMap,Nat.mul_comm]
def synchronousEdge (c d : Reg q) (s : Position c × Position d) (a : Fin q) (t : Position c × Position d) :=
  PositionMatcher.edge c s.1 a t.1 && PositionMatcher.edge d s.2 a t.2
def sharedPath (c d : Reg q) (i : Position c) (j : Position d) : Reg q :=
  expand (edges (synchronousEdge c d)) (statePairs c d) (startPosition c,startPosition d) (i,j)
theorem sharedPath_correct (c d : Reg q) (i : Position c) (j : Position d) (v : Word q) :
    v∈(sharedPath c d i j).matches' ↔ i∈(positionNFA c).eval v ∧ j∈(positionNFA d).eval v := by
  let M := Automata.pairTo (positionNFA c) (positionNFA d) i j
  have edgesOK (s : Position c × Position d) (a : Fin q) (t : Position c × Position d) :
      synchronousEdge c d s a t=true ↔ t∈M.step s a := by
    change _ ↔ (t.1∈(positionNFA c).step s.1 a ∧ t.2∈(positionNFA d).step s.2 a)
    simp [synchronousEdge,PositionMatcher.edge_iff]
  have pair : ({(startPosition c,startPosition d)} : Set (Position c × Position d))=(positionNFA c).start ×ˢ (positionNFA d).start := by
    ext v
    change v=(startPosition c,startPosition d) ↔ v.1=startPosition c ∧ v.2=startPosition d
    rcases v with ⟨u,v⟩
    simp
  unfold sharedPath
  rw [graph_paths M _ edgesOK _ (statePairs_all _ _),pair,Automata.pair_evalFrom]
  rfl
def copyRegex (b c d : Reg q) (i : Position c) (j : Position d) := RegularExpression.comp b (sharedPath c d i j)
theorem copyRegex_correct (b c d : Reg q) (i : Position c) (j : Position d) (w : Word q) :
    w∈(copyRegex b c d i j).matches' ↔ w∈extendedCopy b.matches' (positionNFA c) (positionNFA d) i j := by
  change w∈b.matches'*(sharedPath c d i j).matches' ↔ _
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a,first,v,both,rfl⟩
    obtain ⟨h₁,h₂⟩ := (sharedPath_correct ..).mp both
    exact ⟨a,v,first,h₁,h₂,rfl⟩
  · rintro ⟨a,v,first,h₁,h₂,rfl⟩
    exact ⟨a,first,v,(sharedPath_correct ..).mpr ⟨h₁,h₂⟩,rfl⟩
theorem copyRegex_size (b c d : Reg q) (i : Position c) (j : Position d) :
    regSize (copyRegex b c d i j) ≤ regSize b+(4^((regSize c+1)*(regSize d+1)))*(2*q+5)+1 := by
  have limit (r : Reg q) : (positions r).length ≤ regSize r+1 := by simpa using positionNFA_card r
  have count := Nat.mul_le_mul (limit c) (limit d)
  have bound := expanded_size (edges (synchronousEdge c d)) (2*q+5) (fun x y => by have := edges_size (synchronousEdge c d) x y; omega)
    (statePairs c d) (startPosition c,startPosition d) (i,j)
  rw [statePairs_size] at bound
  have exp := Nat.mul_le_mul_right (2*q+5) (Nat.pow_le_pow_right (show 0 < 4 by decide) count)
  change regSize b+regSize (expand _ _ _ _)+1 ≤ _
  omega
theorem square_iff_repetition (p : Branch q) (w : Word q) :
    squareCase p.first.matches' p.copy.matches' (positionNFA p.middle) (positionNFA p.last) w ↔
      ∃ i : Position p.middle,i∈(positionNFA p.middle).accept ∧ ∃ j : Position p.last,
        RepeatedBlock p.first (copyRegex p.copy p.middle p.last i j) (continuation p.last j) 2 w := by
  constructor
  · rintro ⟨i,fin,j,a,t,d,left,copy,last,eq⟩
    have right : d∈(continuation p.last j).matches' := by
      simpa using (positionNFA_acceptsFrom p.last {j} d).mp last
    exact ⟨i,fin,j,a,t,d,left,(copyRegex_correct ..).mpr copy,right,by simpa [List.append_assoc] using eq⟩
  · rintro ⟨i,fin,j,a,t,d,left,copy,last,eq⟩
    exact ⟨i,fin,j,a,t,d,left,(copyRegex_correct ..).mp copy,(positionNFA_acceptsFrom p.last {j} d).mpr ⟨j,rfl,last⟩,
      by simpa [List.append_assoc] using eq⟩
end BackreferenceMatching
end

-- BackreferenceMatching.AdjacentCopyMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem adjacent_correct (A E D : Reg q) (w : Word q) : adjacentBit A E D w=true ↔ RepeatedBlock A E D 2 w :=
  decide_records_iff A E D 1 (by decide) w _ _ _ _
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.BoundaryHistories
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {α σ : Type}
@[simp] theorem back_append (δ : α → σ → σ) (u v : List α) (z : σ) : back δ (u++v) z=back δ u (back δ v z) := by
  induction u <;> simp [back, *]
variable {m : ℕ}
end BackreferenceMatching.SubstringIndex.BoundaryHistory
end

-- BackreferenceMatching.DecoratedSuffixes
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {m q : ℕ}
@[simp] theorem weave_length (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) :
    (weave δ w z).length=2*w.length+1 := by
  induction w <;> simp [weave, *] <;> omega
end BackreferenceMatching.SubstringIndex.BoundaryHistory
end

-- BackreferenceMatching.DecoratedOccurrences
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {q m : ℕ}
theorem weave_take (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (k : ℕ) :
    (weave δ w z).take (2*k+1)=weave δ (w.take k) (back δ (w.drop k) z) := by
  induction k generalizing w with
  | zero => cases w <;> rfl
  | succ k ih =>
    cases w with
    | nil => simp [weave,back]
    | cons a w =>
      have joined : back δ (w.take k) (back δ (w.drop k) z)=back δ w z := by rw [←back_append,List.take_append_drop]
      rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega]
      simp [weave,back,ih,joined]
theorem joint_injection (δ : Fin q → Fin m → Fin m) (a b : Word q) (u v : Fin m) :
    weave δ a u=weave δ b v ↔ a=b ∧ u=v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [weave,Fin.ext_iff]
    | cons c b => simp [weave]
  | cons x a ih =>
    cases b with
    | nil => simp [weave]
    | cons y b =>
      simp only [weave,List.cons.injEq,Nat.add_left_cancel_iff,ih]
      constructor
      · rintro ⟨_,same,e,h⟩; exact ⟨⟨Fin.ext same,e⟩,h⟩
      · rintro ⟨⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩
theorem prefix_take_iff {β : Type} (a b : List β) : a <+: b ↔ b.take a.length=a := by
  constructor
  · rintro ⟨c,rfl⟩; exact List.take_left
  · intro h; exact ⟨b.drop a.length, (congrArg (·++b.drop a.length) h.symm).trans (List.take_append_drop a.length b)⟩
theorem virtual_prefix_iff (δ : Fin q → Fin m → Fin m) (w t : Word q) (u v : Fin m) :
    weave δ t u <+: weave δ w v ↔ w.take t.length=t ∧ back δ (w.drop t.length) v=u := by
  rw [prefix_take_iff,weave_length,weave_take,joint_injection]
@[simp] theorem decorate_values (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) :
    (decorate δ w z).map Fin.val=weave δ w z := by induction w <;> simp [weave,decorate,colour,letter, *]
@[simp] theorem decorate_length (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) :
    (decorate δ w z).length=2*w.length+1 := by simpa only [List.length_map,weave_length] using congrArg List.length (decorate_values δ w z)
theorem drop_boundary (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) {j : ℕ} (jf : j ≤ w.length) :
    (decorate δ w z).drop (2*j)=decorate δ (w.drop j) z := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    cases w with
    | nil => simp at jf
    | cons a w =>
      rw [show 2*(j+1)=2*j+1+1 by omega]
      simpa [decorate] using ih w (by simpa using jf)
theorem even_match (δ : Fin q → Fin m → Fin m) (w t : Word q) (z u : Fin m) {j : ℕ} (jf : j ≤ w.length) :
    weave δ t u <+: ((decorate δ w z).drop (2*j)).map Fin.val ↔
      slice w j t.length=t ∧ back δ (w.drop (j+t.length)) z=u := by
  rw [drop_boundary δ w z jf,decorate_values,virtual_prefix_iff]
  simp [slice,List.drop_drop,Nat.add_comm]
end BackreferenceMatching.SubstringIndex.BoundaryHistory
end

-- BackreferenceMatching.OrderedPrefixRange
section
namespace BackreferenceMatching.SubstringIndex.LabelSearch
theorem boundary_le (ok : ℕ → Bool) (n : ℕ) : boundary ok n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [boundary]; split <;> omega
theorem initial_segment (ok : ℕ → Bool) (n : ℕ) (closed : ∀ i j,i ≤ j → j < n → ok j=true → ok i=true) :
    ∀ i,i < n → (i < boundary ok n ↔ ok i=true) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i inside
    by_cases last : ok n=true
    · rw [boundary,if_pos last]
      exact ⟨fun _ => closed i n (by omega) (by omega) last,fun _ => inside⟩
    · rw [boundary,if_neg last]
      by_cases endPos : i=n
      · subst i
        have cap := boundary_le ok n
        simp [last,show ¬n < boundary ok n by omega]
      · exact ih (fun i j ij jf hit => closed i j ij (by omega) hit) i (by omega)
variable {α : Type} [LinearOrder α]
theorem take_mono (k : ℕ) {a b : List α} (le : a ≤ b) : a.take k ≤ b.take k := by
  rcases le.lt_or_eq with comp|rfl
  · rcases (lex_cut a b k).mp comp with lt|⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  · rfl
theorem bounds_correct {N : ℕ} (suffixes : ℕ → List α) (pat : List α)
    (ordered : ∀ i j,i ≤ j → j < N → suffixes i ≤ suffixes j) {i : ℕ} (valid : i < N) :
    let r := Bounds N suffixes pat
    r.1 ≤ i ∧ i < r.2 ↔ pat <+: suffixes i := by
  let lt := fun j => decide ((suffixes j).take pat.length < pat)
  let le := fun j => decide ((suffixes j).take pat.length ≤ pat)
  have L := initial_segment lt N (by
    intro a b ab bf hit
    exact decide_eq_true ((take_mono _ (ordered _ _ ab bf)).trans_lt (of_decide_eq_true hit))) i valid
  have R := initial_segment le N (by
    intro a b ab bf hit
    exact decide_eq_true ((take_mono _ (ordered _ _ ab bf)).trans (of_decide_eq_true hit))) i valid
  change (_ ≤ i ∧ i < _) ↔ _
  have low : boundary lt N ≤ i ↔ pat ≤ (suffixes i).take pat.length := by
    rw [←not_lt,←not_lt,L]; simp [lt]
  change boundary lt N ≤ i ∧ i < boundary le N ↔ _
  rw [low,R]
  simp only [le,decide_eq_true_eq]
  constructor
  · rintro ⟨l,h⟩; exact ⟨(suffixes i).drop pat.length,(congrArg (·++(suffixes i).drop pat.length) (le_antisymm h l).symm).trans (List.take_append_drop _ _)⟩
  · rintro ⟨t,eq⟩
    have atKey : (suffixes i).take pat.length=pat := by rw [←eq,List.take_left]
    exact ⟨atKey.ge,atKey.le⟩
end BackreferenceMatching.SubstringIndex.LabelSearch
end

-- BackreferenceMatching.WaveletRanges
section
namespace BackreferenceMatching.SubstringIndex.Wavelet
@[simp] theorem low_append (p : ℕ) (a b : List ℕ) : low p (a++b)=low p a++low p b := by simp [low]
@[simp] theorem high_append (p : ℕ) (a b : List ℕ) : high p (a++b)=high p a++high p b := by simp [high]
theorem lengths (p : ℕ) (w : List ℕ) : (low p w).length+(high p w).length=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases test : a < p
    · simpa [low,high,test,Nat.not_le.mpr test,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg Nat.succ ih
    · simpa [low,high,test,Nat.le_of_not_gt test,Nat.add_assoc] using congrArg Nat.succ ih
theorem rearrange_fits {p : ℕ} (w : List ℕ) (bounded : ∀ z∈w,z < p+p) : ∀ z∈rearrange p w,z < p := by
  simp only [rearrange,List.mem_append,low,high,List.mem_filter,List.mem_map,decide_eq_true_eq]
  rintro z (⟨_,h⟩|⟨v,⟨inW,nonzero⟩,rfl⟩)
  · exact h
  · have := bounded _ inW; omega
def lessCount (w : List ℕ) (y : ℕ) := w.countP (· < y)
theorem less_low (p y : ℕ) (inside : y < p) (w : List ℕ) : lessCount w y=lessCount (low p w) y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases fits : a < p
    · simp [lessCount,low,List.countP_cons,fits] at ih ⊢; omega
    · have out : ¬a < y := by omega
      simp [lessCount,low,List.countP_cons,fits,out] at ih ⊢; omega
theorem less_high (p y : ℕ) (large : p ≤ y) (w : List ℕ) :
    lessCount w y=(low p w).length+lessCount (high p w) (y-p) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases below : a < p
    · have ay := below.trans_le large
      simp [lessCount,low,high,List.countP_cons,below,Nat.not_le.mpr below,ay] at ih ⊢; omega
    · have same : a-p < y-p ↔ a < y := by omega
      simp [lessCount,low,high,List.countP_cons,below,Nat.le_of_not_gt below,same] at ih ⊢; omega
theorem below_correct (h : ℕ) (u w v : List ℕ) (y : ℕ) (fits : ∀ z∈u++w++v,z < 2^h) :
    below h (u++w++v) u.length (u.length+w.length) y=lessCount w y := by
  induction h generalizing u w v y with
  | zero =>
    by_cases eq : y=0
    · simp [below,eq,lessCount]
    · simp only [below,if_neg eq,Nat.add_sub_cancel_left,lessCount]
      symm
      apply List.countP_eq_length.mpr
      intro z hz
      have bound := fits z (by simp [hz])
      simp only [pow_zero] at bound
      simp only [decide_eq_true_eq]
      omega
  | succ h ih =>
    let p := 2^h
    let all := u++w++v
    have fence : ∀ z∈rearrange p all,z < 2^h := rearrange_fits all (by simpa [all,p,pow_succ,Nat.mul_two] using fits)
    have za : zeros p all u.length=(low p u).length := by simp [zeros,all,List.append_assoc]
    have zb : zeros p all (u.length+w.length)=(low p u).length+(low p w).length := by
      change (low p (all.take (u.length+w.length))).length=_
      rw [←List.length_append,show all=(u++w)++v from rfl,List.take_left,low_append,List.length_append]
    have l := lengths p u
    have m := lengths p w
    change (if y < p then _ else _)=_
    by_cases small : y < p
    · rw [if_pos small]
      change below h (rearrange p all) (zeros p all u.length) (zeros p all (u.length+w.length)) y=_
      rw [za,zb]
      have decomp : rearrange p all=(low p u++low p w)++(low p v++high p all) := by simp [rearrange,all,List.append_assoc]
      rw [decomp,ih _ _ _ _ (by rwa [←decomp]),←less_low p y small]
    · rw [if_neg small]
      change zeros p all (u.length+w.length)-zeros p all u.length+
        below h (rearrange p all) ((low p all).length+(u.length-zeros p all u.length))
        ((low p all).length+(u.length+w.length-zeros p all (u.length+w.length))) (y-p)=_
      rw [za,zb]
      let lowerPart := low p all++high p u
      have decomp : rearrange p all=(lowerPart++high p w)++high p v := by simp [lowerPart,rearrange,all,List.append_assoc]
      have start : (low p all).length+(u.length-(low p u).length)=lowerPart.length := by simp only [lowerPart,List.length_append]; omega
      have stop : (low p all).length+(u.length+w.length-((low p u).length+(low p w).length))=lowerPart.length+(high p w).length := by
        simp only [lowerPart,List.length_append]; omega
      rw [decomp,start,stop,ih _ _ _ _ (by rwa [←decomp]),less_high p y (Nat.le_of_not_gt small) w]
      omega
theorem crossing {a b : ℕ} (ab : a ≤ b) (w : List ℕ) :
    lessCount w a < lessCount w b ↔ ∃ z∈w,a ≤ z ∧ z < b := by
  induction w with
  | nil => simp [lessCount]
  | cons z w ih =>
    by_cases lo : z < a
    · have hi := lo.trans_le ab
      simp [lessCount,List.countP_cons,lo,hi,Nat.not_le.mpr lo] at ih ⊢
      tauto
    · by_cases hi : z < b
      · have mono : lessCount w a ≤ lessCount w b := List.countP_mono_left (fun t _ ht => by simpa using (show t < b from (of_decide_eq_true ht).trans_le ab))
        simp [lessCount,List.countP_cons,lo,hi,Nat.le_of_not_gt lo] at mono ⊢
        omega
      · simp [lessCount,List.countP_cons,lo,hi] at ih ⊢
        tauto
end BackreferenceMatching.SubstringIndex.Wavelet
end

-- BackreferenceMatching.RectangleQueries
section
namespace BackreferenceMatching.SubstringIndex.Wavelet
theorem below_slice (h : ℕ) (w : List ℕ) (a b y : ℕ) (ab : a ≤ b) (bf : b ≤ w.length) (words : ∀ j∈w,j < 2^h) :
    below h w a b y=lessCount (slice w a (b-a)) y := by
  let u := w.take a
  let s := slice w a (b-a)
  let v := w.drop b
  have split : u++s++v=w := by
    have dropEq : (w.drop a).drop (b-a)=v := by simp [v,List.drop_drop,show a+(b-a)=b by omega]
    dsimp only [u,s,slice]
    rw [List.append_assoc,←dropEq,List.take_append_drop,List.take_append_drop]
  have left : u.length=a := by simp [u,Nat.min_eq_left (ab.trans bf)]
  have part : s.length=b-a := by simp [s,slice,Nat.min_eq_left (show b-a ≤ w.length-a by omega)]
  have right : u.length+s.length=b := by omega
  have result := below_correct h u s v y (by rwa [split])
  simpa only [split,left,right,show a+s.length=b by omega] using result
theorem live_slice {α : Type} [DecidableEq α] (w : List α) {a b : ℕ} (ab : a ≤ b) (bf : b ≤ w.length) (x : α) :
    x∈slice w a (b-a) ↔ ∃ j : Fin w.length,a ≤ j.val ∧ j.val < b ∧ w[j.val]=x := by
  constructor
  · intro mem
    obtain ⟨i,lim,eq⟩ := List.mem_iff_getElem.mp mem
    simp only [slice,List.length_take,List.length_drop,lt_min_iff] at lim
    refine ⟨⟨a+i,by omega⟩,show a ≤ a+i by omega,show a+i < b by omega,?_⟩
    simpa [slice] using eq
  · rintro ⟨j,lo,hi,eq⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨j.val-a,by simp [slice,lt_min_iff]; omega,?_⟩
    simpa [slice,show a+(j.val-a)=j.val by omega] using eq
theorem rectangle_iff (h : ℕ) (w : List ℕ) (a b u v : ℕ) (ab : a ≤ b) (bf : b ≤ w.length) (uv : u ≤ v) (words : ∀ j∈w,j < 2^h) :
    rectangle h w a b u v=true ↔ ∃ j : Fin w.length,a ≤ j.val ∧ j.val < b ∧ u ≤ w[j.val] ∧ w[j.val] < v := by
  simp only [rectangle,decide_eq_true_eq,below_slice h w _ _ _ ab bf words,crossing uv]
  constructor
  · rintro ⟨z,hz,lo,hi⟩
    obtain ⟨j,left,right,eq⟩ := (live_slice w ab bf z).mp hz
    exact ⟨j,left,right,eq ▸ lo,eq ▸ hi⟩
  · rintro ⟨j,left,right,lo,hi⟩
    exact ⟨w[j.val],(live_slice w ab bf _).mpr ⟨j,left,right,rfl⟩,lo,hi⟩
end BackreferenceMatching.SubstringIndex.Wavelet
end

-- BackreferenceMatching.WeightedGroups
section
namespace BackreferenceMatching.SubstringIndex
theorem mass_succ (key size : ℕ → ℕ) (i color : ℕ) :
    groupMass key size (i+1) color=groupMass key size i color+(if key i=color then size i else 0) := by
  simp only [groupMass,Finset.sum_range_succ]
theorem mass_mono (key size : ℕ → ℕ) (color : ℕ) {i j : ℕ} (le : i ≤ j) :
    groupMass key size i color ≤ groupMass key size j color := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [mass_succ]; omega)
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.LayerGapIntervals
section
namespace BackreferenceMatching.SubstringIndex.LayerGap
open BoundaryHistory
variable {α : Type}
def point (δ : α → ℕ → ℕ) (m terminal : ℕ) : List α → (ℕ → ℕ) → ℕ → ℕ
  | [],pos,_ => pos terminal
  | _::_,pos,0 => pos terminal
  | a::w,pos,j+1 => point δ m terminal w (descend δ m terminal a w pos) j
def band (pos size : ℕ → ℕ) (c j : ℕ) := pos c ≤ j ∧ j < pos c+size c
def separate (pos size : ℕ → ℕ) (m : ℕ) := ∀ c < m,∀ d < m,∀ j,band pos size c j → band pos size d j → c=d
theorem child_inside (δ : α → ℕ → ℕ) {m v : ℕ} (terminal : ℕ) (a : α) (w : List α) (pos : ℕ → ℕ) (vFit : v < m)
    {j : ℕ} (member : band (descend δ m terminal a w pos) (weight δ m terminal w) v j) :
    band pos (weight δ m terminal (a::w)) (δ a v) j := by
  have upto := mass_mono (δ a) (weight δ m terminal w) (δ a v) (show v+1 ≤ m from vFit)
  rw [mass_succ,if_pos rfl] at upto
  unfold band descend at member
  unfold band weight
  omega
theorem child_separate (δ : α → ℕ → ℕ) {m : ℕ} (terminal : ℕ) (a : α) (w : List α) (pos : ℕ → ℕ)
    (maps : ∀ v < m, δ a v < m) (disjoint : separate pos (weight δ m terminal (a::w)) m) :
    separate (descend δ m terminal a w pos) (weight δ m terminal w) m := by
  intro c cf d df j left right
  have parent := disjoint _ (maps _ cf) _ (maps _ df) _ (child_inside _ _ _ _ _ cf left) (child_inside _ _ _ _ _ df right)
  unfold band descend at left right
  rw [←parent] at right
  rcases lt_trichotomy c d with lt|eq|gt
  · have past := mass_mono (δ a) (weight δ m terminal w) (δ a c) (show c+1 ≤ d from lt)
    rw [mass_succ,if_pos rfl] at past
    omega
  · exact eq
  · have past := mass_mono (δ a) (weight δ m terminal w) (δ a c) (show d+1 ≤ c from gt)
    rw [mass_succ,if_pos parent.symm] at past
    omega
theorem back_fits {m : ℕ} {δ : α → ℕ → ℕ} (maps : ∀ a v,v < m → δ a v < m) (w : List α) {terminal : ℕ} (tf : terminal < m) :
    back δ w terminal < m := by induction w <;> simp [back,tf, *]
theorem owns (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) (j : ℕ) (inside : j ≤ w.length)
    (tf : terminal < m) (maps : ∀ a v,v < m → δ a v < m) :
    band pos (weight δ m terminal w) (back δ (w.take j) terminal) (point δ m terminal w pos j) := by
  induction w generalizing pos j with
  | nil => simp [band,weight,pointWeight,back,point]
  | cons a w ih =>
    cases j with
    | zero => simp [band,weight,pointWeight,back,point]
    | succ j =>
      exact child_inside _ _ _ _ _ (back_fits maps (w.take j) tf) (ih _ j (by simpa using inside))
theorem child_excludes_point (δ : α → ℕ → ℕ) {m : ℕ} (terminal : ℕ) (a : α) (w : List α) (pos : ℕ → ℕ)
    (tf : terminal < m) (maps : ∀ a v,v < m → δ a v < m)
    (disjoint : separate pos (weight δ m terminal (a::w)) m) {c : ℕ} (cf : c < m) :
    ¬band (descend δ m terminal a w pos) (weight δ m terminal w) c (pos terminal) := by
  intro child
  have here := owns δ m terminal (a::w) pos 0 (by omega) tf maps
  have same := disjoint terminal tf _ (maps a c cf) _ here (child_inside _ _ _ _ _ cf child)
  unfold band descend at child
  rw [←same] at child
  simp [pointWeight] at child
  omega
/-- Test against the precomputed interval at layer x. -/
def inLayer (δ : α → ℕ → ℕ) (m terminal : ℕ) : List α → (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop
  | w,pos,0,c,j => band pos (weight δ m terminal w) c j
  | [],_,_+1,_,_ => False
  | a::w,pos,x+1,c,j => inLayer δ m terminal w (descend δ m terminal a w pos) x c j
theorem ancestor (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) (x c j : ℕ)
    (cf : c < m) (maps : ∀ a v,v < m → δ a v < m) (inside : inLayer δ m terminal w pos x c j) :
    ∃ v,v < m ∧ band pos (weight δ m terminal w) v j := by
  induction x generalizing w pos with
  | zero => exact ⟨c,cf,by simpa only [inLayer] using inside⟩
  | succ x ih =>
    cases w with
    | nil => exact inside.elim
    | cons a w =>
      obtain ⟨v,vf,member⟩ := ih w (descend δ m terminal a w pos) inside
      exact ⟨δ a v,maps a v vf,child_inside _ _ _ _ _ vf member⟩
theorem interval_correct (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) (x c j : ℕ)
    (xf : x ≤ w.length) (jf : j ≤ w.length) (cf : c < m) (tf : terminal < m) (maps : ∀ a v,v < m → δ a v < m)
    (disjoint : separate pos (weight δ m terminal w) m) :
    inLayer δ m terminal w pos x c (point δ m terminal w pos j) ↔ x ≤ j ∧ back δ (slice w x (j-x)) terminal=c := by
  induction x generalizing w pos j with
  | zero =>
    simp only [inLayer,slice,List.drop_zero,Nat.sub_zero,Nat.zero_le,true_and]
    have member := owns δ m terminal w pos j jf tf maps
    exact ⟨fun h => disjoint _ (back_fits maps _ tf) _ cf _ member h,fun eq => eq ▸ member⟩
  | succ x ih =>
    cases w with
    | nil => simp at xf
    | cons a w =>
      cases j with
      | zero =>
        simp only [show ¬x+1 ≤ 0 by omega, false_and, iff_false, inLayer, point]
        intro hit
        obtain ⟨v,vf,member⟩ := ancestor _ _ _ _ _ _ _ _ cf maps hit
        exact child_excludes_point δ terminal a w pos tf maps disjoint vf member
      | succ j =>
        simpa only [inLayer,point,Nat.succ_le_succ_iff,slice,List.drop_succ_cons,Nat.succ_sub_succ_eq_sub] using
          ih w (descend δ m terminal a w pos) j (by simpa using xf) (by simpa using jf) (child_separate δ terminal a w pos (maps a) disjoint)
end BackreferenceMatching.SubstringIndex.LayerGap
end

-- BackreferenceMatching.LayerGapRanks
section
namespace BackreferenceMatching.SubstringIndex.LayerGap
variable {α : Type}
theorem sum_group_masses (key size : ℕ → ℕ) (m n : ℕ) (keys : ∀ j < n,key j < m) :
    ∑ c∈Finset.range m,groupMass key size n c=∑ j∈Finset.range n,size j := by
  unfold groupMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [(Finset.mem_range.mp hj |> keys j)]
theorem weight_total (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (tf : terminal < m)
    (maps : ∀ a v,v < m → δ a v < m) : ∑ c∈Finset.range m,weight δ m terminal w c=w.length+1 := by
  have one : ∑ c∈Finset.range m,pointWeight terminal c=1 := by simp [pointWeight,tf]
  induction w with
  | nil => exact one
  | cons a w ih =>
    simp only [weight,Finset.sum_add_distrib,one,sum_group_masses _ _ _ _ (maps a),ih,List.length_cons]
    omega
theorem offset_mono (size : ℕ → ℕ) {i j : ℕ} (le : i ≤ j) : rootOffset size i ≤ rootOffset size j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by simp [rootOffset,Finset.sum_range_succ])
theorem root_separate (size : ℕ → ℕ) (m : ℕ) : separate (rootOffset size) size m := by
  intro c _ d _ j left right
  unfold band at left right
  rcases lt_trichotomy c d with lt|eq|gt
  · have high := offset_mono size (show c+1 ≤ d from lt)
    rw [rootOffset,Finset.sum_range_succ] at high
    change rootOffset size c+size c ≤ rootOffset size d at high
    omega
  · exact eq
  · have high := offset_mono size (show d+1 ≤ c from gt)
    rw [rootOffset,Finset.sum_range_succ] at high
    change rootOffset size d+size d ≤ rootOffset size c at high
    omega
def endpointRank (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) :=
  point δ m terminal w (rootOffset (weight δ m terminal w))
theorem rank_bounded (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (j : ℕ) (jf : j ≤ w.length) (tf : terminal < m)
    (maps : ∀ a v,v < m → δ a v < m) : endpointRank δ m terminal w j ≤ w.length := by
  let c := BoundaryHistory.back δ (w.take j) terminal
  let size := weight δ m terminal w
  have member := owns δ m terminal w (rootOffset size) j jf tf maps
  have upper : endpointRank δ m terminal w j < rootOffset size c+size c := member.2
  have lim := offset_mono size (show c+1 ≤ m from back_fits maps (w.take j) tf)
  change (∑ u∈Finset.range (c+1),size u) ≤ rootOffset size m at lim
  rw [Finset.sum_range_succ] at lim
  change rootOffset size c+size c ≤ rootOffset size m at lim
  have total : rootOffset size m=w.length+1 := weight_total δ m terminal w tf maps
  omega
/-- The stored begin and end of the residual class at a given text boundary. -/
def bounds (δ : α → ℕ → ℕ) (m terminal : ℕ) : List α → (ℕ → ℕ) → ℕ → ℕ → ℕ × ℕ
  | w,pos,0,c => (pos c,pos c+weight δ m terminal w c)
  | [],_,_+1,_ => (0,0)
  | a::w,pos,x+1,c => bounds δ m terminal w (descend δ m terminal a w pos) x c
theorem bounds_spec (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) (x c j : ℕ) :
    let interval := bounds δ m terminal w pos x c
    inLayer δ m terminal w pos x c j ↔ interval.1 ≤ j ∧ j < interval.2 := by
  induction x generalizing w pos with
  | zero => simp [bounds,inLayer,band]
  | succ x ih => cases w with
    | nil => simp [bounds,inLayer]
    | cons a w => exact ih _ _
theorem rank_interval (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) {x c j : ℕ}
    (xf : x ≤ w.length) (jf : j ≤ w.length) (cf : c < m) (tf : terminal < m) (maps : ∀ a v,v < m → δ a v < m) :
    let band := bounds δ m terminal w (rootOffset (weight δ m terminal w)) x c
    band.1 ≤ endpointRank δ m terminal w j ∧ endpointRank δ m terminal w j < band.2 ↔
      x ≤ j ∧ BoundaryHistory.back δ (slice w x (j-x)) terminal=c := by
  intro band
  exact (bounds_spec ..).symm.trans (interval_correct _ _ _ _ _ _ _ _ xf jf cf tf maps (root_separate _ _))
end BackreferenceMatching.SubstringIndex.LayerGap
end

-- BackreferenceMatching.LayerGapTables
section
namespace BackreferenceMatching.SubstringIndex.LayerGap
variable {α : Type}
theorem positions_step (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) {x : ℕ} (f : x < w.length) :
    positionsAt δ m terminal w pos (x+1)=descend δ m terminal w[x] (w.drop (x+1)) (positionsAt δ m terminal w pos x) := by
  induction x generalizing w pos with
  | zero => cases w with
    | nil => simp at f
    | cons a w => simp [positionsAt]
  | succ x ih => cases w with
    | nil => simp at f
    | cons a w => exact ih w _ (by simpa using f)
theorem positions_bounds (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) {x : ℕ} (xf : x ≤ w.length) (c : ℕ) :
    let l := positionsAt δ m terminal w pos x c
    bounds δ m terminal w pos x c=(l,l+weight δ m terminal (w.drop x) c) := by
  induction x generalizing w pos with
  | zero => simp [bounds,positionsAt]
  | succ x ih => cases w with
    | nil => simp at xf
    | cons a w => exact ih w _ (by simpa using xf)
theorem positions_point (δ : α → ℕ → ℕ) (m terminal : ℕ) (w : List α) (pos : ℕ → ℕ) {j : ℕ} (jf : j ≤ w.length) :
    point δ m terminal w pos j=positionsAt δ m terminal w pos j terminal := by
  induction j generalizing w pos with
  | zero => cases w <;> rfl
  | succ j ih => cases w with
    | nil => simp at jf
    | cons a w => exact ih w _ (by simpa using jf)
theorem widths_step (δ : α → ℕ → ℕ) (m f : ℕ) (w : List α) {x : ℕ} (active : x < w.length) (c : ℕ) :
    widths δ m f w x c=pointWeight f c+groupMass (δ w[x]) (widths δ m f w (x+1)) m c := by
  unfold widths
  rw [List.drop_eq_getElem_cons active]
  rfl
theorem begin_bounded (δ : α → ℕ → ℕ) (m f : ℕ) (w : List α) {x : ℕ} (xf : x ≤ w.length) (ff : f < m)
    (maps : ∀ a v,v < m → δ a v < m) : ∀ c < m,startsAt δ m f w x c+widths δ m f w x c ≤ w.length+1 := by
  induction x with
  | zero =>
    intro c cf
    let size := weight δ m f w
    have hi := offset_mono size (show c+1 ≤ m from cf)
    change (∑ v∈Finset.range (c+1),size v) ≤ rootOffset size m at hi
    rw [Finset.sum_range_succ] at hi
    have tot : rootOffset size m=w.length+1 := weight_total _ _ _ _ ff maps
    rw [tot] at hi
    simpa [startsAt,positionsAt,widths,rootOffset,size] using hi
  | succ x ih =>
    intro c cf
    have live : x < w.length := xf
    have parent := ih (by omega) _ (maps w[x] c cf)
    rw [widths_step _ _ _ _ live] at parent
    have compare := mass_mono (δ w[x]) (widths δ m f w (x+1)) (δ w[x] c) (show c+1 ≤ m from cf)
    rw [mass_succ,if_pos rfl] at compare
    change positionsAt _ _ _ _ _ (x+1) c+_ ≤ _
    rw [positions_step _ _ _ _ _ live]
    change startsAt δ m f w x (δ w[x] c)+pointWeight f (δ w[x] c)+groupMass (δ w[x]) (widths δ m f w (x+1)) c (δ w[x] c)+widths δ m f w (x+1) c ≤ _
    omega
theorem tabular_gap (δ : α → ℕ → ℕ) (m f : ℕ) (w : List α) {x j c : ℕ} (xf : x ≤ w.length) (jf : j ≤ w.length)
    (cf : c < m) (ff : f < m) (maps : ∀ a v,v < m → δ a v < m) :
    let a := startsAt δ m f w x c
    let y := startsAt δ m f w j f
    a ≤ y ∧ y < a+widths δ m f w x c ↔ x ≤ j ∧ BoundaryHistory.back δ (slice w x (j-x)) f=c := by
  intro a y
  have h := rank_interval δ m f w xf jf cf ff maps
  unfold endpointRank at h
  rw [positions_bounds _ _ _ _ _ xf,positions_point _ _ _ _ _ jf] at h
  exact h
end BackreferenceMatching.SubstringIndex.LayerGap
end

-- BackreferenceMatching.SuffixRectangles
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries
open BoundaryHistory
variable {q m : ℕ}
theorem value_order {q : ℕ} (a b : Word q) : a.map Fin.val < b.map Fin.val ↔ a < b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons u a ih =>
    cases b with
    | nil => simp
    | cons v b => simp [List.cons_lt_cons_iff,Fin.ext_iff,ih]
theorem label_sorted {Q : ℕ} (w : Word Q) {a b : ℕ} (ab : a ≤ b) (bf : b < w.length+1) : label w a ≤ label w b := by
  have s := start_sorted w ab (show b ≤ w.length from Nat.le_of_lt_succ bf)
  rcases s.lt_or_eq with lt|eq
  · exact ((value_order _ _).mpr lt).le
  · exact (congrArg (List.map Fin.val) eq).le
theorem boundary_mono (f g : ℕ → Bool) (n : ℕ) (imp : ∀ j < n,f j=true → g j=true) :
    LabelSearch.boundary f n ≤ LabelSearch.boundary g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlier := ih (fun j jf h => imp _ (by omega) h)
    have fit := LabelSearch.boundary_le f n
    simp only [LabelSearch.boundary]
    by_cases fst : f n=true
    · simp [fst,imp _ (by omega) fst]
    · by_cases snd : g n=true <;> simp [fst,snd] <;> omega
theorem pointRow_length {Q : ℕ} (w : Word Q) (n : ℕ) (pos : ℕ → ℕ) : (pointRow w n pos).length=w.length+1 := by simp [pointRow]
theorem hit_rectangle_iff (δ : Fin q → Fin m → Fin m) (z : Fin m) (C : Fin q → ℕ → ℕ) (M f : ℕ)
    (w t : Word q) {x c : ℕ} (u : Fin m) (xf : x ≤ w.length) (cf : c < M) (ff : f < M) (maps : ∀ a v,v < M → C a v < M) :
    hitRectangle δ z C M f w t x c u=true ↔
      ∃ j,j ≤ w.length ∧ x ≤ j ∧ back C (slice w x (j-x)) f=c ∧
        slice w j t.length=t ∧ back δ (w.drop (j+t.length)) z=u := by
  let a := decorate δ w z
  let N := a.length+1
  let pat := weave δ t u
  let s := LabelSearch.Bounds N (label a) pat
  let pos := fun j => LayerGap.startsAt C M f w j f
  let coords := pointRow a w.length pos
  let low := LayerGap.startsAt C M f w x c
  let last := low+LayerGap.widths C M f w x c
  have length : a.length=2*w.length+1 := decorate_length .. 
  have slots : coords.length=N := pointRow_length .. 
  have lim : last ≤ w.length+1 := LayerGap.begin_bounded C M f w xf ff maps c cf
  have yBounds (j : ℕ) (jf : j ≤ w.length) : pos j ≤ w.length := by
    have h := LayerGap.rank_bounded C M f w j jf ff maps
    simpa only [pos,LayerGap.startsAt,LayerGap.endpointRank,LayerGap.positions_point _ _ _ _ _ jf] using h
  have val (r : Fin coords.length) :
      coords[r.val]=gapCoordinate w.length pos (startAt a r.val) := by simp only [coords,pointRow,List.getElem_ofFn]
  have contained {k : ℕ} (kf : k < N) : s.1 ≤ k ∧ k < s.2 ↔ pat <+: label a k :=
    LabelSearch.bounds_correct (label a) pat (fun _ _ h kf => label_sorted a h kf) kf
  have order : s.1 ≤ s.2 := by
    dsimp only [s,LabelSearch.Bounds]
    apply boundary_mono
    intro j _ h
    exact decide_eq_true ((show (label a j).take pat.length < pat from of_decide_eq_true h).le)
  have upper : s.2 ≤ coords.length := by
    rw [slots]; dsimp only [s,LabelSearch.Bounds]; apply LabelSearch.boundary_le
  have depth := Nat.lt_log2_self (n := w.length+1)
  have words (v : ℕ) (mem : v∈coords) : v < 2^((w.length+1).log2+1) := by
    obtain ⟨r,eq⟩ := List.mem_iff_get.mp mem
    have same := val r
    change coords[r.val]=v at eq
    rw [←eq,same]
    have maxStart := start_fits a r.val
    unfold gapCoordinate
    split
    · exact (yBounds _ (by omega)).trans_lt (by omega)
    · exact depth
  change Wavelet.rectangle _ coords s.1 s.2 low last=true ↔ _
  rw [Wavelet.rectangle_iff _ coords _ _ _ _ order upper (show low ≤ last by dsimp [last];omega) words]
  constructor
  · rintro ⟨r,left,right,leftY,rightY⟩
    let k := startAt a r.val
    have fits := start_fits a r.val
    change k ≤ a.length at fits
    rw [val] at leftY rightY
    by_cases even : k%2=0
    · let j := k/2
      have jf : j ≤ w.length := by dsimp [j]; omega
      have twice : 2*j=k := by dsimp [j]; omega
      have prefixMatch := (contained (k := r.val) (by rw [←slots]; exact r.isLt)).mp ⟨left,right⟩
      change weave δ t u <+: (a.drop k).map Fin.val at prefixMatch
      rw [←twice] at prefixMatch
      have copy := (even_match δ w t z u jf).mp prefixMatch
      have yr : low ≤ pos j ∧ pos j < last := by
        exact ⟨by simpa [gapCoordinate,even,k,j] using leftY,by simpa [gapCoordinate,even,k,j] using rightY⟩
      have gap := (LayerGap.tabular_gap C M f w xf jf cf ff maps).mp yr
      exact ⟨j,jf,gap.1,gap.2,copy⟩
    · have outside : w.length+1 < last := by simpa [gapCoordinate,even,k] using rightY
      omega
  · rintro ⟨j,jf,after,gap,copy,suffix⟩
    have inside : 2*j ≤ a.length := by omega
    let k := rankOfStart a (2*j)
    have kf : k < N := Nat.lt_succ_of_le (rank_fits a _)
    let r : Fin coords.length := ⟨k,by rwa [slots]⟩
    have rebound : startAt a k=2*j := start_rank a inside
    have yes := (even_match δ w t z u jf).mpr ⟨copy,suffix⟩
    have primary : pat <+: label a k := by simpa [label,rebound,a,pat] using yes
    have xs := (contained kf).mpr primary
    have ys := (LayerGap.tabular_gap C M f w xf jf cf ff maps).mpr ⟨after,gap⟩
    have entry : coords[r.val]=pos j := by rw [val]; change gapCoordinate w.length pos (startAt a k)=_; simp [rebound,gapCoordinate]
    exact ⟨r,xs.1,xs.2,entry ▸ ys.1,entry ▸ ys.2⟩
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.ResidualMasks
section
namespace BackreferenceMatching.Automata.ResidualMask
open SubstringIndex.BoundaryHistory
theorem pack_bit (n : ℕ) (f : ℕ → Bool) (i : ℕ) (live : i < n) : (pack n f).testBit i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pack,Nat.testBit_bit_zero]
    | succ i => rw [pack,Nat.testBit_bit_succ]; exact ih _ i (by omega)
theorem encode_bit {n : ℕ} (f : Fin n → Bool) (i : Fin n) : (encode f).val.testBit i.val=f i := by
  simp [encode,pack_bit _ _ _ i.isLt,i.isLt]
theorem preimage_spec {n : ℕ} (A : BitMatrix n) (z : ℕ) (i : Fin n) :
    (preimage A z).val.testBit i.val=true ↔ ∃ j : Fin n,A.bit i j=true ∧ z.testBit j.val=true := by
  simp [preimage,encode_bit,List.any_eq_true]
theorem mask_ext {n : ℕ} {a b : Fin (2^n)} (states : ∀ i : Fin n,a.val.testBit i.val=b.val.testBit i.val) : a=b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < n
  · exact states ⟨i,inside⟩
  · have bound : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le bound),Nat.testBit_eq_false_of_lt (b.isLt.trans_le bound)]
theorem pre_unit {n : ℕ} (z : Fin (2^n)) : preimage (1 : BitMatrix n) z.val=z := by
  apply mask_ext
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [preimage_spec]
  change (∃ j,(BitMatrix.identity n).bit i j=true ∧ _ ) ↔ _
  simp [BitMatrix.identity]
theorem pre_mul {n : ℕ} (A B : BitMatrix n) (z : ℕ) : preimage (A*B) z=preimage A (preimage B z).val := by
  apply mask_ext
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [preimage_spec,preimage_spec]
  have product (j : Fin n) : (A*B).bit i j=true ↔ ∃ t,A.bit i t=true ∧ B.bit t j=true := by
    change (BitMatrix.multiply A B).bit i j=true ↔ _
    simp [BitMatrix.multiply,List.any_eq_true]
  simp only [product,preimage_spec]
  constructor
  · rintro ⟨j,⟨t,first,last⟩,bit⟩; exact ⟨t,first,j,last,bit⟩
  · rintro ⟨t,first,j,last,bit⟩; exact ⟨j,⟨t,first,last⟩,bit⟩
theorem block {α : Type} {n : ℕ} (letter : α → BitMatrix n) (w : List α) (z : Fin (2^n)) :
    back (fun a (u : Fin (2^n)) => preimage (letter a) u.val) w z = preimage (w.map letter).prod z.val := by
  induction w with
  | nil => exact (pre_unit z).symm
  | cons a w ih => simp [back,ih,pre_mul]
theorem accepts_from {q : ℕ} (r : Reg q) (w : Word q) (i : Position r) :
    (back (letterMask r) w (finalMask r)).val.testBit i.val=true ↔ w∈(positionNFA r).acceptsFrom {i} := by
  unfold letterMask
  rw [block,preimage_spec]
  have words (j : Position r) : (w.map (BitMatrix.letterBits r)).prod.bit i j=true ↔ j∈(positionNFA r).evalFrom {i} w := by
    simpa only [RangeProduct.product,List.drop_zero,List.take_of_length_le (show (w.map (BitMatrix.letterBits r)).length ≤ w.length by simp),List.take_length] using BitMatrix.range_bits r w 0 w.length i j
  simp only [words,finalMask,encode_bit]
  change (∃ j,_ ∧ _) ↔ ∃ j,j∈(positionNFA r).accept ∧ j∈(positionNFA r).evalFrom {i} w
  exact exists_congr (fun _ => and_comm)
end BackreferenceMatching.Automata.ResidualMask
end

-- BackreferenceMatching.RegexRectangles
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries
open BoundaryHistory Automata.ResidualMask
variable {q : ℕ}
def reverseReg : Reg q → Reg q
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .plus a b => .plus (reverseReg a) (reverseReg b)
  | .comp a b => .comp (reverseReg b) (reverseReg a)
  | .star a => .star (reverseReg a)
theorem reverse_size (r : Reg q) : regSize (reverseReg r)=regSize r := by
  induction r <;> simp [reverseReg,regSize, *,Nat.add_comm]
theorem reverse_matches (r : Reg q) : (reverseReg r).matches'=r.matches'.reverse := by
  induction r with
  | zero => exact Language.reverse_zero.symm
  | epsilon => exact Language.reverse_one.symm
  | char a =>
    ext w
    change w=[a] ↔ w.reverse=[a]
    constructor
    · rintro rfl;rfl
    · intro eq;simpa using congrArg List.reverse eq
  | plus a b ha hb =>
    change (reverseReg a).matches'+(reverseReg b).matches'=(a.matches'+b.matches').reverse
    rw [ha,hb,Language.reverse_add]
  | comp a b ha hb =>
    change (reverseReg b).matches'*(reverseReg a).matches'=(a.matches'*b.matches').reverse
    rw [ha,hb,Language.reverse_mul]
  | star a ha =>
    change KStar.kstar (reverseReg a).matches'=(KStar.kstar a.matches').reverse
    rw [ha,Language.reverse_kstar]
theorem nat_step_small (r : Reg q) (a : Fin q) (v : ℕ) : natStep r a v < maskCount r :=
  (preimage (Automata.BitMatrix.letterBits r a) v).isLt
theorem back_value (r : Reg q) (w : Word q) (v : Fin (maskCount r)) :
    back (natStep r) w v.val=(back (letterMask r) w v).val := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [back,ih];rfl
theorem start_acceptance (r : Reg q) (w : Word q) :
    (back (letterMask r) w (finalMask r)).val.testBit (startPosition r).val=true ↔ w∈r.matches' := by
  rw [accepts_from,←positionNFA_correct r,NFA.accepts_eq_acceptsFrom_start];rfl
theorem reg_rectangle_iff (C D : Reg q) (w t : Word q) {x : ℕ} (xf : x ≤ w.length) :
    regRectangle C D w t x=true ↔ ∃ j,j ≤ w.length ∧ x ≤ j ∧
      slice w x (j-x)∈C.matches' ∧ slice w j t.length=t ∧ w.drop (j+t.length)∈D.matches' := by
  simp only [regRectangle,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
  have spec (c : Fin (maskCount C)) (u : Fin (maskCount D)) :=
    hit_rectangle_iff (letterMask D) (finalMask D) (natStep C) (maskCount C) (finalMask C).val w t u
      xf c.isLt (finalMask C).isLt (fun a v _ => nat_step_small C a v)
  constructor
  · rintro ⟨c,cb,u,ub,h⟩
    obtain ⟨j,jf,xj,gap,copy,tail⟩ := (spec c u).mp h
    exact ⟨j,jf,xj,(start_acceptance C _).mp (by rw [←back_value C _ (finalMask C),gap];exact cb),copy,(start_acceptance D _).mp (by rw [tail];exact ub)⟩
  · rintro ⟨j,jf,xj,gap,copy,tail⟩
    exact ⟨_,(start_acceptance C _).mpr gap,_,(start_acceptance D _).mpr tail,
      (spec _ _).mpr ⟨j,jf,xj,back_value C _ _,copy,rfl⟩⟩
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.BranchShortMatcher
section
namespace BackreferenceMatching.SubstringIndex
open Repetition
variable {q : ℕ}
theorem segmentBit_iff {w : Word q} {r : Reg q} (idx : MatrixRangeIndex r w) (i m : ℕ) :
    segmentBit idx i m=true ↔ slice w i m∈r.matches' := MatrixRangeIndex.accepts_iff _ _ _ (idx.valid _ _)
theorem split_suffix {α : Type} (w : List α) (a m : ℕ) : slice w a m++w.drop (a+m)=w.drop a := by
  rw [slice,←List.drop_drop,List.take_append_drop]
theorem entire_suffix {α : Type} (w : List α) (i : ℕ) : slice w i w.length=w.drop i := by
  unfold slice
  apply List.take_of_length_le
  simp
theorem candidate_sound {p : Branch q} {w : Word q} (X : BranchIndices p w) (i j l : ℕ)
    (yes : shortCandidate X i j l=true) : ABCBD p w := by
  simp only [shortCandidate,Bool.and_eq_true,decide_eq_true_eq,segmentBit_iff] at yes
  obtain ⟨⟨⟨⟨⟨before,within,repeatLen⟩,first⟩,copy⟩,middle⟩,last⟩ := yes
  have common := (rank_lce_correct w i j (by omega) (by omega)).1.shorten repeatLen
  have join : slice w (i+l) (j-(i+l))++w.drop j=w.drop (i+l) := by
    simpa only [Nat.add_sub_of_le before] using split_suffix w (i+l) (j-(i+l))
  refine ⟨slice w 0 i,slice w i l,slice w (i+l) (j-(i+l)),w.drop (j+l),first,copy,middle,by rwa [entire_suffix] at last,?_⟩
  have two := split_suffix w j l
  rw [←common.2.2] at two
  show w=_
  rw [List.append_assoc,List.append_assoc,List.append_assoc,two,join,split_suffix]
  simpa using (split_suffix w 0 i).symm
theorem slice_piece {α : Type} (a b c : List α) : slice (a++b++c) a.length b.length=b := by
  simp [slice,List.append_assoc]
theorem shortMatcher_correct {p : Branch q} {w : Word q} (X : BranchIndices p w) : shortMatcher X=true ↔ ABCBD p w := by
  simp only [shortMatcher,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,_,j,_,l,_,h⟩
    exact candidate_sound X i j l h
  · rintro ⟨a,b,c,d,first,copy,middle,last,eq⟩
    let i := a.length
    let j := (a++b++c).length
    let l := b.length
    have sizes : w.length=a.length+b.length+c.length+b.length+d.length := by simp [eq,Nat.add_assoc]
    have second : j=a.length+b.length+c.length := by simp [j]
    have before : i+l ≤ j := by dsimp [i,l]; omega
    have within : j+l ≤ w.length := by dsimp [i,l] at *; omega
    have wordA : slice w 0 i=a := by simp [eq,slice,i,List.append_assoc]
    have wordB : slice w i l=b := by simp [eq,slice,i,l,List.append_assoc]
    have wordC : slice w (i+l) (j-(i+l))=c := by
      rw [show i+l=(a++b).length by simp [i,l],show j-(a++b).length=c.length by simp [j]]
      rw [eq,List.append_assoc (a++b) c b,List.append_assoc (a++b) (c++b) d]
      simp [slice,List.append_assoc]
    have wordB₂ : slice w j l=b := by rw [eq]; exact slice_piece (a++b++c) b d
    have wordD : slice w (j+l) w.length=d := by
      rw [entire_suffix,eq]; change ((a++b++c++b)++d).drop ((a++b++c).length+b.length)=d
      rw [←List.length_append,List.drop_left]
    have common : Common w i j l := ⟨by omega,within,wordB.trans wordB₂.symm⟩
    have repeated := (rank_lce_correct w i j (by omega) (by omega)).2 _ common
    exact ⟨i,by omega,j,by omega,l,by omega,by simp [shortCandidate,before,within,repeated,segmentBit_iff,wordA,wordB,wordC,wordD,first,copy,middle,last]⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.LightOccurrences
section
namespace BackreferenceMatching.SubstringIndex
inductive SplitTree (I : Type) where
  | leaf (i : I)
  | node (depth : ℕ) (left right : SplitTree I)
namespace SplitTree
variable {I : Type}
def entries : SplitTree I → List I
  | .leaf i => [i]
  | .node _ a b => a.entries++b.entries
def weight (T : SplitTree I) := T.entries.length
def lighter (a b : SplitTree I) := if a.weight ≤ b.weight then a else b
/-- One query for each suffix belonging to the smaller side of a split. -/
def queries : SplitTree I → List (ℕ × I)
  | .leaf _ => []
  | .node d a b => (lighter a b).entries.map (d,·)++a.queries++b.queries
/-- A pair is separated at one node. Either orientation of that node's
query may therefore be used when looking for the other occurrence. -/
inductive Cross (i j : I) (d : ℕ) : SplitTree I → Prop
  | here {a b : SplitTree I} (h : (i∈a.entries ∧ j∈b.entries) ∨ (j∈a.entries ∧ i∈b.entries)) :
      Cross i j d (.node d a b)
  | left {a b : SplitTree I} (e : ℕ) (h : Cross i j d a) : Cross i j d (.node e a b)
  | right {a b : SplitTree I} (e : ℕ) (h : Cross i j d b) : Cross i j d (.node e a b)
theorem has_cross (T : SplitTree I) {i j : I} (a : i∈T.entries) (b : j∈T.entries) (ne : i≠j) :
    ∃ d, Cross i j d T := by
  classical
  induction T with
  | leaf k => simp only [entries,List.mem_singleton] at a b; exact (ne (a.trans b.symm)).elim
  | node d l r il ir =>
    rcases List.mem_append.mp a with al|ar <;> rcases List.mem_append.mp b with bl|br
    · obtain ⟨e,h⟩ := il al bl; exact ⟨e,.left d h⟩
    · exact ⟨d,.here (Or.inl ⟨al,br⟩)⟩
    · exact ⟨d,.here (Or.inr ⟨bl,ar⟩)⟩
    · obtain ⟨e,h⟩ := ir ar br; exact ⟨e,.right d h⟩
theorem Cross.light_checked {T : SplitTree I} {i j : I} {d : ℕ} (c : Cross i j d T) :
    (d,i)∈T.queries ∨ (d,j)∈T.queries := by
  induction c with
  | @here a b cases =>
    have light : i∈(lighter a b).entries ∨ j∈(lighter a b).entries := by
      unfold lighter; split <;> rcases cases with h|h <;> tauto
    rcases light with li|lj
    · left; simp [queries,li]
    · right; simp [queries,lj]
  | left e h ih => simp only [queries,List.mem_append]; tauto
  | right e h ih => simp only [queries,List.mem_append]; tauto
end SplitTree
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianIntervals
section
namespace BackreferenceMatching.SubstringIndex
def leastPosition (v : ℕ → ℕ) (n a b : ℕ) :=
  intervalMin (fun i => v i*(n+1)+i) a b%(n+1)
theorem least_position (v : ℕ → ℕ) {n a b : ℕ} (nonempty : a < b) (fit : b ≤ n) :
    let k := leastPosition v n a b
    a ≤ k ∧ k < b ∧ ∀ j, a ≤ j → j < b → v k ≤ v j := by
  let keys := fun i => v i*(n+1)+i
  obtain ⟨k,left,right,same⟩ := range_attained keys a b nonempty
  have inside : k < n+1 := by omega
  have decode : leastPosition v n a b=k := by
    change intervalMin keys a b%(n+1)=k
    rw [←same]
    simp [keys,Nat.add_mod,Nat.mod_eq_of_lt inside]
  simp only [decode]
  refine ⟨left,right,?_⟩
  intro j lo hi
  have le := (interval_min_spec keys nonempty (intervalMin keys a b)).mp (le_refl _) j lo hi
  rw [←same] at le
  by_contra! bad
  have split := (packed_lt (n+1) (v j) j (v k) k (by omega) inside).mpr (Or.inl bad)
  exact (not_lt_of_ge le) split
theorem cross_min (v : ℕ → ℕ) {n a b i j : ℕ} (ab : a < b) (fit : b ≤ n)
    (left : a ≤ i ∧ i ≤ leastPosition v n a b) (right : leastPosition v n a b < j ∧ j ≤ b) :
    intervalMin v i j=v (leastPosition v n a b) := by
  let k := leastPosition v n a b
  obtain ⟨lk,hk,low⟩ := least_position v ab fit
  have ij : i < j := left.2.trans_lt right.1
  apply le_antisymm
  · exact (interval_min_spec v ij _).mp (le_refl _) k left.2 right.1
  · apply (interval_min_spec v ij _).mpr
    exact fun x l h => low x (left.1.trans l) (h.trans_le right.2)
structure RankedTree (v : ℕ → ℕ) (a b : ℕ) where
  tree : SplitTree ℕ
  spans : ∀ i, i∈tree.entries ↔ a ≤ i ∧ i ≤ b
  size : tree.weight=b+1-a
  cross : ∀ i j d, SplitTree.Cross i j d tree → d=intervalMin v (min i j) (max i j)
/-- Split the closed rank interval at its least adjacent height. Every
crossing pair has exactly this LCP, including ties among minimal heights. -/
def cartesianTree (v : ℕ → ℕ) (n a b : ℕ) (ab : a ≤ b) (fit : b ≤ n) : RankedTree v a b := by
  by_cases eq : a=b
  · subst b
    refine ⟨.leaf a,?_,?_,?_⟩
    · intro i; simp [SplitTree.entries]; omega
    · simp [SplitTree.weight,SplitTree.entries]
    · intro i j d no; cases no
  · let k := leastPosition v n a b
    have spec := least_position v (show a < b by omega) fit
    have low : a ≤ k := spec.1
    have high : k < b := spec.2.1
    let l := cartesianTree v n a k low (by omega)
    let r := cartesianTree v n (k+1) b high fit
    refine ⟨.node (v k) l.tree r.tree,?_,?_,?_⟩
    · intro i
      change i∈l.tree.entries++r.tree.entries ↔ _
      rw [List.mem_append,l.spans,r.spans]
      omega
    · change (l.tree.entries++r.tree.entries).length=_
      rw [List.length_append]
      change l.tree.weight+r.tree.weight=_
      rw [l.size,r.size]; omega
    · intro i j d h
      cases h with
      | left _ h => exact l.cross _ _ _ h
      | right _ h => exact r.cross _ _ _ h
      | here members =>
        rcases members with ⟨li,rj⟩|⟨lj,ri⟩
        · have x := (l.spans _).mp li
          have y := (r.spans _).mp rj
          have ij : i < j := by omega
          rw [Nat.min_eq_left ij.le,Nat.max_eq_right ij.le]
          exact (cross_min v (show a < b by omega) fit x ⟨y.1,y.2⟩).symm
        · have x := (l.spans _).mp lj
          have y := (r.spans _).mp ri
          have ji : j < i := by omega
          rw [Nat.min_eq_right ji.le,Nat.max_eq_left ji.le]
          exact (cross_min v (show a < b by omega) fit x ⟨y.1,y.2⟩).symm
termination_by b-a
decreasing_by all_goals omega
theorem all_lcp_queries {q : ℕ} (w : List (Fin q)) {i j : ℕ} (inside : i ≤ w.length ∧ j ≤ w.length) (ne : i≠j) :
    let T := (cartesianTree (heightAt w) w.length 0 w.length (by omega) (le_refl _)).tree
    let a := rankOfStart w i
    let b := rankOfStart w j
    (rankLCE w i j,a)∈T.queries ∨ (rankLCE w i j,b)∈T.queries := by
  intro T a b
  let A := cartesianTree (heightAt w) w.length 0 w.length (by omega) (le_refl _)
  have diff : a≠b := fun eq => ne ((start_rank w inside.1).symm.trans ((congrArg (startAt w) eq).trans (start_rank w inside.2)))
  have one := (A.spans a).mpr ⟨by omega,rank_fits _ _⟩
  have two := (A.spans b).mpr ⟨by omega,rank_fits _ _⟩
  obtain ⟨d,hit⟩ := A.tree.has_cross one two diff
  have lcp := A.cross a b d hit
  have comp : rankLCE w i j=d := by
    change (if a=b then _ else intervalMin (heightAt w) (min a b) (max a b))=d
    rw [if_neg diff,lcp]
  rw [comp]; exact hit.light_checked
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianBoundaries
section
namespace BackreferenceMatching.SubstringIndex
theorem key_injective {v : ℕ → ℕ} {n i j : ℕ} (hi : i < n+1) (hj : j < n+1)
    (eq : heightKey v n i=heightKey v n j) : i=j := by
  have modEq := congrArg (fun x => x%(n+1)) eq
  simpa [heightKey,Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using modEq
theorem least_key (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n) :
    let k := leastPosition v n a b
    heightKey v n k=intervalMin (heightKey v n) a b ∧
    ∀ j,a ≤ j → j < b → j≠k → heightKey v n k < heightKey v n j := by
  intro k
  obtain ⟨i,lo,hi,eq⟩ := range_attained (heightKey v n) a b ab
  have inside : i < n+1 := by omega
  have decode : k=i := by
    change intervalMin (heightKey v n) a b%(n+1)=i
    rw [←eq]; simp [heightKey,Nat.add_mod,Nat.mod_eq_of_lt inside]
  rw [decode]
  refine ⟨eq,?_⟩
  intro j low high ne
  have shortest := (interval_min_spec (heightKey v n) ab _).mp (le_refl _) j low high
  rw [←eq] at shortest
  exact lt_of_le_of_ne shortest (fun e => ne (key_injective inside (by omega) e).symm)
def Bordered (keys : ℕ → ℕ) (n a b : ℕ) : Prop :=
  ∀ j,a ≤ j → j < b → (0 < a → keys (a-1) < keys j) ∧ (b < n → keys b < keys j)
theorem root_bordered (keys : ℕ → ℕ) (n : ℕ) : Bordered keys n 0 n := by
  intro j _ _; exact ⟨fun h => by omega,fun h => by omega⟩
theorem split_bordered (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n)
    (parent : Bordered (heightKey v n) n a b) :
    let k := leastPosition v n a b
    Bordered (heightKey v n) n a k ∧ Bordered (heightKey v n) n (k+1) b := by
  intro k
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ k at lo
  change k < b at hi
  have minKey := (least_key v ab fit).2
  constructor
  · intro j low high
    exact ⟨(parent j low (by omega)).1,fun _ => minKey j low (by omega) (by change j≠k; omega)⟩
  · intro j low high
    exact ⟨fun _ => by simpa only [Nat.add_sub_cancel] using minKey j (by omega) high (by change j≠k; omega),
      (parent j (by omega) high).2⟩
theorem lengths_of_split (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n)
    (parent : Bordered (heightKey v n) n a b) :
    let k := leastPosition v n a b
    (∀ t,leftAllowed (heightKey v n) k t ↔ t ≤ k-a) ∧
    (∀ t,rightAllowed (heightKey v n) n k t ↔ t ≤ b-k-1) := by
  intro k
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ k at lo
  change k < b at hi
  have minKey := (least_key v ab fit).2
  obtain ⟨left,right⟩ := parent k lo hi
  constructor
  · intro t
    constructor
    · rintro ⟨size,ok⟩
      by_contra! tooLarge
      have smaller := left (by omega)
      exact (not_lt_of_ge (ok (a-1) (by omega) (by omega))) smaller
    · intro good
      exact ⟨by omega,fun i li ri => (minKey i (by omega) (by omega) (by change i≠k; omega)).le⟩
  · intro t
    constructor
    · rintro ⟨size,ok⟩
      by_contra! tooLarge
      exact (not_lt_of_ge (ok b hi (by omega))) (right (by omega))
    · intro good
      exact ⟨by omega,fun i li ri => (minKey i (by omega) (by omega) (by change i≠k; omega)).le⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianThresholds
section
namespace BackreferenceMatching.SubstringIndex
theorem cut_interval_exists (v : ℕ → ℕ) {n k : ℕ} {a b : ℕ} (fit : b ≤ n) (parent : Bordered (heightKey v n) n a b)
    (lk : a ≤ k) (rk : k < b) :
    ∃ l u, a ≤ l ∧ l ≤ k ∧ k < u ∧ u ≤ b ∧ Bordered (heightKey v n) n l u ∧ leastPosition v n l u=k := by
  have ab : a < b := by omega
  let mid := leastPosition v n a b
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ mid at lo
  change mid < b at hi
  obtain ⟨left,right⟩ := split_bordered v ab fit parent
  rcases lt_trichotomy k mid with less|eq|greater
  · obtain ⟨l,u,al,x,y,ub,data,h⟩ := cut_interval_exists v (a := a) (b := mid) (by omega) left lk less
    exact ⟨l,u,al,x,y,by omega,data,h⟩
  · exact ⟨a,b,le_rfl,lk,rk,le_rfl,parent,eq.symm⟩
  · obtain ⟨l,u,al,x,y,ub,data,h⟩ := cut_interval_exists v (a := mid+1) (b := b) fit right greater rk
    exact ⟨l,u,by omega,x,y,ub,data,h⟩
termination_by b-a
decreasing_by all_goals omega
theorem every_cut_has_lengths (v : ℕ → ℕ) {n k : ℕ} (inside : k < n) :
    ∃ left right, left ≤ k ∧ k+1+right ≤ n ∧
      (∀ t,leftAllowed (heightKey v n) k t ↔ t ≤ left) ∧ (∀ t,rightAllowed (heightKey v n) n k t ↔ t ≤ right) := by
  obtain ⟨a,b,_,lo,hi,fit,border,mid⟩ := cut_interval_exists v (a := 0) (b := n) (le_refl _) (root_bordered _ _) (Nat.zero_le k) inside
  have bound := lengths_of_split v (show a < b by omega) fit border
  rw [mid] at bound
  exact ⟨k-a,b-k-1,by omega,by omega,bound⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianGeometry
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
private theorem greatest_threshold (P : ℕ → Prop) [DecidablePred P] (n a : ℕ) (fit : a ≤ n) (range : ∀ t,P t ↔ t ≤ a) :
    Nat.findGreatest P n=a := by
  have member := (range a).mpr (le_refl _)
  exact Nat.le_antisymm ((range _).mp (Nat.findGreatest_spec fit member)) (Nat.le_findGreatest fit member)
theorem reaches (v : ℕ → ℕ) {n k : ℕ} (fit : k < n) :
    leftReach v n k ≤ k ∧ k+1+rightReach v n k ≤ n ∧
    (∀ t,leftAllowed (heightKey v n) k t ↔ t ≤ leftReach v n k) ∧
    (∀ t,rightAllowed (heightKey v n) n k t ↔ t ≤ rightReach v n k) := by
  classical
  obtain ⟨a,b,af,bf,lt,rt⟩ := every_cut_has_lengths v fit
  have left : leftReach v n k=a := greatest_threshold _ _ _ af lt
  have right : rightReach v n k=b := greatest_threshold _ _ _ (by omega) rt
  rw [left,right]
  exact ⟨af,bf,lt,rt⟩
def cutHigh (v : ℕ → ℕ) (n k : ℕ) := k+1+rightReach v n k
theorem split_geometry (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n)
    (parent : Bordered (heightKey v n) n a b) :
    let k := leastPosition v n a b
    cutLow v n k=a ∧ cutHigh v n k=b := by
  intro k
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ k at lo
  change k < b at hi
  obtain ⟨lf,rf,left,right⟩ := reaches v (show k < n by omega)
  obtain ⟨l,r⟩ := lengths_of_split v ab fit parent
  have l₁ := (l _).mp ((left _).mpr (le_refl _))
  have l₂ := (left _).mp ((l _).mpr (le_refl _))
  have r₁ := (r _).mp ((right _).mpr (le_refl _))
  have r₂ := (right _).mp ((r _).mpr (le_refl _))
  change leftReach v n k ≤ k-a at l₁
  change k-a ≤ leftReach v n k at l₂
  change rightReach v n k ≤ b-k-1 at r₁
  change b-k-1 ≤ rightReach v n k at r₂
  unfold cutLow cutHigh
  omega
theorem light_rank_at_split (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n)
    (parent : Bordered (heightKey v n) n a b) (rank : ℕ) :
    let k := leastPosition v n a b
    rank∈lightRanks v n k ↔
      if k-a+1 ≤ b-k then a ≤ rank ∧ rank ≤ k else k < rank ∧ rank ≤ b := by
  intro k
  obtain ⟨lk,hk,_⟩ := least_position v ab fit
  change a ≤ k at lk
  change k < b at hk
  obtain ⟨left,right⟩ := split_geometry v ab fit parent
  change cutLow v n k=a at left
  change cutHigh v n k=b at right
  have le := (reaches v (show k < n by omega)).1
  have eqL : leftReach v n k=k-a := by unfold cutLow at left; omega
  have eqR : rightReach v n k=b-k-1 := by unfold cutHigh at right; omega
  have mem (s l : ℕ) : rank∈List.range' s l ↔ s ≤ rank ∧ rank < s+l := by
    rw [List.mem_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨j,le,eq⟩; omega
    · rintro ⟨lo,hi⟩; exact ⟨rank-s,by omega,by omega⟩
  simp only [lightRanks,mem,lightStart,lightCount,eqL,eqR,left]
  by_cases light : k-a+1 ≤ b-k
  · rw [if_pos light,if_pos (show k-a ≤ b-k-1 by omega),Nat.min_eq_left (by omega)]
    omega
  · rw [if_neg light,if_neg (show ¬k-a ≤ b-k-1 by omega),Nat.min_eq_right (by omega)]
    omega
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianQueryCount
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
theorem cart_leaf (v : ℕ → ℕ) {n a : ℕ} (fit : a ≤ n) :
    (cartesianTree v n a a (le_refl _) fit).tree=.leaf a := by
  rw [cartesianTree]
  simp
theorem cart_fork (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n) :
    let k := leastPosition v n a b
    let hk := least_position v ab fit
    (cartesianTree v n a b ab.le fit).tree=.node (v k)
      (cartesianTree v n a k hk.1 (hk.2.1.le.trans fit)).tree (cartesianTree v n (k+1) b hk.2.1 fit).tree := by
  intro k hk
  rw [cartesianTree]
  simp only [dif_neg ab.ne]
  rfl
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.BranchLightQueries
section
namespace BackreferenceMatching.SubstringIndex
variable {q : ℕ}
noncomputable def lightQuery (w : Word q) (length start : ℕ) : Prop :=
  (length,rankOfStart w start)∈(cartesianTree (heightAt w) w.length 0 w.length (by omega) (le_refl _)).tree.queries
private theorem take_after_mismatch {α : Type} (t u v : List α) (diff : u.head?≠v.head?) :
    (t++u).take (t.length+1)≠(t++v).take (t.length+1) := by
  induction t with
  | nil => cases u <;> cases v <;> simp_all
  | cons a t ih =>
    intro same
    exact ih (List.cons.inj same).2
theorem exact_copy_lcp (a t c d : Word q) (diff : (c++t++d).head?≠d.head?) :
    let w := a++t++c++t++d
    let i := a.length
    let j := (a++t++c).length
    rankLCE w i j=t.length ∧ (lightQuery w t.length i ∨ lightQuery w t.length j) := by
  intro w i j
  have left : w.drop i=t++(c++t++d) := by simp [w,i,List.append_assoc]
  have right : w.drop j=t++d := by
    change ((a++t++c)++t++d).drop (a++t++c).length=t++d
    rw [List.append_assoc (a++t++c) t d,List.drop_left]
  have lengths : w.length=a.length+t.length+c.length+t.length+d.length  := by simp [w,Nat.add_assoc]
  have start : j=a.length+t.length+c.length := by simp [j]
  have hf : i ≤ w.length := by dsimp [i]; omega
  have jf : j ≤ w.length := by omega
  have nontrivial : 0 < t.length+c.length := by
    by_contra! bad
    have te : t=[] := List.length_eq_zero_iff.mp (by omega)
    have ce : c=[] := List.length_eq_zero_iff.mp (by omega)
    simp [te,ce] at diff
  have ne : i≠j := by dsimp only [i]; omega
  have longest := rank_lce_correct w i j hf jf
  have common : Common w i j t.length := ⟨by dsimp [i]; omega,by omega,by simp [slice,left,right]⟩
  have high : rankLCE w i j ≤ t.length := by
    by_contra! gt
    have bigger := longest.1.shorten (show t.length+1 ≤ rankLCE w i j by omega)
    have eq := bigger.2.2
    rw [slice,left,slice,right] at eq
    exact take_after_mismatch t _ _ diff eq
  have eq := Nat.le_antisymm high (longest.2 _ common)
  have hits := all_lcp_queries w ⟨hf,jf⟩ ne
  rw [eq] at hits
  exact ⟨eq,hits⟩
def checkedBranch (p : Branch q) (w : Word q) : Prop :=
  ∃ i j a t c d, a∈p.first.matches' ∧ t∈extendedCopy p.copy.matches' (positionNFA p.middle) (positionNFA p.last) i j ∧
    c∈(positionNFA p.middle).acceptsFrom {i} ∧ d∈(positionNFA p.last).acceptsFrom {j} ∧
    (lightQuery w t.length a.length ∨ lightQuery w t.length (a++t++c).length) ∧ w=a++t++c++t++d
/-- For nonsquare witnesses the shorter child at a Cartesian split supplies one of the two copies.
Testing arbitrary equal substrings found by these queries preserves soundness. -/
theorem abcbd_light_decomposition (p : Branch q) (w : Word q) :
    ABCBD p w ↔ squareCase p.first.matches' p.copy.matches' (positionNFA p.middle) (positionNFA p.last) w ∨ checkedBranch p w := by
  constructor
  · intro yes
    rcases (abcbd_position_decomposition p w).mp yes with square|⟨i,j,a,t,c,d,first,copy,middle,last,diff,rfl⟩
    · exact Or.inl square
    · exact Or.inr ⟨i,j,a,t,c,d,first,copy,middle,last,(exact_copy_lcp a t c d diff).2,rfl⟩
  · rintro (sq|⟨i,j,a,t,c,d,first,⟨b,v,bok,mid,fin,rfl⟩,middle,last,_,rfl⟩)
    · exact (abcbd_position_decomposition p w).mpr (Or.inl sq)
    · refine ⟨a,b,v++c,v++d,first,bok,?_,?_,by simp [List.append_assoc]⟩
      · rw [←positionNFA_correct]; exact (nfa_split _ _ _).mpr ⟨i,mid,middle⟩
      · rw [←positionNFA_correct]; exact (nfa_split _ _ _).mpr ⟨j,fin,last⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianQueryCover
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
theorem cart_query_iff (v : ℕ → ℕ) {n a b : ℕ} (ab : a ≤ b) (fit : b ≤ n) (parent : Bordered (heightKey v n) n a b)
    (d rank : ℕ) : (d,rank)∈(cartesianTree v n a b ab fit).tree.queries ↔
      ∃ k, a ≤ k ∧ k < b ∧ d=v k ∧ rank∈lightRanks v n k := by
  by_cases eq : a=b
  · subst b
    rw [cart_leaf]
    simp [SplitTree.queries]; intro j l r; omega
  · have lt : a < b := by omega
    let k := leastPosition v n a b
    have after := least_position v lt fit
    have lo : a ≤ k := after.1
    have hi : k < b := after.2.1
    obtain ⟨left,right⟩ := split_bordered v lt fit parent
    let A := cartesianTree v n a k lo (hi.le.trans fit)
    let B := cartesianTree v n (k+1) b hi fit
    have subA := cart_query_iff v lo (hi.le.trans fit) left d rank
    have subB := cart_query_iff v hi fit right d rank
    have light := light_rank_at_split v lt fit parent rank
    change rank∈lightRanks v n k ↔ (if k-a+1 ≤ b-k then a ≤ rank ∧ rank ≤ k else k < rank ∧ rank ≤ b) at light
    have localPart : rank∈(SplitTree.lighter A.tree B.tree).entries ↔ rank∈lightRanks v n k := by
      rw [light]
      unfold SplitTree.lighter
      rw [A.size,B.size]
      have leftSz : k+1-a=k-a+1 := by omega
      have rightSz : b+1-(k+1)=b-k := by omega
      rw [leftSz,rightSz]
      by_cases small : k-a+1 ≤ b-k
      · simp only [if_pos small]; exact A.spans _
      · simp only [if_neg small]; exact B.spans _
    rw [cart_fork v lt fit]
    change (d,rank)∈(SplitTree.lighter A.tree B.tree).entries.map (v k,·)++A.tree.queries++B.tree.queries ↔ _
    simp only [List.mem_append,List.mem_map,Prod.mk.injEq] 
    rw [subA,subB]
    constructor
    · rintro ((root|⟨j,l,r,e,h⟩)|⟨j,l,r,e,h⟩)
      · obtain ⟨r,mem,eq,rfl⟩ := root
        exact ⟨k,lo,hi,eq.symm,localPart.mp mem⟩
      · exact ⟨j,l,by omega,e,h⟩
      · exact ⟨j,by omega,r,e,h⟩
    · rintro ⟨j,l,r,e,h⟩
      rcases lt_trichotomy j k with less|same|greater
      · exact Or.inl (Or.inr ⟨j,l,less,e,h⟩)
      · subst j
        exact Or.inl (Or.inl ⟨rank,localPart.mpr h,e.symm,rfl⟩)
      · exact Or.inr ⟨j,greater,r,e,h⟩
termination_by b-a
decreasing_by all_goals omega
theorem cut_query_iff {q : ℕ} (w : Word q) (d i : ℕ) :
    lightQuery w d i ↔ ∃ k, k < w.length ∧ d=heightAt w k ∧ rankOfStart w i∈lightRanks (heightAt w) w.length k := by
  simpa [lightQuery] using cart_query_iff (heightAt w) (Nat.zero_le w.length) (le_refl _) (root_bordered _ _) d (rankOfStart w i)
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.OrientedBranchQueries
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries
variable {q : ℕ}
def oriented (A B C D : Reg q) (w : Word q) (test : ℕ → ℕ → Prop) : Prop :=
  ∃ i l,i+l ≤ w.length ∧ test i l ∧ w.take i∈A.matches' ∧ slice w i l∈B.matches' ∧
    regRectangle C D w (slice w i l) (i+l)=true
def pieces (A B C D : Reg q) (w : Word q) (test : ℕ → ℕ → Prop) : Prop :=
  ∃ a t c d,a∈A.matches' ∧ t∈B.matches' ∧ c∈C.matches' ∧ d∈D.matches' ∧ test a.length t.length ∧ w=a++t++c++t++d
theorem oriented_iff (A B C D : Reg q) (w : Word q) (test : ℕ → ℕ → Prop) :
    oriented A B C D w test ↔ pieces A B C D w test := by
  constructor
  · rintro ⟨i,l,fit,chosen,ha,hb,query⟩
    let t := slice w i l
    have size : t.length=l := by simp [t,slice];omega
    have pre : (w.take i).length=i := by simp;omega
    obtain ⟨j,_,after,hc,second,hd⟩ := (reg_rectangle_iff C D w t fit).mp query
    rw [size] at second hd
    have join : slice w (i+l) (j-(i+l))++w.drop j=w.drop (i+l) := by
      simpa only [Nat.add_sub_of_le after] using split_suffix w (i+l) (j-(i+l))
    have e := split_suffix w j l
    rw [second] at e
    refine ⟨w.take i,t,slice w (i+l) (j-(i+l)),w.drop (j+l),ha,hb,hc,hd,by rwa [pre,size],?_⟩
    rw [List.append_assoc,List.append_assoc,List.append_assoc,e,join]
    change w=w.take i++(slice w i l++w.drop (i+l))
    rw [split_suffix,List.take_append_drop]
  · rintro ⟨a,t,c,d,ha,ht,hc,hd,chosen,rfl⟩
    let w := a++t++c++t++d
    let first := a++t
    let gapEnd := first++c
    have size : w.length=a.length+t.length+c.length+t.length+d.length := by simp [w,Nat.add_assoc]
    have fit : a.length+t.length ≤ w.length := by omega
    have tAt : slice w a.length t.length=t := by simp [w,slice,List.append_assoc]
    refine ⟨a.length,t.length,fit,chosen,by simpa [w,List.append_assoc] using ha,by rwa [tAt],?_⟩
    change regRectangle C D w (slice w a.length t.length) (a.length+t.length)=true
    rw [tAt,reg_rectangle_iff C D w t fit]
    have jl : gapEnd.length=a.length+t.length+c.length := by simp [first,gapEnd,Nat.add_assoc]
    refine ⟨gapEnd.length,by omega,by omega,?_,?_,?_⟩
    · rw [show gapEnd.length-(a.length+t.length)=c.length by omega,show a.length+t.length=first.length by simp [first]]
      have rem : w=first++c++(t++d) := by simp [w,first,List.append_assoc]
      rwa [rem,slice_piece]
    · exact slice_piece gapEnd t d
    · change ((gapEnd++t)++d).drop (gapEnd.length+t.length)∈D.matches'
      rwa [←List.length_append,List.drop_left]
def forward (w : Word q) (i l : ℕ) := lightQuery w l i
def backward (w : Word q) (i l : ℕ) := lightQuery w l (w.length-(i+l))
theorem backwards_iff (A B C D : Reg q) (w : Word q) :
    oriented (reverseReg D) (reverseReg B) (reverseReg C) (reverseReg A) w.reverse (backward w) ↔
      ∃ a t c d,a∈A.matches' ∧ t∈B.matches' ∧ c∈C.matches' ∧ d∈D.matches' ∧
        lightQuery w t.length (a++t++c).length ∧ w=a++t++c++t++d := by
  rw [oriented_iff]
  constructor
  · rintro ⟨d,t,c,a,hd,ht,hc,ha,chosen,eq⟩
    rw [reverse_matches,Language.mem_reverse] at hd ht hc ha
    have rev := congrArg List.reverse eq
    simp only [List.reverse_reverse,List.reverse_append] at rev
    have size := congrArg List.length eq
    simp only [List.length_reverse,List.length_append] at size
    refine ⟨a.reverse,t.reverse,c.reverse,d.reverse,ha,ht,hc,hd,?_,by simpa [List.append_assoc] using rev⟩
    change lightQuery w t.length (w.length-(d.length+t.length)) at chosen
    simpa only [List.length_reverse,List.length_append,show w.length-(d.length+t.length)=a.length+t.length+c.length by omega] using chosen
  · rintro ⟨a,t,c,d,ha,ht,hc,hd,chosen,eq⟩
    refine ⟨d.reverse,t.reverse,c.reverse,a.reverse,by simpa [reverse_matches] using hd,by simpa [reverse_matches] using ht,
      by simpa [reverse_matches] using hc,by simpa [reverse_matches] using ha,?_,by simp [eq,List.reverse_append,List.append_assoc]⟩
    have size := congrArg List.length eq
    simp only [List.length_append] at size
    simpa only [backward,List.length_reverse,List.length_append,show w.length-(d.length+t.length)=a.length+t.length+c.length by omega] using chosen
def branchQueries (p : Branch q) (w : Word q) : Prop :=
  ∃ i : Position p.middle,∃ j : Position p.last,
    let b := copyRegex p.copy p.middle p.last i j
    let c := continuation p.middle i
    let d := continuation p.last j
    oriented p.first b c d w (forward w) ∨
      oriented (reverseReg d) (reverseReg b) (reverseReg c) (reverseReg p.first) w.reverse (backward w)
theorem continuation_iff (r : Reg q) (i : Position r) (w : Word q) :
    w∈(continuation r i).matches' ↔ w∈(positionNFA r).acceptsFrom {i} := by simp [positionNFA_acceptsFrom]
theorem queries_iff (p : Branch q) (w : Word q) : branchQueries p w ↔ checkedBranch p w := by
  unfold branchQueries checkedBranch
  apply exists_congr;intro i
  apply exists_congr;intro j
  dsimp only
  rw [oriented_iff,backwards_iff]
  unfold pieces forward
  simp only [copyRegex_correct,continuation_iff]
  constructor
  · rintro (⟨a,t,c,d,ha,ht,hc,hd,light,eq⟩|⟨a,t,c,d,ha,ht,hc,hd,light,eq⟩)
    · exact ⟨a,t,c,d,ha,ht,hc,hd,Or.inl light,eq⟩
    · exact ⟨a,t,c,d,ha,ht,hc,hd,Or.inr light,eq⟩
  · rintro ⟨a,t,c,d,ha,ht,hc,hd,light,eq⟩
    rcases light with left|right
    · exact Or.inl ⟨a,t,c,d,ha,ht,hc,hd,left,eq⟩
    · exact Or.inr ⟨a,t,c,d,ha,ht,hc,hd,right,eq⟩
/-- Finite square instances and the two orientations of light split queries exhaust the branch. -/
theorem branch_query_decomposition (p : Branch q) (w : Word q) :
    ABCBD p w ↔ (∃ i : Position p.middle,i∈(positionNFA p.middle).accept ∧ ∃ j : Position p.last,
      RepeatedBlock p.first (copyRegex p.copy p.middle p.last i j) (continuation p.last j) 2 w) ∨ branchQueries p w := by
  rw [abcbd_light_decomposition,square_iff_repetition,queries_iff]
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.BranchCutDecision
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries
variable {q : ℕ}
theorem light_fits (v : ℕ → ℕ) {n k r : ℕ} (live : k < n) (mem : r∈lightRanks v n k) : r ≤ n := by
  obtain ⟨lf,rf,_⟩ := reaches v live
  obtain ⟨j,small,eq⟩ := List.mem_range'.mp mem
  simp only [Nat.one_mul] at eq
  simp only [lightCount] at small
  simp only [lightStart,cutLow] at eq
  split at eq <;> omega
theorem rank_after_start (w : Word q) {r : ℕ} (fit : r ≤ w.length) : rankOfStart w (startAt w r)=r := by
  let i : Fin (w.length+1) := ⟨r,by omega⟩
  have inv : suffixRank w (suffixOrdering w i)=i := (Equiv.ofBijective (suffixRank w) (suffix_permutation w)).apply_symm_apply i
  have a : (⟨startAt w r,by have := start_fits w r; omega⟩ : Fin (w.length+1))=suffixOrdering w i := by
    apply Fin.ext;simp [startAt,fit,i]
  rw [rankOfStart,dif_pos (start_fits w r),a,inv]
theorem cut_scan_iff (w : Word q) (accept : ℕ → ℕ → Bool) :
    cutScan w accept=true ↔ ∃ i l,i ≤ w.length ∧ lightQuery w l i ∧ accept i l=true := by
  simp only [cutScan,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨k,kf,r,small,yes⟩
    have rank := rank_after_start w (light_fits _ kf small)
    exact ⟨_,_,start_fits w r,(cut_query_iff w _ _).mpr ⟨k,kf,rfl,by rwa [rank]⟩,yes⟩
  · rintro ⟨i,l,fit,h,yes⟩
    obtain ⟨k,kf,rfl,rank⟩ := (cut_query_iff w l i).mp h
    exact ⟨k,kf,_,rank,by rwa [start_rank w fit]⟩
theorem candidate_iff (A B C D : Reg q) (w : Word q) (i l : ℕ) :
    candidate A B C D w i l=true ↔ i+l ≤ w.length ∧ w.take i∈A.matches' ∧ slice w i l∈B.matches' ∧ regRectangle C D w (slice w i l) (i+l)=true := by
  simp [candidate,RegularExpression.rmatch_iff_matches',and_assoc]
theorem scan_forward (A B C D : Reg q) (w : Word q) :
    scanOriented false A B C D w=true ↔ oriented A B C D w (forward w) := by
  rw [scanOriented,cut_scan_iff]
  simp only [Bool.false_eq_true,if_false,candidate_iff]
  constructor
  · rintro ⟨i,l,_,light,fit,h⟩;exact ⟨i,l,fit,light,h⟩
  · rintro ⟨i,l,fit,light,h⟩;exact ⟨i,l,by omega,light,fit,h⟩
theorem scan_backward (A B C D : Reg q) (w : Word q) :
    scanOriented true A B C D w=true ↔ oriented A B C D w.reverse (backward w) := by
  rw [scanOriented,cut_scan_iff]
  simp only [if_true,Bool.and_eq_true,decide_eq_true_eq,candidate_iff,List.length_reverse]
  constructor
  · rintro ⟨h,l,_,light,room,fit,hits⟩
    exact ⟨w.length-(h+l),l,by simpa using fit,by simpa [backward,show w.length-(w.length-(h+l)+l)=h by omega] using light,hits⟩
  · rintro ⟨i,l,fit,light,hits⟩
    rw [List.length_reverse] at fit
    let h := w.length-(i+l)
    have room : h+l ≤ w.length := by dsimp [h]; omega
    refine ⟨h,l,by omega,light,room,?_⟩
    rw [show w.length-(h+l)=i by dsimp [h];omega]
    exact ⟨fit,hits⟩
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.PatternPacketProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
abbrev fPatternPacket : ℕ := 106
def patternPacketTm : Tm :=
  let load (k : ℕ) (depth : ℕ) := Tm.call fPatternTable [.var (k+depth),.var (6+depth)]
  let a := Tm.var 3
  let e := Tm.var 2
  let d := Tm.var 1
  let c := Tm.var 0
  let len n := Tm.call Lib1.fLength [n]
  let join x y := Tm.call Lib1.fAppend [x,y]
  let result := Tm.cons (.var 4) (.cons (.var 5) (.cons (len a) (.cons (len e) (.cons (len d) (.cons (len c) (join a (join e (join d c))))))))
  .letE (load 2 0) (.letE (load 3 1) (.letE (load 4 2) (.letE (load 5 3) result)))
def packetCharge {q : ℕ} (r : Reg q) := patternBudget q (regSize r) (positions r).length+40*(patternWords r).length+64
def packetTime {q : ℕ} (A E D C : Reg q) := packetCharge A+packetCharge E+packetCharge D+packetCharge C+100
structure PacketRoom {q : ℕ} (B : ℕ) (r : Reg q) : Prop where
  positions : 8*(BackreferenceMatching.positions r).length+8 < B
  bits : 8*(patternWords r).length+8 < B
theorem packet_runs {q B : ℕ} {Δ : ℕ → Option Tm} (lib : PatternFunctions Δ) (mkTable : Δ fPatternTable=some patternTableTm)
    (mkPacket : Δ fPatternPacket=some patternPacketTm) (large : 107 < B) (alph : q+2 < B) (dir keep : ℕ) (A E D C : Reg q)
    (a : PacketRoom B A) (e : PacketRoom B E) (d : PacketRoom B D) (c : PacketRoom B C) :
    Runs Δ B fPatternPacket [.nat dir,.nat keep,regVal A,regVal E,regVal D,regVal C,.nat q] (toVal (packetWords dir keep A E D C)) (packetTime A E D C) := by
  have ta := pattern_runs lib mkTable A (by omega) alph a.positions
  have te := pattern_runs lib mkTable E (by omega) alph e.positions
  have td := pattern_runs lib mkTable D (by omega) alph d.positions
  have tc := pattern_runs lib mkTable C (by omega) alph c.positions
  have la := Lib1.length_runs lib.lib B (patternWords A) a.bits
  have le := Lib1.length_runs lib.lib B (patternWords E) e.bits
  have ld := Lib1.length_runs lib.lib B (patternWords D) d.bits
  have lc := Lib1.length_runs lib.lib B (patternWords C) c.bits
  have dc := Lib1.append_runs lib.lib B (patternWords D) (patternWords C)
  have ed := Lib1.append_runs lib.lib B (patternWords E) (patternWords D++patternWords C)
  have ae := Lib1.append_runs lib.lib B (patternWords A) (patternWords E++(patternWords D++patternWords C))
  refine Runs.mk mkPacket ?_;apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?_ ?_;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
     apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?_ ?_;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.cons;
     apply EvLe.var; (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.var);
     (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply Runs.evle ?_ ?_);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 3 => apply Runs.evle ?_ ?_);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply Runs.evle ?_ ?_);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply Runs.evle ?_ ?_);
     (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
     (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
     (on_goal 12 => exact EvLL.nil); (on_goal 10 => rfl); (on_goal 10 => rfl);
     (on_goal 10 => assumption); (on_goal 8 => exact EvLL.nil); (on_goal 7 => rfl);
     (on_goal 7 => assumption); (on_goal 5 => exact EvLL.nil); (on_goal 4 => rfl);
     (on_goal 4 => assumption); rfl; rfl)
  · unfold packetTime packetCharge;omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.BranchPlan
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Functional
variable {q : ℕ}
def pairJobs (p : Branch q) (u : Position p.middle × Position p.last) : List (BranchJob q) :=
  let c := continuation p.middle u.1
  let d := continuation p.last u.2
  let e := copyRegex p.copy p.middle p.last u.1 u.2
  [⟨false,c.matchEpsilon,p.first,e,c,d⟩,⟨true,false,reverseReg d,reverseReg e,reverseReg c,reverseReg p.first⟩]
def branchJobs (p : Branch q) := (statePairs p.middle p.last).flatMap (pairJobs p)
theorem pair_job_correct (p : Branch q) (w : Word q) (i : Position p.middle) (j : Position p.last) :
    ((pairJobs p (i,j)).any (fun x => x.check w))=true ↔
    ((i∈(positionNFA p.middle).accept ∧ RepeatedBlock p.first (copyRegex p.copy p.middle p.last i j) (continuation p.last j) 2 w) ∨
     (oriented p.first (copyRegex p.copy p.middle p.last i j) (continuation p.middle i) (continuation p.last j) w (forward w) ∨
      oriented (reverseReg (continuation p.last j)) (reverseReg (copyRegex p.copy p.middle p.last i j))
       (reverseReg (continuation p.middle i)) (reverseReg p.first) w.reverse (backward w))) := by
  simp only [pairJobs,List.any_cons,List.any_nil,BranchJob.check,Bool.false_and,Bool.false_or,Bool.or_false,
    Bool.or_eq_true,Bool.and_eq_true,scan_forward,scan_backward,adjacent_correct]
  change ((_ ∧ _) ∨ _) ∨ _ ↔ (_ ∧ _) ∨ _ ∨ _
  exact or_assoc
theorem branch_jobs_correct (p : Branch q) (w : Word q) :
    (branchJobs p).any (fun j => j.check w)=true ↔ ABCBD p w := by
  rw [branch_query_decomposition]
  simp only [branchJobs,List.any_eq_true,List.mem_flatMap]
  change _ ↔ _ ∨ ∃ i : Position p.middle, ∃ j : Position p.last, _
  constructor
  · rintro ⟨job,⟨⟨i,j⟩,_,h⟩,ok⟩
    have yes := (pair_job_correct p w i j).mp (List.any_eq_true.mpr ⟨job,h,ok⟩)
    rcases yes with ⟨fin,sq⟩|h
    · exact Or.inl ⟨i,fin,j,sq⟩
    · exact Or.inr ⟨i,j,h⟩
  · rintro (⟨i,fin,j,sq⟩|⟨i,j,h⟩)
    · obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ((pair_job_correct p w i j).mpr (Or.inl ⟨fin,sq⟩))
      exact ⟨x,⟨(i,j),statePairs_all ..,hx⟩,hb⟩
    · obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ((pair_job_correct p w i j).mpr (Or.inr h))
      exact ⟨x,⟨(i,j),statePairs_all ..,hx⟩,hb⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.CutScanCost
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open BoundaryHistory
variable {q : ℕ}
@[simp] theorem oriented_length (back : Bool) (w : Word q) : (orientedText back w).length=w.length := by cases back <;> simp [orientedText]
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.JobTextSource
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
def sourceBanks := ["sourceLetters","sourceReverse"]
theorem TextSource.frame {s t : Env} {w : Word q} {B K : ℕ} {c : Com} (h : TextSource s w)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c ["originalLength"] sourceBanks=true) : TextSource t w :=
  ⟨(preserve_vars run safe _ (by decide)).trans h.length,h.forward.copy (preserve_arrays run safe _ (by decide)),
    h.backward.copy (preserve_arrays run safe _ (by decide))⟩
def snapshotText := Com.seq (.assign "originalLength" (.var "length")) (.seq (copyRange "letters" "sourceLetters")
  (.seq reflectLetters (copyRange "mirrorLetters" "sourceReverse")))
theorem snapshot_text_native {B : ℕ} (w : Word q) (s : Env) (length : s.vars "length"=w.length)
    (raw : Window s "letters" w.length (fun i => w[i.val].val)) (fit : w.length+1 < B) (alph : q < B) (room : ∀ k,w.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B snapshotText s t (40*w.length+20) ∧ TextSource t w := by
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "originalLength") (read_scalar length (show w.length < B by omega))
  let a := s.setVar "originalLength" w.length
  have n : a.vars "length"=w.length := by simpa [a] using length
  obtain ⟨v,copy,direct⟩ := copy_range (B := B) (dstName := "sourceLetters") (by decide) (raw.setVar "originalLength" w.length)
    (fun i => w[i.val].isLt.trans alph) n (by omega) (room _)
  have pre := set.seq copy
  obtain ⟨z,rev,mir⟩ := reflect_letters w v ((copy.frame_var _ (by decide)).trans n) fit alph (by rw [array_length pre];exact room _)
    (raw.copy (pre.frame_arr _ (by decide)))
  have n' := ((copy.seq rev).frame_var _ (by decide)).trans n
  obtain ⟨t,save,back⟩ := copy_range (B := B) (dstName := "sourceReverse") (by decide) mir (fun i => w.reverse[i.val].isLt.trans alph)
    (by simpa only [List.length_reverse] using n') (by rw [List.length_reverse];omega)
    (by rw [array_length (pre.seq rev),List.length_reverse];exact room _)
  have all := copy.seq (rev.seq save)
  exact ⟨t,(set.seq all).mono (by change 2+(12*w.length+6+(16*w.length+6+(12*w.reverse.length+6))) ≤ _;rw [List.length_reverse];omega),
    (all.frame_var _ (by decide)).trans (by simp [a]),direct.copy ((rev.seq save).frame_arr _ (by decide)),back⟩
theorem orient_text_native {B : ℕ} (back : Bool) (w : Word q) (s : Env) (src : TextSource s w) (fit : w.length < B) (alph : q < B)
    (room : ∀ k,w.length ≤ (s.arrs k).length) :
    let v := orientedText back w
    ∃ t,Lax808846Proofs.Reasoning.Run B (orientText back) s t (24*w.length+16) ∧ t.vars "length"=v.length ∧ t.vars "textSize"=v.length ∧
      Window t "letters" v.length (fun i => v[i.val].val) ∧ Window t "gapText" v.length (fun i => v[i.val].val) := by
  intro v
  have equal : v.length=w.length := oriented_length ..
  have raw : Window s (sourceName back) v.length (fun i => v[i.val].val) := by cases back <;> first | exact src.forward | exact src.backward
  have n := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar src.length fit)
  let a := s.setVar "length" w.length
  have m := Lax808846Proofs.Reasoning.Run.assign (x := "textSize") (read_scalar (show a.vars "originalLength"=w.length by simpa [a] using src.length) fit)
  let u := a.setVar "textSize" w.length
  have set := n.seq m
  have cap : v.length < B := equal ▸ fit
  have vf (i : Fin v.length) := v[i.val].isLt.trans alph
  have len : u.vars "length"=v.length := by simp [u,a,equal]
  obtain ⟨z,one,l⟩ := copy_range (B := B) (dstName := "letters") (by cases back <;> decide) (raw.copy (set.frame_arr _ (by simp [Com.warrs])))
    vf len cap (by rw [equal];exact room _)
  obtain ⟨t,two,g⟩ := copy_range (B := B) (dstName := "gapText") (by decide) l vf ((one.frame_var _ (by cases back <;> decide)).trans len)
    cap (by rw [array_length one,equal];exact room _)
  have both := one.seq two
  exact ⟨t,(n.seq (m.seq both)).mono (by change 2+(2+((12*v.length+6)+(12*v.length+6))) ≤ _;rw [equal];omega),
    (both.frame_var _ (by cases back <;> decide)).trans len,(both.frame_var _ (by cases back <;> decide)).trans (by simp [u,equal]),
    l.copy (two.frame_arr _ (by decide)),g⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.OneUseMatchingBudget
section
namespace BackreferenceMatching
variable {q : ℕ}
/-- The size used by the single-branch matcher is at most six times the
square of the original expression size. -/
theorem normalized_branch_size (e : Expr q) {p : Branch q} (hp : p ∈ (normalize e).branches) :
    p.size ≤ 6*e.size^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (normalize_sizes e).2.2 p hp
  have h : e.size ≤ e.size^2 := by simpa using Nat.pow_le_pow_right (expr_size_pos e) (show 1 ≤ 2 by decide)
  unfold Branch.size
  omega
end BackreferenceMatching
end

-- BackreferenceMatching.OneUseBranches
section
namespace BackreferenceMatching
variable {q : ℕ}
def regularBranch (r : Reg q) : Branch q := ⟨r,.epsilon,.epsilon,.epsilon⟩
theorem regularBranch_correct (r : Reg q) (w : Word q) : ABCBD (regularBranch r) w ↔ w∈r.matches' := by
  have eps (v : Word q) : v∈(RegularExpression.epsilon : Reg q).matches' ↔ v=[] := Iff.rfl
  constructor
  · rintro ⟨a,b,c,d,first,copy,gap,last,eq⟩
    obtain rfl := (eps b).mp copy
    obtain rfl := (eps c).mp gap
    obtain rfl := (eps d).mp last
    simpa [regularBranch,eq] using first
  · intro yes
    exact ⟨w,[],[],[],yes,rfl,rfl,rfl,by simp⟩
def matchingBranches (e : Expr q) := regularBranch (normalize e).regular::(normalize e).branches
theorem matches_iff_branch (e : Expr q) (use : BoundedUse 1 e) (w : Word q) :
    Matches e w ↔ ∃ b∈matchingBranches e,ABCBD b w := by
  rw [normalize_correct use]
  change (w∈(normalize e).regular.matches' ∨ _) ↔ _
  simp [matchingBranches,regularBranch_correct]
theorem matching_branches_size (e : Expr q) {b : Branch q} (inList : b∈matchingBranches e) : b.size ≤ 8*e.size^2 := by
  rcases List.mem_cons.mp inList with rfl|original
  · have reg := (normalize_sizes e).2.1
    have pos := expr_size_pos e
    change regSize (normalize e).regular+1+1+1 ≤ _
    nlinarith [Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide)]
  · have h := normalized_branch_size e original; omega
end BackreferenceMatching
end

-- BackreferenceMatching.FunctionalTableLookup
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
instance {n : ℕ} : ToVal (Fin n) where
  toVal i := .nat i.val
  inj := by intro a b eq;exact Fin.ext (Val.nat.inj eq)
theorem nth_entry_runs {α : Type} [ToVal α] {B : ℕ} {Δ : ℕ → Option Tm} (lib : Lib1.Δ ⊑ Δ)
    (large : 1 < B) (xs : List α) (i : ℕ) (v : α) (cell : xs[i]?=some v) :
    Runs Δ B Lib1.fNth [toVal xs,.nat i] (toVal v) (24*xs.length+12) := by
  induction xs generalizing i with
  | nil => simp at cell
  | cons a tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at cell
      subst v
      refine Runs.mk (lib _ _ Lib1.Δ_nth) ?_;apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.fst; apply EvLe.var; rfl)
      · simp <;> omega
    | succ j =>
      have next := ih j (by simpa only [List.getElem?_cons_succ] using cell)
      refine Runs.mk (lib _ _ Lib1.Δ_nth) ?_;apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp <;> omega
abbrev fTableBit : ℕ := 96
def tableBitTm : Tm :=
  let table := Tm.var 0
  let d := Tm.fst table
  let within := Tm.add (.mul (.var 2) d) (.var 3)
  let edge := Tm.add (.mul (.var 1) (.mul d d)) within
  .call Lib1.fNth [table,.add (.add (.lit 1) d) edge]
def bitLookupTime (n : ℕ) := 24*n+80
theorem table_bit_runs {q B : ℕ} {Δ : ℕ → Option Tm} (lib : Lib1.Δ ⊑ Δ) (body : Δ fTableBit=some tableBitTm)
    (r : Reg q) (a : Fin q) (i j : Position r) (one : 1 < B) (limit : (patternWords r).length < B)
    (square : (positions r).length*(positions r).length < B) :
    Runs Δ B fTableBit [toVal (patternWords r),.nat a.val,.nat i.val,.nat j.val] (toVal (PositionMatcher.edge r i a j).toNat)
      (bitLookupTime (patternWords r).length) := by
  let d := (positions r).length
  let adr := 1+d+(a.val*(d*d)+(i.val*d+j.val))
  have val : (patternWords r)[adr]?=some (PositionMatcher.edge r i a j).toNat := table_edge r a i j
  have bound : adr < B := (List.getElem?_eq_some_iff.mp val).1.trans limit
  have cap : 1+d+(a.val*(d*d)+(i.val*d+j.val)) < B := bound
  have top : d*d < B := square
  have access := nth_entry_runs lib one (patternWords r) adr _ val
  change Runs Δ B Lib1.fNth [toVal (patternWords r),.nat (1+d+(a.val*(d*d)+(i.val*d+j.val)))] _ _ at access
  dsimp only [d] at cap top access
  refine Runs.mk body ?_;apply EvLe.mono
  · apply Runs.evle _ access
    ((on_goal 2 => apply EvLL.cons); apply EvLe.var; (on_goal 2 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.add); (on_goal 2 => apply EvLe.add); (on_goal 2 => apply EvLe.lit);
     (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var); (on_goal 10 => apply EvLe.add);
     (on_goal 10 => apply EvLe.mul); (on_goal 10 => apply EvLe.var);
     (on_goal 11 => apply EvLe.mul); (on_goal 11 => apply EvLe.fst);
     (on_goal 11 => apply EvLe.var); (on_goal 13 => apply EvLe.fst);
     (on_goal 13 => apply EvLe.var); (on_goal 23 => apply EvLe.add);
     (on_goal 23 => apply EvLe.mul); (on_goal 23 => apply EvLe.var);
     (on_goal 24 => apply EvLe.fst); (on_goal 24 => apply EvLe.var);
     (on_goal 30 => apply EvLe.var); (on_goal 43 => exact EvLL.nil); rfl; omega; rfl; rfl; omega;
     rfl; rfl; rfl; rfl; omega; rfl; omega; rfl; rfl; rfl; omega; rfl; rfl; omega; rfl; omega;
     rfl; omega; rfl)
  · unfold bitLookupTime;omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PivotExpressionProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal StateElimination
abbrev fBaseEdges : ℕ := 100
abbrev fPivotExpr : ℕ := 101
abbrev fReverseReg : ℕ := 102
def binaryRegTm (tag : ℕ) (a b : Tm) : Tm := .cons (.lit tag) (.cons a b)
def pivotExprTm : Tm :=
  let ks := Tm.var 0
  let i := Tm.var 2
  let j := Tm.var 3
  let k := Tm.fst ks
  let recTerm u v := Tm.call fPivotExpr [.snd ks,.var 1,u,v]
  let repeated := Tm.cons (.lit 5) (recTerm k k)
  .ite (.isNat ks) (.call fBaseEdges [.var 1,i,j])
    (binaryRegTm 3 (recTerm i j) (binaryRegTm 4 (binaryRegTm 4 (recTerm i k) repeated) (recTerm k j)))
theorem pivot_expr_runs {S : Type} [ToVal S] {q B K : ℕ} {Δ : ℕ → Option Tm} (body : Δ fPivotExpr=some pivotExprTm)
    (large : 6 < B) (graph : Val) (edges : S → S → Reg q)
    (basis : ∀ i j,Runs Δ B fBaseEdges [graph,toVal i,toVal j] (regVal (edges i j)) K) (ks : List S) (i j : S) :
    Runs Δ B fPivotExpr [toVal ks,graph,toVal i,toVal j] (regVal (expand edges ks i j)) (5^ks.length*(K+160)) := by
  induction ks generalizing i j with
  | nil =>
    have h := basis i j
    refine Runs.mk body ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp;omega
  | cons k ks ih =>
    have h1 := ih i j
    have h2 := ih i k
    have h3 := ih k k
    have h4 := ih k j
    refine Runs.mk body ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
       (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.cons);
       (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.cons);
       (on_goal 7 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
       (on_goal 10 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
       (on_goal 11 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
       (on_goal 12 => apply EvLe.fst); (on_goal 12 => apply EvLe.var);
       (on_goal 14 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => rfl);
       (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.lit);
       (on_goal 9 => apply Runs.evle ?_ ?_);
       (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
       (on_goal 12 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
       (on_goal 13 => apply EvLe.fst); (on_goal 13 => apply EvLe.var);
       (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
       (on_goal 15 => apply EvLe.var); (on_goal 17 => exact EvLL.nil); (on_goal 10 => rfl);
       (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => rfl);
       (on_goal 10 => assumption); (on_goal 9 => apply Runs.evle ?_ ?_);
       (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
       (on_goal 12 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
       (on_goal 13 => apply EvLe.fst); (on_goal 13 => apply EvLe.var);
       (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
       (on_goal 16 => exact EvLL.nil); (on_goal 10 => rfl); (on_goal 10 => rfl);
       (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => assumption); omega; rfl; omega;
       rfl; omega; rfl; omega; rfl)
    · simp only [List.length_cons,pow_succ]
      have one : 1 ≤ 5^ks.length := Nat.one_le_pow _ _ (by decide)
      have spare : 160 ≤ 5^ks.length*(K+160) := by nlinarith [Nat.mul_le_mul_right (K+160) one]
      rw [Nat.mul_assoc, Nat.mul_comm 5 (K+160),←Nat.mul_assoc]
      omega
def reverseRegTm : Tm :=
  let r := Tm.var 0
  let tag := Tm.fst r
  let data := Tm.snd r
  let go x := Tm.call fReverseReg [x]
  let l := go (.fst data)
  let h := go (.snd data)
  .ite (.lt tag (.lit 3)) r (.ite (.eq tag (.lit 5)) (.cons (.lit 5) (go data))
    (.ite (.eq tag (.lit 3)) (binaryRegTm 3 l h) (binaryRegTm 4 h l)))
theorem reverse_reg_runs {q B : ℕ} {Δ : ℕ → Option Tm} (body : Δ fReverseReg=some reverseRegTm) (limit : 6 < B) (r : Reg q) :
    Runs Δ B fReverseReg [regVal r] (regVal (SubstringIndex.ContextQueries.reverseReg r)) (100*regSize r) := by
  induction r with
  | zero | epsilon | char _ =>
    refine Runs.mk body ?_;apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [regSize]
  | plus a b left right | comp a b left right =>
    refine Runs.mk body ?_;apply EvLe.mono
    · (first
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp; apply EvLe.cons;
            apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
            (on_goal 3 => apply Runs.evle ?_ ?_);
            (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
            (on_goal 3 => apply Runs.evle ?_ ?_);
            (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption); omega; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.cons;
            apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
            (on_goal 3 => apply Runs.evle ?_ ?_);
            (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
            (on_goal 3 => apply Runs.evle ?_ ?_);
            (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption); omega; rfl) <;> assumption))
    · simp only [regSize];omega
  | star a ih =>
    refine Runs.mk body ?_;apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply EvLe.cons; apply EvLe.lit;
       (on_goal 3 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); omega; rfl)
    · simp only [regSize];omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.ProductEdgeProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal StateElimination
abbrev fSyncEdge : ℕ := 97
abbrev fEdgeChoice : ℕ := 98
def productContext {q : ℕ} (c d : Reg q) := toVal (patternWords c,patternWords d,List.finRange q)
def syncEdgeTm : Tm :=
  let ctx := Tm.var 0
  let letter := Tm.var 1
  let src := Tm.var 2
  let dst := Tm.var 3
  .ite (.call fTableBit [.fst ctx,letter,.fst src,.fst dst])
    (.call fTableBit [.fst (.snd ctx),letter,.snd src,.snd dst]) (.lit 0)
structure ProductLaws (Δ : ℕ → Option Tm) : Prop where
  lib : Lib1.Δ ⊑ Δ
  bit : Δ fTableBit=some tableBitTm
  edge : Δ fSyncEdge=some syncEdgeTm
def graphRoom {q : ℕ} (B : ℕ) (r : Reg q) := (patternWords r).length < B ∧ (positions r).length*(positions r).length < B
def syncTime {q : ℕ} (c d : Reg q) := bitLookupTime (patternWords c).length+bitLookupTime (patternWords d).length+80
theorem sync_edge_runs {q B : ℕ} {Δ : ℕ → Option Tm} (law : ProductLaws Δ) (one : 1 < B) (c d : Reg q)
    (cf : graphRoom B c) (df : graphRoom B d) (a : Fin q) (i j : Position c × Position d) :
    Runs Δ B fSyncEdge [productContext c d,toVal a,toVal i,toVal j] (toVal (synchronousEdge c d i a j).toNat) (syncTime c d) := by
  have left := table_bit_runs law.lib law.bit c a i.1 j.1 one cf.1 cf.2
  have right := table_bit_runs law.lib law.bit d a i.2 j.2 one df.1 df.2
  cases h : PositionMatcher.edge c i.1 a j.1
  · rw [h] at left
    simp only [synchronousEdge,h,Bool.false_and]
    refine Runs.mk law.edge ?_;apply EvLe.mono
    · (apply EvLe.iteF; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit;
       omega; rfl)
    · unfold syncTime;omega
  · rw [h] at left
    simp only [synchronousEdge,h,Bool.true_and]
    refine Runs.mk law.edge ?_;apply EvLe.mono
    · (apply EvLe.iteT; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · unfold syncTime;omega
def regLeafTm (tag value : ℕ) : Tm := .cons (.lit tag) (.lit value)
def edgeChoiceTm : Tm :=
  let xs := Tm.var 0
  let ctx := Tm.var 1
  let i := Tm.var 2
  let j := Tm.var 3
  let a := Tm.fst xs
  let tail := Tm.call fEdgeChoice [.snd xs,ctx,i,j]
  .ite (.isNat xs) (regLeafTm 0 0) (.ite (.call fSyncEdge [ctx,a,i,j]) (binaryRegTm 3 (.cons (.lit 2) a) tail) tail)
def choices {q : ℕ} (c d : Reg q) (xs : List (Fin q)) (i j : Position c × Position d) : Reg q :=
  choice ((xs.filter (fun a => synchronousEdge c d i a j)).map .char)
def choiceTime {q : ℕ} (c d : Reg q) (L : ℕ) := (syncTime c d+100)*L+24
theorem edge_choice_runs {q B : ℕ} {Δ : ℕ → Option Tm} (law : ProductLaws Δ) (choiceBody : Δ fEdgeChoice=some edgeChoiceTm)
    (large : 6 < B) (c d : Reg q) (cf : graphRoom B c) (df : graphRoom B d) (i j : Position c × Position d) (xs : List (Fin q)) :
    Runs Δ B fEdgeChoice [toVal xs,productContext c d,toVal i,toVal j] (regVal (choices c d xs i j)) (choiceTime c d xs.length) := by
  induction xs with
  | nil =>
    refine Runs.mk choiceBody ?_;apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl)
    · simp [choiceTime]
  | cons a xs ih =>
    have test := sync_edge_runs law (by omega : 1 < B) c d cf df a i j
    cases hit : synchronousEdge c d i a j
    · rw [hit] at test
      change Runs _ _ _ _ (regVal (choice (((a::xs).filter _).map _))) _
      simp only [List.filter_cons,hit,Bool.false_eq_true,if_false]
      refine Runs.mk choiceBody ?_;apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [choiceTime,List.length_cons,Nat.mul_succ];omega
    · rw [hit] at test
      change Runs _ _ _ _ (regVal (choice (((a::xs).filter _).map _))) _
      simp only [List.filter_cons,hit,if_true,List.map_cons,choice]
      refine Runs.mk choiceBody ?_;apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
         apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
         (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply Runs.evle ?_ ?_);
         (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
         (on_goal 8 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
         (on_goal 11 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
         (on_goal 12 => apply EvLe.var); (on_goal 13 => exact EvLL.nil); (on_goal 8 => rfl);
         (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => rfl);
         (on_goal 8 => assumption); omega; rfl; omega; rfl; rfl)
      · simp only [choiceTime,List.length_cons,Nat.mul_succ];omega
def baseEdgesTm : Tm :=
  let ctx := Tm.var 0
  let s := Tm.var 1
  let t := Tm.var 2
  let same := Tm.ite (.eq (.fst s) (.fst t)) (.eq (.snd s) (.snd t)) (.lit 0)
  binaryRegTm 3 (.ite same (regLeafTm 1 0) (regLeafTm 0 0)) (.call fEdgeChoice [.snd (.snd ctx),ctx,s,t])
theorem product_base_runs {q B : ℕ} {Δ : ℕ → Option Tm} (law : ProductLaws Δ) (choiceBody : Δ fEdgeChoice=some edgeChoiceTm)
    (baseBody : Δ fBaseEdges=some baseEdgesTm) (large : 6 < B) (c d : Reg q) (cf : graphRoom B c) (df : graphRoom B d)
    (i j : Position c × Position d) :
    Runs Δ B fBaseEdges [productContext c d,toVal i,toVal j] (regVal (edges (synchronousEdge c d) i j)) (choiceTime c d q+80) := by
  have choose := edge_choice_runs law choiceBody large c d cf df i j (List.finRange q)
  rw [List.length_finRange] at choose
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  by_cases left : i₁.val=j₁.val <;> by_cases right : i₂.val=j₂.val
  all_goals simp only [edges,Prod.mk.injEq,Fin.ext_iff,left,right,true_and,false_and,and_false,if_false,if_true]
  all_goals refine Runs.mk baseBody ?_;apply EvLe.mono
  all_goals first | ((first
                      | ((apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
                           (on_goal 3 => apply EvLe.iteT);
                           (on_goal 3 => apply EvLe.iteT);
                           (on_goal 3 => apply EvLe.eq);
                           (on_goal 3 => apply EvLe.fst);
                           (on_goal 3 => apply EvLe.var);
                           (on_goal 5 => apply EvLe.fst);
                           (on_goal 5 => apply EvLe.var); (on_goal 3 => rfl);
                           (on_goal 3 => rfl); (on_goal 3 => rfl);
                           (on_goal 3 => simp [ * ]); (on_goal 3 => apply EvLe.eq);
                           (on_goal 3 => apply EvLe.snd);
                           (on_goal 3 => apply EvLe.var);
                           (on_goal 5 => apply EvLe.snd);
                           (on_goal 5 => apply EvLe.var); (on_goal 3 => rfl);
                           (on_goal 3 => rfl); (on_goal 3 => rfl);
                           (on_goal 3 => simp [ * ]); (on_goal 3 => apply EvLe.cons);
                           (on_goal 3 => apply EvLe.lit);
                           (on_goal 5 => apply EvLe.lit);
                           (on_goal 7 => apply Runs.evle ?_ ?_);
                           (on_goal 10 => apply EvLL.cons);
                           (on_goal 8 => apply EvLe.snd);
                           (on_goal 8 => apply EvLe.snd);
                           (on_goal 8 => apply EvLe.var);
                           (on_goal 11 => apply EvLL.cons);
                           (on_goal 11 => apply EvLe.var);
                           (on_goal 12 => apply EvLL.cons);
                           (on_goal 12 => apply EvLe.var);
                           (on_goal 13 => apply EvLL.cons);
                           (on_goal 13 => apply EvLe.var);
                           (on_goal 14 => exact EvLL.nil); (on_goal 8 => rfl);
                           (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => rfl);
                           (on_goal 8 => assumption); omega; rfl; omega; rfl; omega;
                           rfl) <;> assumption)
                      | ((omega) <;> assumption)
                      | ((apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
                           (on_goal 3 => apply EvLe.iteF);
                           (on_goal 3 => apply EvLe.iteT);
                           (on_goal 3 => apply EvLe.eq);
                           (on_goal 3 => apply EvLe.fst);
                           (on_goal 3 => apply EvLe.var);
                           (on_goal 5 => apply EvLe.fst);
                           (on_goal 5 => apply EvLe.var); (on_goal 3 => rfl);
                           (on_goal 3 => rfl); (on_goal 3 => rfl);
                           (on_goal 3 => simp [ * ]); (on_goal 3 => apply EvLe.eq);
                           (on_goal 3 => apply EvLe.snd);
                           (on_goal 3 => apply EvLe.var);
                           (on_goal 5 => apply EvLe.snd);
                           (on_goal 5 => apply EvLe.var); (on_goal 3 => rfl);
                           (on_goal 3 => rfl); (on_goal 3 => rfl);
                           (on_goal 3 => simp [ * ]); (on_goal 3 => apply EvLe.cons);
                           (on_goal 3 => apply EvLe.lit);
                           (on_goal 5 => apply EvLe.lit);
                           (on_goal 7 => apply Runs.evle ?_ ?_);
                           (on_goal 10 => apply EvLL.cons);
                           (on_goal 8 => apply EvLe.snd);
                           (on_goal 8 => apply EvLe.snd);
                           (on_goal 8 => apply EvLe.var);
                           (on_goal 11 => apply EvLL.cons);
                           (on_goal 11 => apply EvLe.var);
                           (on_goal 12 => apply EvLL.cons);
                           (on_goal 12 => apply EvLe.var);
                           (on_goal 13 => apply EvLL.cons);
                           (on_goal 13 => apply EvLe.var);
                           (on_goal 14 => exact EvLL.nil); (on_goal 8 => rfl);
                           (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => rfl);
                           (on_goal 8 => assumption); omega; rfl; omega; rfl; omega;
                           rfl) <;> assumption)
                      | ((apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
                           (on_goal 3 => apply EvLe.iteF);
                           (on_goal 3 => apply EvLe.iteF);
                           (on_goal 3 => apply EvLe.eq);
                           (on_goal 3 => apply EvLe.fst);
                           (on_goal 3 => apply EvLe.var);
                           (on_goal 5 => apply EvLe.fst);
                           (on_goal 5 => apply EvLe.var); (on_goal 3 => rfl);
                           (on_goal 3 => rfl); (on_goal 3 => rfl);
                           (on_goal 3 => simp [ * ]); (on_goal 3 => apply EvLe.lit);
                           (on_goal 3 => omega); (on_goal 3 => rfl);
                           (on_goal 3 => rfl); (on_goal 3 => apply EvLe.cons);
                           (on_goal 3 => apply EvLe.lit);
                           (on_goal 5 => apply EvLe.lit);
                           (on_goal 7 => apply Runs.evle ?_ ?_);
                           (on_goal 10 => apply EvLL.cons);
                           (on_goal 8 => apply EvLe.snd);
                           (on_goal 8 => apply EvLe.snd);
                           (on_goal 8 => apply EvLe.var);
                           (on_goal 11 => apply EvLL.cons);
                           (on_goal 11 => apply EvLe.var);
                           (on_goal 12 => apply EvLL.cons);
                           (on_goal 12 => apply EvLe.var);
                           (on_goal 13 => apply EvLL.cons);
                           (on_goal 13 => apply EvLe.var);
                           (on_goal 14 => exact EvLL.nil); (on_goal 8 => rfl);
                           (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => rfl);
                           (on_goal 8 => assumption); omega; rfl; omega; rfl; omega;
                           rfl) <;> assumption));done) | omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.ProductStateProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
abbrev fMakePair : ℕ := 103
abbrev fPairRow : ℕ := 104
abbrev fStatePairs : ℕ := 105
def makePairTm : Tm := .cons (.var 0) (.var 1)
def pairRowTm : Tm := .call Lib1.fMap [.lit fMakePair,.var 1,.var 0]
def statePairsTm : Tm := .call Lib1.fFlatMap [.lit fPairRow,.call Lib1.fRange [.var 1],.call Lib1.fRange [.var 0]]
theorem encode_fin_range (n : ℕ) : toVal (List.finRange n)=toVal (List.range n) := by
  have map (xs : List (Fin n)) : toVal xs=toVal (xs.map Fin.val) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (Val.cons (.nat a.val)) ih
  rw [map]
  have same : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro i l r;simp
  rw [same]
theorem fin_range_runs {B n : ℕ} {Δ : ℕ → Option Tm} (lib : Lib1.Δ ⊑ Δ) (size : n+2 < B) :
    Runs Δ B Lib1.fRange [.nat n] (toVal (List.finRange n)) (24*n+16) := by
  rw [encode_fin_range];exact Lib1.range_runs lib B n size
structure PairLaws (Δ : ℕ → Option Tm) : Prop where
  lib : Lib1.Δ ⊑ Δ
  pair : Δ fMakePair=some makePairTm
  row : Δ fPairRow=some pairRowTm
  all : Δ fStatePairs=some statePairsTm
theorem make_pair_runs {B : ℕ} {Δ : ℕ → Option Tm} (law : PairLaws Δ) {a b : ℕ} (x : Fin a) (y : Fin b) :
    Runs Δ B fMakePair [toVal x,toVal y] (toVal (x,y)) 3 := by
  refine Runs.mk law.pair ?_;apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
  · decide
theorem pair_row_runs {B a b : ℕ} {Δ : ℕ → Option Tm} (law : PairLaws Δ) (large : 106 < B) (x : Fin a) (ys : List (Fin b)) :
    Runs Δ B fPairRow [toVal ys,toVal x] (toVal (ys.map (Prod.mk x))) (23*ys.length+18) := by
  have map := map_uniform (B := B) law.lib fMakePair (toVal x) (Prod.mk x) ys 3 (fun y _ => make_pair_runs law x y)
  have fid : fMakePair < B := by change 103 < B;omega
  refine Runs.mk law.row ?_;apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega
def pairTime (a b : ℕ) := ((23*b+18)+10*b+20)*a+24*a+24*b+80
theorem state_pairs_runs {q B : ℕ} {Δ : ℕ → Option Tm} (law : PairLaws Δ) (large : 106 < B) (c d : Reg q)
    (csize : (positions c).length+2 < B) (dsize : (positions d).length+2 < B) :
    Runs Δ B fStatePairs [.nat (positions c).length,.nat (positions d).length] (toVal (statePairs c d))
      (pairTime (positions c).length (positions d).length) := by
  let n := (positions c).length
  let m := (positions d).length
  let xs := List.finRange n
  let ys := List.finRange m
  have cRange := fin_range_runs law.lib csize
  have dRange := fin_range_runs law.lib dsize
  have ly : ys.length=m := List.length_finRange
  have lx : xs.length=n := List.length_finRange
  let g (x : Fin n) := ys.map (Prod.mk x)
  have all := flat_uniform (B := B) law.lib fPairRow (toVal ys) g xs (23*m+18) m
    (fun x _ => by simpa only [ly] using pair_row_runs law large x ys) (fun x _ => by simp [g,ly])
  rw [lx] at all
  have fid : fPairRow < B := by change 104 < B;omega
  refine Runs.mk law.all ?_;apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply Runs.evle ?_ ?_); (on_goal 8 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl);
     (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply Runs.evle ?_ ?_); (on_goal 8 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl);
     (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · unfold pairTime;change _ ≤ ((23*m+18)+10*m+20)*n+24*n+24*m+80;omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.StatePairPackets
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal StateElimination SubstringIndex.ContextQueries
abbrev fPairPackets : ℕ := 107
def jobContext {q : ℕ} (p : Branch q) : Val :=
  .cons (toVal p) (.cons (toVal (positions p.middle)) (.cons (toVal (positions p.last))
    (.cons (toVal (statePairs p.middle p.last)) (.cons (productContext p.middle p.last) (.nat q)))))
def dropTm (x : Tm) : ℕ → Tm
  | 0 => x
  | n+1 => .snd (dropTm x n)
def contextField (depth field : ℕ) := Tm.fst (dropTm (.var depth) field)
def pairPacketsTm : Tm :=
  let pair := Tm.var 1
  let C := Tm.call Lib1.fNth [contextField 0 1,.fst pair]
  let D := Tm.call Lib1.fNth [contextField 1 2,.snd (.var 2)]
  let branch d := contextField d 0
  let initial := Tm.cons (.lit 0) (.lit 0)
  let path := Tm.call fPivotExpr [contextField 2 3,contextField 2 4,initial,.var 3]
  let E := binaryRegTm 4 (.fst (.snd (branch 2))) path
  let a := Tm.fst (branch 3)
  let e := Tm.var 0
  let d := Tm.var 1
  let c := Tm.var 2
  let q := dropTm (.var 3) 5
  let keep := Tm.call fNullableBit [.lit 0,c]
  let rev t := Tm.call fReverseReg [t]
  let forward := Tm.call fPatternPacket [.lit 0,keep,a,e,d,c,q]
  let backward := Tm.call fPatternPacket [.lit 1,.lit 0,rev d,rev e,rev a,rev c,q]
  .letE C (.letE D (.letE E (.call Lib1.fAppend [forward,backward])))
def pairPackets {q : ℕ} (p : Branch q) (ij : Position p.middle × Position p.last) :=
  let c := continuation p.middle ij.1
  let d := continuation p.last ij.2
  let e := copyRegex p.copy p.middle p.last ij.1 ij.2
  packetWords 0 c.matchEpsilon.toNat p.first e d c ++
    packetWords 1 0 (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c)
structure JobLaws (Δ : ℕ → Option Tm) : Prop where
  patterns : PatternFunctions Δ
  mkTable : Δ fPatternTable=some patternTableTm
  mkPacket : Δ fPatternPacket=some patternPacketTm
  product : ProductLaws Δ
  choice : Δ fEdgeChoice=some edgeChoiceTm
  base : Δ fBaseEdges=some baseEdgesTm
  pivot : Δ fPivotExpr=some pivotExprTm
  reverse : Δ fReverseReg=some reverseRegTm
  packets : Δ fPairPackets=some pairPacketsTm
def pairPacketTime {q : ℕ} (p : Branch q) (ij : Position p.middle × Position p.last) :=
  let c := continuation p.middle ij.1
  let d := continuation p.last ij.2
  let e := copyRegex p.copy p.middle p.last ij.1 ij.2
  24*((positions p.middle).length+(positions p.last).length)+
    5^(statePairs p.middle p.last).length*(choiceTime p.middle p.last q+240)+120*regSize c+
    100*(regSize d+regSize e+regSize p.first+regSize c)+
    packetTime p.first e d c+packetTime (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c)+
    10*(packetWords 0 c.matchEpsilon.toNat p.first e d c).length+200
theorem pair_packets_runs {q B : ℕ} {Δ : ℕ → Option Tm} (law : JobLaws Δ) (p : Branch q)
    (large : 108 < B) (alph : q+2 < B) (cf : graphRoom B p.middle) (df : graphRoom B p.last)
    (ij : Position p.middle × Position p.last)
    (room : let c := continuation p.middle ij.1; let d := continuation p.last ij.2; let e := copyRegex p.copy p.middle p.last ij.1 ij.2
            ∀ r ∈ [p.first,e,d,c,reverseReg d,reverseReg e,reverseReg p.first,reverseReg c], PacketRoom B r) :
    Runs Δ B fPairPackets [jobContext p,toVal ij] (toVal (pairPackets p ij)) (pairPacketTime p ij) := by
  let c := continuation p.middle ij.1
  let d := continuation p.last ij.2
  let e := copyRegex p.copy p.middle p.last ij.1 ij.2
  have atC := nth_entry_runs (B := B) law.patterns.lib (by omega) (positions p.middle) ij.1.val c (by simp [c,continuation])
  have atD := nth_entry_runs (B := B) law.patterns.lib (by omega) (positions p.last) ij.2.val d (by simp [d,continuation])
  have zeroStart : toVal (startPosition p.middle,startPosition p.last)=Val.cons (.nat 0) (.nat 0) := rfl
  have path := pivot_expr_runs law.pivot (by omega : 6 < B) (productContext p.middle p.last)
    (edges (synchronousEdge p.middle p.last)) (product_base_runs law.product law.choice law.base (by omega) p.middle p.last cf df)
    (statePairs p.middle p.last) (startPosition p.middle,startPosition p.last) ij
  rw [zeroStart,show choiceTime p.middle p.last q+80+160=choiceTime p.middle p.last q+240 by omega] at path
  have keep := nullable_bit_runs (B := B) law.patterns (by omega) c
  change ∀ r ∈ [p.first,e,d,c,reverseReg d,reverseReg e,reverseReg p.first,reverseReg c], PacketRoom B r at room
  have forward := packet_runs law.patterns law.mkTable law.mkPacket (by omega) alph 0 c.matchEpsilon.toNat p.first e d c
    (room _ (by simp)) (room _ (by simp)) (room _ (by simp)) (room _ (by simp))
  have backward := packet_runs law.patterns law.mkTable law.mkPacket (by omega) alph 1 0 (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c)
    (room _ (by simp)) (room _ (by simp)) (room _ (by simp)) (room _ (by simp))
  have ra := reverse_reg_runs (B := B) law.reverse (by omega) p.first
  have re := reverse_reg_runs (B := B) law.reverse (by omega) e
  have rc := reverse_reg_runs (B := B) law.reverse (by omega) c
  have rd := reverse_reg_runs (B := B) law.reverse (by omega) d
  have both := Lib1.append_runs law.patterns.lib B (packetWords 0 c.matchEpsilon.toNat p.first e d c)
        (packetWords 1 0 (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c))
  refine Runs.mk law.packets ?_;apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
     (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?_ ?_;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
     (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
     apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.fst);
     (on_goal 3 => apply EvLe.var); (on_goal 7 => apply Runs.evle ?_ ?_);
     (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 14 => apply EvLL.cons);
     (on_goal 14 => apply EvLe.fst); (on_goal 14 => apply EvLe.snd);
     (on_goal 14 => apply EvLe.snd); (on_goal 14 => apply EvLe.snd);
     (on_goal 14 => apply EvLe.snd); (on_goal 14 => apply EvLe.var);
     (on_goal 20 => apply EvLL.cons); (on_goal 20 => apply EvLe.cons);
     (on_goal 20 => apply EvLe.lit); (on_goal 22 => apply EvLe.lit);
     (on_goal 26 => apply EvLL.cons); (on_goal 26 => apply EvLe.var);
     (on_goal 27 => exact EvLL.nil); (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => omega);
     (on_goal 9 => rfl); (on_goal 9 => omega); (on_goal 9 => rfl); (on_goal 9 => rfl);
     (on_goal 9 => assumption); omega; rfl; rfl)
    apply Runs.evle ?args both
    case args =>
      apply EvLL.cons
      case ht =>
        apply Runs.evle ?inputs forward
        case inputs => (apply EvLL.cons; apply EvLe.lit; (on_goal 3 => apply EvLL.cons);
                        (on_goal 3 => apply Runs.evle ?_ ?_);
                        (on_goal 6 => apply EvLL.cons);
                        (on_goal 4 => apply EvLe.lit);
                        (on_goal 6 => apply EvLL.cons);
                        (on_goal 6 => apply EvLe.var);
                        (on_goal 7 => exact EvLL.nil); (on_goal 4 => omega);
                        (on_goal 4 => rfl); (on_goal 4 => rfl);
                        (on_goal 4 => assumption);
                        (on_goal 3 => apply EvLL.cons);
                        (on_goal 3 => apply EvLe.fst);
                        (on_goal 3 => apply EvLe.fst);
                        (on_goal 3 => apply EvLe.var);
                        (on_goal 6 => apply EvLL.cons);
                        (on_goal 6 => apply EvLe.var);
                        (on_goal 7 => apply EvLL.cons);
                        (on_goal 7 => apply EvLe.var);
                        (on_goal 8 => apply EvLL.cons);
                        (on_goal 8 => apply EvLe.var);
                        (on_goal 9 => apply EvLL.cons);
                        (on_goal 9 => apply EvLe.snd);
                        (on_goal 9 => apply EvLe.snd);
                        (on_goal 9 => apply EvLe.snd);
                        (on_goal 9 => apply EvLe.snd);
                        (on_goal 9 => apply EvLe.snd);
                        (on_goal 9 => apply EvLe.var);
                        (on_goal 15 => exact EvLL.nil); omega; rfl; rfl; rfl;
                        rfl; rfl; rfl)
      case hts =>
        apply EvLL.cons
        case ht =>
          apply Runs.evle ?inputs backward
          case inputs => (apply EvLL.cons; apply EvLe.lit; (on_goal 3 => apply EvLL.cons);
                          (on_goal 3 => apply EvLe.lit);
                          (on_goal 5 => apply EvLL.cons);
                          (on_goal 5 => apply Runs.evle ?_ ?_);
                          (on_goal 8 => apply EvLL.cons);
                          (on_goal 6 => apply EvLe.var);
                          (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl);
                          (on_goal 6 => assumption);
                          (on_goal 5 => apply EvLL.cons);
                          (on_goal 5 => apply Runs.evle ?_ ?_);
                          (on_goal 8 => apply EvLL.cons);
                          (on_goal 6 => apply EvLe.var);
                          (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl);
                          (on_goal 6 => assumption);
                          (on_goal 5 => apply EvLL.cons);
                          (on_goal 5 => apply Runs.evle ?_ ?_);
                          (on_goal 8 => apply EvLL.cons);
                          (on_goal 6 => apply EvLe.fst);
                          (on_goal 6 => apply EvLe.fst);
                          (on_goal 6 => apply EvLe.var);
                          (on_goal 9 => exact EvLL.nil); (on_goal 6 => rfl);
                          (on_goal 6 => assumption);
                          (on_goal 5 => apply EvLL.cons);
                          (on_goal 5 => apply Runs.evle ?_ ?_);
                          (on_goal 8 => apply EvLL.cons);
                          (on_goal 6 => apply EvLe.var);
                          (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl);
                          (on_goal 6 => assumption);
                          (on_goal 5 => apply EvLL.cons);
                          (on_goal 5 => apply EvLe.snd);
                          (on_goal 5 => apply EvLe.snd);
                          (on_goal 5 => apply EvLe.snd);
                          (on_goal 5 => apply EvLe.snd);
                          (on_goal 5 => apply EvLe.snd);
                          (on_goal 5 => apply EvLe.var);
                          (on_goal 11 => exact EvLL.nil); omega; rfl; omega;
                          rfl; rfl)
        case hts => exact EvLL.nil
  · unfold pairPacketTime;change _ ≤ 24*((positions p.middle).length+(positions p.last).length)+
      5^(statePairs p.middle p.last).length*(choiceTime p.middle p.last q+240)+120*regSize c+
      100*(regSize d+regSize e+regSize p.first+regSize c)+packetTime p.first e d c+
      packetTime (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c)+
      10*(packetWords 0 c.matchEpsilon.toNat p.first e d c).length+200
    omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.CollectBranchPackets
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
abbrev fCollectJobs : ℕ := 108
def collectJobsTm : Tm :=
  let branch d := Tm.var d
  let C d := Tm.fst (.snd (.snd (branch d)))
  let D d := Tm.snd (.snd (.snd (branch d)))
  let q d := Tm.var (d+1)
  let nodes r := Tm.cons r (.call fContinuations [r,.lit 0,.lit 0])
  let table r n := Tm.call fPatternTable [r,n]
  let pairs := Tm.call fStatePairs [.call Lib1.fLength [.var 3],.call Lib1.fLength [.var 2]]
  let alphabet := Tm.call Lib1.fRange [q 5]
  let graph := Tm.cons (.var 3) (.cons (.var 2) (.var 0))
  let ctx := Tm.cons (branch 6) (.cons (.var 5) (.cons (.var 4) (.cons (.var 1) (.cons graph (q 6)))))
  .letE (nodes (C 0)) (.letE (nodes (D 1)) (.letE (table (C 2) (q 2)) (.letE (table (D 3) (q 3))
    (.letE pairs (.letE alphabet (.call Lib1.fFlatMap [.lit fPairPackets,ctx,.var 1]))))))
def collectionTime {q : ℕ} (p : Branch q) (T L : ℕ) :=
  let c := p.middle
  let d := p.last
  let n := (positions c).length
  let m := (positions d).length
  2000*((regSize c)^2+(regSize d)^2)+patternBudget q (regSize c) n+patternBudget q (regSize d) m+
    20*(n+m)+pairTime n m+24*q+(T+10*L+20)*(statePairs c d).length+160
theorem collect_jobs_runs {q B T L : ℕ} {Δ : ℕ → Option Tm} (law : JobLaws Δ) (pairs : PairLaws Δ) (main : Δ fCollectJobs=some collectJobsTm)
    (p : Branch q) (large : 109 < B) (alf : q+2 < B) (nc : 8*(positions p.middle).length+8 < B) (nd : 8*(positions p.last).length+8 < B)
    (cf : graphRoom B p.middle) (df : graphRoom B p.last)
    (room : ∀ ij : Position p.middle × Position p.last,
       let c := continuation p.middle ij.1; let d := continuation p.last ij.2; let e := copyRegex p.copy p.middle p.last ij.1 ij.2
       ∀ r∈[p.first,e,d,c,SubstringIndex.ContextQueries.reverseReg d,SubstringIndex.ContextQueries.reverseReg e,
          SubstringIndex.ContextQueries.reverseReg p.first,SubstringIndex.ContextQueries.reverseReg c],PacketRoom B r)
    (time : ∀ ij,pairPacketTime p ij ≤ T) (length : ∀ ij,(pairPackets p ij).length ≤ L) :
    Runs Δ B fCollectJobs [toVal p,.nat q] (toVal ((statePairs p.middle p.last).flatMap (pairPackets p))) (collectionTime p T L) := by
  let c := p.middle
  let d := p.last
  have nodes (r : Reg q) := selected_runs (B := B) law.patterns.lib law.patterns.front law.patterns.nullable law.patterns.attach
    (by omega) r false 0
  have sc := nodes c
  have sd := nodes d
  rw [selected_all] at sc sd
  have tc := pattern_runs law.patterns law.mkTable c (by omega) alf nc
  have td := pattern_runs law.patterns law.mkTable d (by omega) alf nd
  have lc := Lib1.length_runs law.patterns.lib B (positions c) nc
  have ld := Lib1.length_runs law.patterns.lib B (positions d) nd
  have ns := state_pairs_runs (B := B) pairs (by omega) c d (by change (positions p.middle).length+2 < B;omega)
    (by change (positions p.last).length+2 < B;omega)
  have symbols := fin_range_runs law.patterns.lib alf
  have flat := flat_uniform law.patterns.lib fPairPackets (jobContext p) (pairPackets p) (statePairs c d) T L
    (fun ij _ => (pair_packets_runs law p (by omega) alf cf df ij (room ij)).mono (time ij)) (fun ij _ => length ij)
  have fid : fPairPackets < B := by change 107 < B;omega
  refine Runs.mk main ?_;apply EvLe.mono
  · (apply EvLe.letE; apply EvLe.cons; apply EvLe.fst; apply EvLe.snd; apply EvLe.snd; apply EvLe.var;
     (on_goal 5 => apply Runs.evle ?_ ?_); (on_goal 9 => apply EvLL.cons);
     (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.snd);
     (on_goal 7 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
     (on_goal 11 => apply EvLe.lit); (on_goal 13 => apply EvLL.cons);
     (on_goal 13 => apply EvLe.lit); (on_goal 15 => exact EvLL.nil); (on_goal 7 => rfl);
     (on_goal 7 => omega); (on_goal 7 => rfl); (on_goal 7 => omega); (on_goal 7 => rfl);
     (on_goal 7 => assumption); (on_goal 6 => apply EvLe.letE); (on_goal 6 => apply EvLe.cons);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 10 => apply Runs.evle ?_ ?_);
     (on_goal 15 => apply EvLL.cons); (on_goal 13 => apply EvLe.snd);
     (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.snd);
     (on_goal 13 => apply EvLe.var); (on_goal 17 => apply EvLL.cons);
     (on_goal 17 => apply EvLe.lit); (on_goal 19 => apply EvLL.cons);
     (on_goal 19 => apply EvLe.lit); (on_goal 21 => exact EvLL.nil); (on_goal 13 => rfl);
     (on_goal 13 => omega); (on_goal 13 => rfl); (on_goal 13 => omega); (on_goal 13 => rfl);
     (on_goal 13 => assumption); (on_goal 12 => apply EvLe.letE);
     (on_goal 12 => apply Runs.evle ?_ ?_); (on_goal 18 => apply EvLL.cons);
     (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.snd);
     (on_goal 16 => apply EvLe.snd); (on_goal 16 => apply EvLe.var);
     (on_goal 20 => apply EvLL.cons); (on_goal 20 => apply EvLe.var);
     (on_goal 21 => exact EvLL.nil); (on_goal 16 => rfl); (on_goal 16 => rfl);
     (on_goal 16 => assumption); (on_goal 14 => apply EvLe.letE);
     (on_goal 14 => apply Runs.evle ?_ ?_); (on_goal 20 => apply EvLL.cons);
     (on_goal 18 => apply EvLe.snd); (on_goal 18 => apply EvLe.snd);
     (on_goal 18 => apply EvLe.snd); (on_goal 18 => apply EvLe.var);
     (on_goal 22 => apply EvLL.cons); (on_goal 22 => apply EvLe.var);
     (on_goal 23 => exact EvLL.nil); (on_goal 18 => rfl); (on_goal 18 => rfl);
     (on_goal 18 => assumption); (on_goal 16 => apply EvLe.letE);
     (on_goal 16 => apply Runs.evle ?_ ?_); (on_goal 22 => apply EvLL.cons);
     (on_goal 20 => apply Runs.evle ?_ ?_); (on_goal 26 => apply EvLL.cons);
     (on_goal 24 => apply EvLe.var); (on_goal 25 => exact EvLL.nil); (on_goal 24 => rfl);
     (on_goal 24 => assumption); (on_goal 16 => apply EvLL.cons);
     (on_goal 16 => apply Runs.evle ?_ ?_); (on_goal 21 => apply EvLL.cons);
     (on_goal 19 => apply EvLe.var); (on_goal 20 => exact EvLL.nil); (on_goal 19 => rfl);
     (on_goal 19 => assumption); (on_goal 11 => exact EvLL.nil); (on_goal 11 => assumption);
     (on_goal 9 => apply EvLe.letE); (on_goal 9 => apply Runs.evle ?_ ?_);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
     (on_goal 12 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => assumption);
     (on_goal 9 => apply Runs.evle ?_ ?_); (on_goal 12 => apply EvLL.cons);
     (on_goal 10 => apply EvLe.lit); (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply EvLe.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => apply EvLe.cons); (on_goal 13 => apply EvLe.var);
     (on_goal 14 => apply EvLe.cons); (on_goal 14 => apply EvLe.var);
     (on_goal 15 => apply EvLe.cons); (on_goal 15 => apply EvLe.var);
     (on_goal 16 => apply EvLe.cons); (on_goal 16 => apply EvLe.cons);
     (on_goal 16 => apply EvLe.var); (on_goal 17 => apply EvLe.cons);
     (on_goal 17 => apply EvLe.var); (on_goal 18 => apply EvLe.var);
     (on_goal 22 => apply EvLe.var); (on_goal 28 => apply EvLL.cons);
     (on_goal 28 => apply EvLe.var); (on_goal 29 => exact EvLL.nil); (on_goal 10 => omega);
     (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => rfl);
     (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => rfl);
     (on_goal 10 => rfl); (on_goal 10 => rfl); (on_goal 10 => assumption); rfl; rfl)
  · unfold collectionTime;change _ ≤ 2000*((regSize c)^2+(regSize d)^2)+patternBudget q (regSize c) (positions c).length+
      patternBudget q (regSize d) (positions d).length+20*((positions c).length+(positions d).length)+
      pairTime (positions c).length (positions d).length+24*q+(T+10*L+20)*(statePairs c d).length+160
    omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.FunctionalProjection
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun
variable {q : ℕ}
def fProject : ℕ := 64
def projectTm : Tm :=
  let e := Tm.var 0
  let tag := Tm.fst e
  let payload := Tm.snd e
  let recurse u := Tm.call fProject [u,.var 1,.var 2]
  let zero := Tm.cons (.lit 0) (.lit 0)
  .ite (.lt tag (.lit 3)) e
    (.ite (.lt tag (.lit 5))
      (.cons tag (.cons (recurse (.fst payload)) (recurse (.snd payload))))
      (.ite (.eq tag (.lit 5)) (.cons tag (recurse payload))
        (.ite (.eq tag (.lit 7)) zero
          (.ite (.var 1) (.ite (.eq (.fst payload) (.var 2)) zero (recurse (.snd payload)))
            (recurse (.snd payload))))))
def projection (skip : Bool) (x : ℕ) (e : Expr q) : Reg q :=
  if skip then noWrite x e else zeroRegex e
/-- The same first-order program implements the zero-read projection and the
projection that excludes assignments to a designated name. -/
theorem project_runs {Δ : ℕ → Option Tm} {B : ℕ} (hf : Δ fProject = some projectTm) (hB : 8 < B)
    (skip : Bool) (x : ℕ) (e : Expr q) :
    Runs Δ B fProject [exprVal e,ToVal.toVal skip,.nat x]
      (regVal (projection skip x e)) (128*e.size) := by
  induction e with
  | zero | eps | letter _ | read _ =>
    cases skip <;> refine Runs.mk hf ?_ <;> apply EvLe.mono
    all_goals first | ((first
                        | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             simp; apply EvLe.var; rfl) <;> assumption)
                        | (skip <;> assumption)
                        | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
                             apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; simp; apply EvLe.cons; apply EvLe.lit;
                             (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl) <;> assumption)); done) | (simp [Expr.size] <;> omega)
  | alt e f ih₁ ih₂ | seq e f ih₁ ih₂ | star e ih₁ =>
    cases skip <;> refine Runs.mk hf ?_ <;> apply EvLe.mono
    all_goals first | ((first
                        | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; simp; apply EvLe.cons; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.cons);
                             (on_goal 3 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.fst);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 7 => apply EvLL.cons);
                             (on_goal 7 => apply EvLe.var);
                             (on_goal 8 => apply EvLL.cons);
                             (on_goal 8 => apply EvLe.var);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption);
                             (on_goal 3 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 7 => apply EvLL.cons);
                             (on_goal 7 => apply EvLe.var);
                             (on_goal 8 => apply EvLL.cons);
                             (on_goal 8 => apply EvLe.var);
                             (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption); rfl) <;> assumption)
                        | (skip <;> assumption)
                        | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             rfl; apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst;
                             apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
                             omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq;
                             apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
                             simp; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
                             (on_goal 3 => apply Runs.evle ?_ ?_);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 4 => apply EvLe.snd);
                             (on_goal 4 => apply EvLe.var);
                             (on_goal 6 => apply EvLL.cons);
                             (on_goal 6 => apply EvLe.var);
                             (on_goal 7 => apply EvLL.cons);
                             (on_goal 7 => apply EvLe.var);
                             (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
                             (on_goal 4 => rfl); (on_goal 4 => rfl);
                             (on_goal 4 => assumption); rfl) <;> assumption)); done) | (simp [Expr.size] <;> omega)
  | capture y e ih =>
    cases skip with
    | false =>
      change Runs Δ B fProject _ (regVal (zeroRegex e)) _
      refine Runs.mk hf ?_
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
         omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
         omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.var; rfl; rfl;
         apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.snd);
         (on_goal 2 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp [Expr.size] <;> omega
    | true =>
      by_cases hn : y = x
      · subst y
        simp only [projection,if_true,noWrite,if_pos rfl]
        refine Runs.mk hf ?_
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
           (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
           rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
           apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
           apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
           (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteT;
           apply EvLe.var; rfl; simp; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
           apply EvLe.snd; apply EvLe.var; (on_goal 4 => apply EvLe.var); rfl; rfl; rfl;
           simp; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.lit); omega; rfl;
           omega; rfl)
        · simp [Expr.size] <;> omega
      · simp only [projection,if_true,noWrite,if_neg hn]
        refine Runs.mk hf ?_
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
           (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
           rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
           apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
           apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
           (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteT;
           apply EvLe.var; rfl; simp; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
           apply EvLe.snd; apply EvLe.var; (on_goal 4 => apply EvLe.var); rfl; rfl; rfl;
           simp [ * ]; apply Runs.evle ?_ ?_;
           (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
           (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
           (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · simp [Expr.size] <;> omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.FunctionalFrames
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
abbrev fFrames : ℕ := 68
def lastFramesTm : Tm :=
  let x := Tm.var 0
  let e := Tm.var 1
  let tag := Tm.fst e
  let data := Tm.snd e
  let left := Tm.fst data
  let right := Tm.snd data
  let go a := Tm.call fFrames [x,a]
  let zeroR a := Tm.call fProject [a,.lit 0,.lit 0]
  let noW a := Tm.call fProject [a,.lit 1,x]
  let starR a := Tm.cons (.lit 5) a
  let mapC fid ctx xs := Tm.call Lib1.fMap [.lit fid,ctx,xs]
  let join a b := Tm.call Lib1.fAppend [a,b]
  let nil := Tm.lit 0
  let eps := Tm.cons (.lit 1) nil
  let one := Tm.cons (.cons eps (.cons (zeroR right) eps)) nil
  .ite (.lt tag (.lit 3)) nil
    (.ite (.eq tag (.lit 3)) (join (go left) (go right))
      (.ite (.eq tag (.lit 4))
        (join (mapC fAppendReg (noW right) (go left)) (mapC fPrepend (zeroR left) (go right)))
        (.ite (.eq tag (.lit 5))
          (mapC fSurround (.cons (starR (zeroR data)) (starR (noW data))) (go data))
          (.ite (.eq tag (.lit 7)) nil (.ite (.eq left x) one (go right))))))
theorem lastFrames_runs {Δ : ℕ → Option Tm} {B : ℕ} (hlib : Lib1.Δ ⊑ Δ) (hc : Callbacks Δ)
    (hf : Δ fFrames = some lastFramesTm) (hp : Δ fProject = some projectTm) (hB : 80 < B)
    (x : ℕ) (e : Expr q) :
    Runs Δ B fFrames [.nat x,exprVal e] (toVal (lastFrames x e)) (4000*e.size^2) := by
  induction e with
  | zero | eps | letter _ | read _ =>
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (first
       | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; simp; apply EvLe.lit; omega; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
            apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp; apply EvLe.lit; omega; rfl) <;> assumption))
    · simp [Expr.size] <;> omega
  | capture y e ih =>
    by_cases he : y = x
    · subst y
      have hz := project_runs (B := B) hp (by omega) false 0 e
      simp only [lastFrames,if_pos rfl]
      refine Runs.mk hf ?_
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
         omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
         omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.snd; apply EvLe.var;
         (on_goal 4 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.cons; apply EvLe.cons;
         apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.lit);
         (on_goal 5 => apply EvLe.cons);
         (on_goal 5 => apply Runs.evle ?_ ?_);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
         (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
         (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.lit);
         (on_goal 13 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => omega);
         (on_goal 6 => rfl); (on_goal 6 => omega); (on_goal 6 => rfl);
         (on_goal 6 => assumption); (on_goal 5 => apply EvLe.cons);
         (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.lit);
         (on_goal 9 => apply EvLe.lit); omega; rfl; omega; rfl; omega; rfl; omega; rfl; omega;
         rfl)
      · simp only [Expr.size] <;> ring_nf <;> omega
    · simp only [lastFrames,if_neg he]
      refine Runs.mk hf ?_
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
         omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl;
         omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.fst; apply EvLe.snd; apply EvLe.var;
         (on_goal 4 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
         apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [Expr.size] <;> ring_nf <;> omega
  | alt e f ih₁ ih₂ =>
    have ha := Lib1.append_runs hlib B (lastFrames x e) (lastFrames x f)
    have he := lastFrames_length x e
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp only [Expr.size] <;> ring_nf <;> omega
  | seq e f ih₁ ih₂ =>
    have he := lastFrames_length x e
    have hs := lastFrames_length x f
    have hp₁ := project_runs (B := B) hp (by omega) false 0 e
    have hp₂ := project_runs (B := B) hp (by omega) true x f
    have hl := map_callback_runs (B := B) hlib fAppendReg (toVal (noWrite x f)) (CaptureFrame.append (noWrite x f))
      (lastFrames x e) (frame_append_runs (B := B) hc (by omega) (noWrite x f))
    have hr := map_callback_runs (B := B) hlib fPrepend (toVal (zeroRegex e)) (CaptureFrame.prepend (zeroRegex e))
      (lastFrames x f) (frame_prepend_runs (B := B) hc (by omega) (zeroRegex e))
    have ha := Lib1.append_runs hlib B ((lastFrames x e).map (CaptureFrame.append (noWrite x f)))
      ((lastFrames x f).map (CaptureFrame.prepend (zeroRegex e)))
    have hpre : fPrepend < B := by unfold fPrepend; omega
    have happ : fAppendReg < B := by unfold fAppendReg; omega
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.lit);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
       (on_goal 14 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => omega);
       (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
       (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
       (on_goal 12 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => rfl);
       (on_goal 8 => assumption); (on_goal 6 => exact EvLL.nil); (on_goal 4 => omega);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.fst);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.lit);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.lit);
       (on_goal 15 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => omega);
       (on_goal 8 => rfl); (on_goal 8 => omega); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
       (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
       (on_goal 12 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => rfl);
       (on_goal 8 => assumption); (on_goal 6 => exact EvLL.nil); (on_goal 4 => omega);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil);
       (on_goal 2 => assumption))
    · simp only [Expr.size,List.length_map] <;> ring_nf <;> omega
  | star e ih =>
    have he := lastFrames_length x e
    have hp₁ := project_runs (B := B) hp (by omega) false 0 e
    have hp₂ := project_runs (B := B) hp (by omega) true x e
    have hm := map_callback_runs (B := B) hlib fSurround (toVal ((zeroRegex e).star,(noWrite x e).star))
      (starFrame x e) (lastFrames x e) (frame_surround_runs (B := B) hc (by omega) x e)
    have hsur : fSurround < B := by unfold fSurround; omega
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
       simp; apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
       (on_goal 10 => apply EvLe.lit); (on_goal 12 => apply EvLL.cons);
       (on_goal 12 => apply EvLe.lit); (on_goal 14 => exact EvLL.nil); (on_goal 8 => rfl);
       (on_goal 8 => omega); (on_goal 8 => rfl); (on_goal 8 => omega); (on_goal 8 => rfl);
       (on_goal 8 => assumption); (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.lit);
       (on_goal 9 => apply Runs.evle ?_ ?_);
       (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.snd);
       (on_goal 11 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
       (on_goal 13 => apply EvLe.lit); (on_goal 15 => apply EvLL.cons);
       (on_goal 15 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 11 => rfl);
       (on_goal 11 => omega); (on_goal 11 => rfl); (on_goal 11 => rfl);
       (on_goal 11 => assumption); (on_goal 10 => apply EvLL.cons);
       (on_goal 10 => apply Runs.evle ?_ ?_);
       (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.snd);
       (on_goal 13 => apply EvLe.var); (on_goal 15 => exact EvLL.nil); (on_goal 12 => rfl);
       (on_goal 12 => rfl); (on_goal 12 => assumption); (on_goal 10 => exact EvLL.nil);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
       (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [Expr.size] <;> ring_nf <;> omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.FunctionalCuts
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
abbrev fCuts : ℕ := 67
def readCutsTm : Tm :=
  let e := Tm.var 0
  let tag := Tm.fst e
  let data := Tm.snd e
  let left := Tm.fst data
  let right := Tm.snd data
  let recu t := Tm.call fCuts [t]
  let mapC fid ctx xs := Tm.call Lib1.fMap [.lit fid,ctx,xs]
  let join a b := Tm.call Lib1.fAppend [a,b]
  let nil := Tm.lit 0
  let eps := Tm.cons (.lit 1) nil
  let one := Tm.cons (.cons eps (.cons data eps)) nil
  .ite (.lt tag (.lit 3)) nil
    (.ite (.eq tag (.lit 3)) (join (recu left) (recu right))
      (.ite (.eq tag (.lit 4))
        (join (mapC fAppendReg (.call fProject [right,.lit 0,.lit 0]) (recu left))
              (mapC fPrepend left (recu right)))
        (.ite (.eq tag (.lit 5)) nil (.ite (.eq tag (.lit 6)) (recu right) one))))
theorem readCuts_runs {Δ : ℕ → Option Tm} {B : ℕ} (hlib : Lib1.Δ ⊑ Δ) (hc : Callbacks Δ)
    (hf : Δ fCuts = some readCutsTm) (hp : Δ fProject = some projectTm) (hB : 80 < B)
    (e : Expr q) :
    Runs Δ B fCuts [exprVal e] (toVal (readCuts e)) (2000*e.size^2) := by
  induction e with
  | zero | eps | letter _ | read _ | star _ _ =>
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (first
       | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; simp; apply EvLe.lit; omega; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
            apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.cons;
            apply EvLe.cons; apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.lit);
            (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.snd);
            (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLe.cons);
            (on_goal 7 => apply EvLe.lit); (on_goal 9 => apply EvLe.lit);
            (on_goal 11 => apply EvLe.lit); omega; rfl; omega; rfl; rfl; omega; rfl; omega; rfl;
            omega; rfl) <;> assumption)
       | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
            rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
            apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
            apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
            (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq;
            apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl;
            simp; apply EvLe.lit; omega; rfl) <;> assumption))
    · simp only [Expr.size] <;> ring_nf <;> omega
  | capture _ e ih =>
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [Expr.size] <;> ring_nf <;> omega
  | alt e f ih₁ ih₂ =>
    have ha := Lib1.append_runs hlib B (readCuts e) (readCuts f)
    have he := readCuts_length e
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp only [Expr.size] <;> ring_nf <;> omega
  | seq e f ih₁ ih₂ =>
    have he := readCuts_length e
    have hs := readCuts_length f
    have hp' := project_runs (B := B) hp (by omega) false 0 f
    have hl := map_callback_runs (B := B) hlib fAppendReg (toVal (zeroRegex f)) (ReadCut.append (zeroRegex f))
      (readCuts e) (cut_append_runs (B := B) hc (by omega) (zeroRegex f))
    have hr := map_callback_runs (B := B) hlib fPrepend (toVal e) (ReadCut.prepend e)
      (readCuts f) (cut_prepend_runs (B := B) hc (by omega) e)
    have ha := Lib1.append_runs hlib B ((readCuts e).map (ReadCut.append (zeroRegex f)))
      ((readCuts f).map (ReadCut.prepend e))
    have hpre : fPrepend < B := by unfold fPrepend; omega
    have happ : fAppendReg < B := by unfold fAppendReg; omega
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit);
       rfl; omega; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst;
       apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.lit);
       (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.lit);
       (on_goal 15 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => omega);
       (on_goal 8 => rfl); (on_goal 8 => omega); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?_ ?_);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.fst);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 6 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply Runs.evle ?_ ?_);
       (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.snd);
       (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
       (on_goal 14 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => assumption);
       (on_goal 9 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil);
       (on_goal 2 => assumption))
    · simp only [Expr.size,List.length_map] <;> ring_nf <;> omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.FunctionalSerialization
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun
variable {q : ℕ}
def fEmitReg : ℕ := 65
def emitRegTm : Tm :=
  let tag := Tm.fst (.var 0)
  let data := Tm.snd (.var 0)
  let tail := Tm.var 1
  let recurse r acc := Tm.call fEmitReg [r,acc]
  .cons tag
    (.ite (.lt tag (.lit 2)) tail
      (.ite (.eq tag (.lit 2)) (.cons data tail)
        (.ite (.lt tag (.lit 5))
          (recurse (.fst data) (recurse (.snd data) tail))
          (recurse data tail))))
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.NormalizationInput
section
namespace BackreferenceMatching
variable {q : ℕ}
theorem zeroRegex_rename (f : ℕ → ℕ) (e : Expr q) : zeroRegex (rename f e) = zeroRegex e := by
  induction e <;> simp_all [rename,zeroRegex]
private def PreservesName (f : ℕ → ℕ) (x : ℕ) (e : Expr q) : Prop :=
  ∀ y ∈ e.variables, f y = f x ↔ y = x
private theorem noWrite_rename (f : ℕ → ℕ) (x : ℕ) (e : Expr q) (hx : PreservesName f x e) :
    noWrite (f x) (rename f e) = noWrite x e := by
  induction e with
  | zero | eps | letter _ | read _ => rfl
  | star e ih => simp only [rename,noWrite,ih hx]
  | capture y e ih =>
    have he := hx y (.head _)
    have hh := ih (fun z hz => hx z (.tail _ hz))
    simp only [rename,noWrite,he,hh]
  | alt e h ih₁ ih₂ | seq e h ih₁ ih₂ =>
    have he := ih₁ (fun z hz => hx z (List.mem_append_left _ hz))
    have hh := ih₂ (fun z hz => hx z (List.mem_append_right _ hz))
    simp only [rename,noWrite,he,hh]
private theorem frames_rename (f : ℕ → ℕ) (x : ℕ) (e : Expr q) (hx : PreservesName f x e) :
    lastFrames (f x) (rename f e) = lastFrames x e := by
  induction e with
  | zero | eps | letter _ | read _ => rfl
  | capture y e ih =>
    have he := hx y (.head _)
    have hh := ih (fun z hz => hx z (.tail _ hz))
    simp only [rename,lastFrames,he,zeroRegex_rename,hh]
  | alt e h ih₁ ih₂ | seq e h ih₁ ih₂ =>
    have hl : PreservesName f x e := fun z hz => hx z (List.mem_append_left _ hz)
    have hr : PreservesName f x h := fun z hz => hx z (List.mem_append_right _ hz)
    simp only [rename,lastFrames,ih₁ hl,ih₂ hr,noWrite_rename f x h hr,zeroRegex_rename]
  | star e ih =>
    have he : PreservesName f x e := hx
    simp only [rename,lastFrames,ih he]
    apply List.map_congr_left
    intro p _
    simp only [starFrame,zeroRegex_rename,noWrite_rename f x e he]
def ReadCut.relabel (f : ℕ → ℕ) (p : ReadCut q) : ReadCut q :=
  ⟨rename f p.before,f p.name,p.afterPart⟩
private theorem readCuts_rename (f : ℕ → ℕ) (e : Expr q) :
    readCuts (rename f e) = (readCuts e).map (ReadCut.relabel f) := by
  induction e with
  | zero | eps | letter _ | read _ | star _ _ => rfl
  | capture _ _ ih => exact ih
  | alt e h ih₁ ih₂ => simp only [rename,readCuts,ih₁,ih₂,List.map_append]
  | seq e h ih₁ ih₂ =>
    simp only [rename,readCuts,ih₁,ih₂,List.map_append,List.map_map,zeroRegex_rename]
    rfl
private theorem cut_names (e : Expr q) (p : ReadCut q) (hp : p ∈ readCuts e) :
    p.name ∈ e.variables ∧ ∀ y ∈ p.before.variables, y ∈ e.variables := by
  induction e generalizing p with
  | zero | eps | letter _ | star _ _ => cases hp
  | read x =>
    obtain rfl : p = ⟨.eps,x,.epsilon⟩ := by simpa [readCuts] using hp
    simp [Expr.variables]
  | capture x e ih =>
    obtain ⟨hx,h⟩ := ih p hp
    exact ⟨.tail _ hx,fun y hy => .tail _ (h y hy)⟩
  | alt e h ih₁ ih₂ =>
    rcases List.mem_append.mp hp with he | hh
    · obtain ⟨hx,hv⟩ := ih₁ p he
      exact ⟨List.mem_append_left _ hx,fun y hy => List.mem_append_left _ (hv y hy)⟩
    · obtain ⟨hx,hv⟩ := ih₂ p hh
      exact ⟨List.mem_append_right _ hx,fun y hy => List.mem_append_right _ (hv y hy)⟩
  | seq e h ih₁ ih₂ =>
    rcases List.mem_append.mp hp with he | hh
    · obtain ⟨orig,horig,rfl⟩ := List.mem_map.mp he
      obtain ⟨hx,hv⟩ := ih₁ orig horig
      exact ⟨List.mem_append_left _ hx,fun y hy => List.mem_append_left _ (hv y hy)⟩
    · obtain ⟨orig,horig,rfl⟩ := List.mem_map.mp hh
      obtain ⟨hx,hv⟩ := ih₂ orig horig
      refine ⟨List.mem_append_right _ hx,?_⟩
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (hv y hy)
theorem normalize_relabel (f : ℕ → ℕ) (e : Expr q)
    (hf : ∀ x ∈ e.variables, ∀ y ∈ e.variables, f x = f y → x = y) :
    normalize (rename f e) = normalize e := by
  have names (p : ReadCut q) (hp : p ∈ readCuts e) : PreservesName f p.name p.before := by
    obtain ⟨hn,hb⟩ := cut_names e p hp
    exact fun y hy => ⟨hf y (hb _ hy) _ hn,congrArg f⟩
  have hr (cs : List (ReadCut q)) (hs : ∀ p ∈ cs, p ∈ readCuts e) :
      regularCases (zeroRegex e) (cs.map (ReadCut.relabel f)) = regularCases (zeroRegex e) cs := by
    induction cs with
    | nil => rfl
    | cons p cs ih =>
      simp only [List.map_cons,regularCases,ReadCut.unwrittenCase,ReadCut.relabel,
        noWrite_rename f p.name p.before (names _ (hs _ (.head _))),ih (fun c hc => hs c (.tail _ hc))]
  have hb (p : ReadCut q) (hp : p ∈ readCuts e) : (p.relabel f).branches = p.branches := by
    simp only [ReadCut.branches,ReadCut.relabel,frames_rename f p.name p.before (names p hp)]
    rfl
  unfold normalize
  rw [readCuts_rename,zeroRegex_rename,hr _ (fun _ h => h),List.flatMap_map]
  congr 1
  exact List.flatMap_congr hb
private theorem index_injective (xs : List ℕ) {x y : ℕ} (hx : x ∈ xs) (hy : y ∈ xs)
    (he : xs.idxOf x = xs.idxOf y) : x = y := by
  have h₁ := List.idxOf_lt_length_of_mem hx
  have h₂ := List.idxOf_lt_length_of_mem hy
  have eq := congrArg (fun i : ℕ => xs[i]?) he
  simp only [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,
    List.getElem_idxOf h₁,List.getElem_idxOf h₂,Option.some.injEq] at eq
  exact eq
theorem normalize_canonical (e : Expr q) :
    normalize (rename e.variables.eraseDups.idxOf e) = normalize e := by
  apply normalize_relabel
  intro x hx y hy he
  exact index_injective e.variables.eraseDups (List.mem_eraseDups.mpr hx) (List.mem_eraseDups.mpr hy) he
@[simp] theorem rename_size_eq (f : ℕ → ℕ) (e : Expr q) : (rename f e).size = e.size := by
  induction e <;> simp_all [rename,Expr.size]
end BackreferenceMatching
end

-- BackreferenceMatching.FunctionalNormalForm
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
abbrev fRegularCases : ℕ := 74
abbrev fCutBranches : ℕ := 75
abbrev fEmitBranch : ℕ := 76
abbrev fNormalize : ℕ := 77
abbrev fMain : ℕ := 78
def regularCasesTm : Tm :=
  let cs := Tm.var 1
  let p := Tm.fst cs
  let name := Tm.fst (.snd p)
  let before := Tm.fst p
  let last := Tm.snd (.snd p)
  .ite (.isNat cs) (.var 0)
    (.cons (.lit 3) (.cons (compTm (.call fProject [before,.lit 1,name]) last)
      (.call fRegularCases [.var 0,.snd cs])))
def cutBranchesTm : Tm :=
  let p := Tm.var 1
  .call Lib1.fMap [.lit fBranch,.snd (.snd p),.call fFrames [.fst (.snd p),.fst p]]
def emitBranchTm : Tm :=
  let p := Tm.var 1
  let emit a tail := Tm.call fEmitReg [a,tail]
  emit (.fst p) (emit (.fst (.snd p))
    (emit (.fst (.snd (.snd p))) (emit (.snd (.snd (.snd p))) (.lit 0))))
def normalizeTm : Tm :=
  .letE (.call fCuts [.var 0])
    (.letE (.call Lib1.fFlatMap [.lit fCutBranches,.lit 0,.var 0])
      (.call fEmitReg [.call fRegularCases [.call fProject [.var 2,.lit 0,.lit 0],.var 1],
        .cons (.call Lib1.fLength [.var 0]) (.call Lib1.fFlatMap [.lit fEmitBranch,.lit 0,.var 0])]))
def normalMainTm : Tm := .call fNormalize [.fst (.call fParse [.var 0])]
theorem regularCases_runs {Δ : ℕ → Option Tm} {B : ℕ}
    (hf : Δ fRegularCases = some regularCasesTm) (hp : Δ fProject = some projectTm) (hB : 8 < B)
    (base : Reg q) (cs : List (ReadCut q)) (m : ℕ) (hs : ∀ p ∈ cs, p.before.size ≤ m) :
    Runs Δ B fRegularCases [toVal base,toVal cs] (toVal (regularCases base cs))
      ((128*m+100)*cs.length+10) := by
  induction cs with
  | nil =>
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons p cs ih =>
    have ih := ih (fun a ha => hs a (.tail _ ha))
    have he := hs p (.head _)
    have hp' := project_runs (B := B) hp hB true p.name p.before
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.cons);
       (on_goal 5 => apply Runs.evle ?_ ?_);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.fst);
       (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.fst);
       (on_goal 11 => apply EvLe.var); (on_goal 15 => exact EvLL.nil); (on_goal 6 => rfl);
       (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => rfl); (on_goal 6 => assumption);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 9 => apply Runs.evle ?_ ?_);
       (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.snd);
       (on_goal 11 => apply EvLe.var); (on_goal 13 => exact EvLL.nil); (on_goal 10 => rfl);
       (on_goal 10 => rfl); (on_goal 10 => assumption); omega; rfl; omega; rfl; rfl)
    · simp only [List.length_cons,Nat.mul_succ]; omega
theorem cutBranches_runs {Δ : ℕ → Option Tm} {B : ℕ}
    (hlib : Lib1.Δ ⊑ Δ) (hc : Callbacks Δ) (hf : Δ fFrames = some lastFramesTm)
    (hp : Δ fProject = some projectTm) (hb : Δ fCutBranches = some cutBranchesTm)
    (hB : 80 < B) (p : ReadCut q) :
    Runs Δ B fCutBranches [.nat 0,toVal p] (toVal p.branches) (5000*(p.before.size+1)^2) := by
  have hid : fBranch < B := by unfold fBranch; omega
  have hs := lastFrames_length p.name p.before
  have hfr := lastFrames_runs (B := B) hlib hc hf hp hB p.name p.before
  have hm := map_callback_runs (B := B) hlib fBranch (toVal p.afterPart) p.branch (lastFrames p.name p.before)
    (branch_runs (B := B) hc p)
  refine Runs.mk hb ?_
  apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
     (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
     (on_goal 7 => apply Runs.evle ?_ ?_); (on_goal 11 => apply EvLL.cons);
     (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.fst);
     (on_goal 12 => apply EvLe.var); (on_goal 14 => exact EvLL.nil); (on_goal 9 => rfl);
     (on_goal 9 => rfl); (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · ring_nf <;> omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.FunctionalNormalization
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
def normalFunctions : List (ℕ × Tm) :=
  [(fProject,projectTm),(fEmitReg,emitRegTm),(fParse,parseTm),(fCuts,readCutsTm),(fFrames,lastFramesTm),
   (fPrepend,prependTm),(fAppendReg,appendRegTm),(fSurround,surroundTm),(fBranch,branchTm),
   (fRegularCases,regularCasesTm),(fCutBranches,cutBranchesTm),(fEmitBranch,emitBranchTm),
   (fNormalize,normalizeTm),(fMain,normalMainTm)]
def normalTable := layerΔ Lib1.Δ 64 (lookupL normalFunctions)
theorem normal_ext : Lib1.Δ ⊑ normalTable :=
  Ext.layer _ (by intro f d hd; have h := Lib1.Δ_lt hd; exact h.trans (by decide))
theorem normal_end (f : ℕ) (h : 79 ≤ f) : normalTable f = none := by
  rw [normalTable,layerΔ_ge _ (by omega)]
  cases he : lookupL normalFunctions f with
  | none => rfl
  | some d =>
    have hl : f < 79 := lookupL_lt (es := normalFunctions)
      (by intro p hp; simp only [normalFunctions,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide) he
    omega
theorem normal_callbacks : Callbacks normalTable := ⟨rfl,rfl,rfl,rfl⟩
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.MatchingBranchProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
abbrev fMatchingBranches : ℕ := 109
abbrev fReadBranch : ℕ := 110
def matchingBranchesTm : Tm :=
  let regular := Tm.call fRegularCases [.call fProject [.var 1,.lit 0,.lit 0],.var 0]
  let eps := Tm.cons (.lit 1) (.lit 0)
  .letE (.call fCuts [.var 0]) (.cons (.cons regular (.cons eps (.cons eps eps))) (.call Lib1.fFlatMap [.lit fCutBranches,.lit 0,.var 0]))
theorem matching_branches_runs {q B : ℕ} {Δ : ℕ → Option Tm} (normal : normalTable ⊑ Δ) (main : Δ fMatchingBranches=some matchingBranchesTm)
    (large : 110 < B) (e : Expr q) :
    Runs Δ B fMatchingBranches [toVal e] (toVal (matchingBranches e)) (16000*(e.size+1)^3) := by
  let cs := readCuts e
  have h80 : 80 < B := by omega
  have hid : fCutBranches < B := by change 75 < B;omega
  have hcuts : cs.length ≤ e.size := readCuts_length e
  have hcs (p : ReadCut q) (h : p∈cs) := (readCut_sizes h).1
  have cuts := (readCuts_runs (B := B) normal_ext normal_callbacks rfl rfl h80 e).weaken normal (le_refl B)
  have zero := (project_runs (B := B) (Δ := normalTable) rfl (by omega) false 0 e).weaken normal (le_refl B)
  have regular := (regularCases_runs (B := B) (Δ := normalTable) rfl rfl (by omega) (zeroRegex e) cs e.size hcs).weaken normal (le_refl B)
  have branches := flat_uniform (B := B) normal_ext fCutBranches (.nat 0) ReadCut.branches cs (5000*(e.size+1)^2) e.size
    (fun p hp => (cutBranches_runs normal_ext normal_callbacks rfl rfl rfl h80 p).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hcs p hp) 1) 2)))
    (fun p hp => (show p.branches.length ≤ p.before.size by simpa [ReadCut.branches] using lastFrames_length p.name p.before).trans (hcs p hp))
  have all := branches.weaken normal (le_refl B)
  have cap := Nat.mul_le_mul_left (5000*(e.size+1)^2+10*e.size+20) hcuts
  have rc := Nat.mul_le_mul_left (128*e.size+100) hcuts
  refine Runs.mk main ?_;apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.cons;
     apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.lit); (on_goal 9 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => omega);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => assumption); apply EvLe.cons; apply EvLe.cons; apply EvLe.lit;
     (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.cons);
     (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.lit);
     (on_goal 9 => apply EvLe.cons); (on_goal 9 => apply EvLe.lit);
     (on_goal 11 => apply EvLe.lit); (on_goal 13 => apply Runs.evle ?_ ?_);
     (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.lit);
     (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.lit);
     (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.var);
     (on_goal 19 => exact EvLL.nil); (on_goal 14 => omega); (on_goal 14 => rfl);
     (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl); (on_goal 14 => assumption);
     omega; rfl; omega; rfl; omega; rfl; omega; rfl; omega; rfl; omega; rfl)
  · ring_nf at cap rc ⊢;omega
def readBranchTm : Tm :=
  let parse x := Tm.call fParse [x]
  .letE (parse (.var 0)) (.letE (parse (.snd (.var 0))) (.letE (parse (.snd (.var 0))) (.letE (parse (.snd (.var 0)))
    (.cons (.cons (.fst (.var 3)) (.cons (.fst (.var 2)) (.cons (.fst (.var 1)) (.fst (.var 0))))) (.snd (.var 0))))))
theorem read_reg_runs {q B : ℕ} {Δ : ℕ → Option Tm} (parse : Δ fParse=some parseTm) (large : 7 < B) (r : Reg q) (tail : List ℕ) :
    Runs Δ B fParse [toVal (regCode r++tail)] (.cons (regVal r) (toVal tail)) (128*regSize r) := by
  have h := parse_runs parse large [] (embedReg r) tail
  rwa [embed_code,rename_embed,embed_size] at h
theorem read_branch_runs {q B : ℕ} {Δ : ℕ → Option Tm} (parse : Δ fParse=some parseTm) (main : Δ fReadBranch=some readBranchTm)
    (large : 7 < B) (p : Branch q) (tail : List ℕ) :
    Runs Δ B fReadBranch [toVal (p.code++tail)] (.cons (toVal p) (toVal tail)) (128*p.size+60) := by
  let t₃ := regCode p.last++tail
  let t₂ := regCode p.middle++t₃
  let t₁ := regCode p.copy++t₂
  have a := read_reg_runs parse large p.first t₁
  have b := read_reg_runs parse large p.copy t₂
  have c := read_reg_runs parse large p.middle t₃
  have d := read_reg_runs parse large p.last tail
  have input : p.code++tail=regCode p.first++t₁ := by simp [Branch.code,t₁,t₂,t₃,List.append_assoc]
  rw [input]
  refine Runs.mk main ?_;apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?_ ?_;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply EvLe.letE; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
     apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.cons;
     apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.cons);
     (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLe.fst);
     (on_goal 7 => apply EvLe.var); (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
     rfl; rfl; rfl; rfl; rfl)
  · unfold Branch.size;omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.UniformJobProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal SubstringIndex.ContextQueries
abbrev fPlanBranch : ℕ := 111
abbrev fPlanMain : ℕ := 112
def planContext (q : ℕ) (short : Bool) : Val := .cons (.nat q) (toVal short)
def planBranchTm : Tm :=
  let p := Tm.var 1
  let q := Tm.fst (.var 0)
  .ite (.snd (.var 0)) (.call fPatternPacket [.lit 0,.lit 0,.fst p,.fst (.snd p),.snd (.snd (.snd p)),.fst (.snd (.snd p)),q])
    (.call fCollectJobs [p,q])
def evaluationMainTm (q : ℕ) (expression short : Bool) : Tm :=
  let ctx := Tm.cons (.lit q) (.lit short.toNat)
  if expression then
    .call Lib1.fFlatMap [.lit fPlanBranch,ctx,.call fMatchingBranches [.fst (.call fParse [.var 0])]]
  else .call fPlanBranch [ctx,.fst (.call fReadBranch [.var 0])]
def upperFunctions (q : ℕ) (expression short : Bool) : List (ℕ × Tm) :=
  [(fTableBit,tableBitTm),(fSyncEdge,syncEdgeTm),(fEdgeChoice,edgeChoiceTm),(fBaseEdges,baseEdgesTm),(fPivotExpr,pivotExprTm),
   (fReverseReg,reverseRegTm),(fMakePair,makePairTm),(fPairRow,pairRowTm),(fStatePairs,statePairsTm),(fPatternPacket,patternPacketTm),
   (fPairPackets,pairPacketsTm),(fCollectJobs,collectJobsTm),(fMatchingBranches,matchingBranchesTm),(fReadBranch,readBranchTm),
   (fPlanBranch,planBranchTm),(fPlanMain,evaluationMainTm q expression short)]
def upperTable (q : ℕ) (expression short : Bool) :=
  layerΔ normalTable 80 (lookupL (patternFunctions q 0++upperFunctions q expression short))
theorem upper_normal (q : ℕ) (e s : Bool) : normalTable ⊑ upperTable q e s :=
  Ext.layer _ (by intro f t h;by_contra! bad;rw [normal_end f (by omega)] at h;cases h)
theorem upper_end (q : ℕ) (e s : Bool) (f : ℕ) (hi : 113 ≤ f) : upperTable q e s f=none := by
  rw [upperTable,layerΔ_ge _ (by omega)]
  cases v : lookupL (patternFunctions q 0++upperFunctions q e s) f with
  | none => rfl
  | some t =>
    have h : f < 113 := lookupL_lt (es := patternFunctions q 0++upperFunctions q e s)
      (by intro p hp;simp only [List.mem_append,patternFunctions,upperFunctions,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with h|h
          · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
          · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide) v
    omega
theorem upper_rules (q : ℕ) (e s : Bool) : JobLaws (upperTable q e s) ∧ PairLaws (upperTable q e s) := by
  have lib : Lib1.Δ ⊑ upperTable q e s := fun i v h => upper_normal q e s _ _ (normal_ext _ _ h)
  exact ⟨⟨⟨lib,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,⟨lib,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,⟨lib,rfl,rfl,rfl⟩⟩
def branchStream {q : ℕ} (short : Bool) (p : Branch q) :=
  if short then packetWords 0 0 p.first p.copy p.last p.middle else (statePairs p.middle p.last).flatMap (pairPackets p)
theorem plan_short_runs {B q : ℕ} (expression : Bool) (p : Branch q) (large : 113 < B) (alph : q+2 < B)
    (room : ∀ r∈[p.first,p.copy,p.last,p.middle],PacketRoom B r) :
    Runs (upperTable q expression true) B fPlanBranch [planContext q true,toVal p] (toVal (branchStream true p))
      (packetTime p.first p.copy p.last p.middle+40) := by
  let Δ := upperTable q expression true
  have rules := (upper_rules q expression true).1
  have pack := packet_runs rules.patterns rules.mkTable rules.mkPacket (by omega) alph 0 0 p.first p.copy p.last p.middle
    (room _ (by simp)) (room _ (by simp)) (room _ (by simp)) (room _ (by simp))
  refine Runs.mk (show Δ fPlanBranch=some planBranchTm from rfl) ?_;apply EvLe.mono
  · (apply EvLe.iteT; apply EvLe.snd; apply EvLe.var; rfl; simp;
     apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.snd);
     (on_goal 8 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.var);
     (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
     (on_goal 15 => apply EvLe.snd); (on_goal 15 => apply EvLe.snd);
     (on_goal 15 => apply EvLe.var); (on_goal 19 => apply EvLL.cons);
     (on_goal 19 => apply EvLe.fst); (on_goal 19 => apply EvLe.var);
     (on_goal 21 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega
theorem plan_long_runs {B q T : ℕ} (expression : Bool) (p : Branch q)
    (work : Runs (upperTable q expression false) B fCollectJobs [toVal p,.nat q] (toVal (branchStream false p)) T) :
    Runs (upperTable q expression false) B fPlanBranch [planContext q false,toVal p] (toVal (branchStream false p)) (T+12) := by
  refine Runs.mk (show upperTable q expression false fPlanBranch=some planBranchTm from rfl) ?_;apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.snd; apply EvLe.var; rfl; rfl;
     apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
     (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega
theorem branch_entry_runs {q B K : ℕ} (short : Bool) (p : Branch q) (tail : List ℕ) (large : 113 < B) (alph : q < B)
    (work : Runs (upperTable q false short) B fPlanBranch [planContext q short,toVal p] (toVal (branchStream short p)) K) :
    Runs (upperTable q false short) B fPlanMain [toVal (p.code++tail)] (toVal (branchStream short p)) (128*p.size+K+80) := by
  let Δ := upperTable q false short
  have read := read_branch_runs (Δ := Δ) (B := B) rfl rfl (by omega) p tail
  have flag : short.toNat < B := by cases short <;> simp <;> omega
  refine Runs.mk (show Δ fPlanMain=some (evaluationMainTm q false short) from rfl) ?_;apply EvLe.mono
  · cases short <;> (first
                     | ((apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
                          (on_goal 2 => apply EvLe.cons);
                          (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLe.lit);
                          (on_goal 8 => apply EvLL.cons);
                          (on_goal 8 => apply EvLe.fst);
                          (on_goal 8 => apply Runs.evle ?_ ?_);
                          (on_goal 13 => apply EvLL.cons);
                          (on_goal 11 => apply EvLe.var);
                          (on_goal 12 => exact EvLL.nil); (on_goal 11 => rfl);
                          (on_goal 11 => assumption); (on_goal 8 => exact EvLL.nil);
                          (on_goal 2 => omega); (on_goal 2 => rfl);
                          (on_goal 2 => omega); (on_goal 2 => rfl);
                          (on_goal 2 => assumption)) <;> assumption)
                     | ((apply Runs.evle ?_ ?_; (on_goal 2 => apply EvLL.cons);
                          apply EvLe.cons; apply EvLe.lit;
                          (on_goal 3 => apply EvLe.lit);
                          (on_goal 7 => apply EvLL.cons);
                          (on_goal 7 => apply EvLe.fst);
                          (on_goal 7 => apply Runs.evle ?_ ?_);
                          (on_goal 10 => apply EvLL.cons);
                          (on_goal 9 => apply EvLe.var);
                          (on_goal 10 => exact EvLL.nil); (on_goal 9 => rfl);
                          (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil);
                          omega; rfl; omega; rfl; assumption) <;> assumption))
  · omega
theorem expression_entry_runs {q B K L : ℕ} (short : Bool) (e : Expr q) (tail : List ℕ) (large : 113 < B) (alph : q < B)
    (work : ∀ p∈matchingBranches e,Runs (upperTable q true short) B fPlanBranch [planContext q short,toVal p] (toVal (branchStream short p)) K)
    (len : ∀ p∈matchingBranches e,(branchStream short p).length ≤ L) :
    Runs (upperTable q true short) B fPlanMain [toVal (exprCode e++tail)] (toVal ((matchingBranches e).flatMap (branchStream short)))
      (128*e.size+16000*(e.size+1)^3+(K+10*L+20)*(matchingBranches e).length+50) := by
  let Δ := upperTable q true short
  let names := e.variables.eraseDups
  have parse := parse_runs (B := B) (Δ := Δ) rfl (by omega) names e tail
  have list := matching_branches_runs (Δ := Δ) (upper_normal q true short) rfl (by omega : 110 < B) (rename names.idxOf e)
  have canonical : matchingBranches (rename names.idxOf e)=matchingBranches e := by unfold matchingBranches;rw [normalize_canonical]
  rw [canonical,rename_size_eq] at list
  have flat := flat_uniform (upper_rules q true short).1.patterns.lib fPlanBranch (planContext q short) (branchStream short) (matchingBranches e) K L work len
  have id : fPlanBranch < B := by change 111 < B;omega
  have flag : short.toNat < B := by cases short <;> simp <;> omega
  refine Runs.mk (show Δ fPlanMain=some (evaluationMainTm q true short) from rfl) ?_;apply EvLe.mono
  · cases short <;> (first
                     | ((apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
                          (on_goal 2 => apply EvLe.lit);
                          (on_goal 4 => apply EvLL.cons);
                          (on_goal 4 => apply EvLe.cons);
                          (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLe.lit);
                          (on_goal 10 => apply EvLL.cons);
                          (on_goal 10 => apply Runs.evle ?_ ?_);
                          (on_goal 14 => apply EvLL.cons);
                          (on_goal 12 => apply EvLe.fst);
                          (on_goal 12 => apply Runs.evle ?_ ?_);
                          (on_goal 17 => apply EvLL.cons);
                          (on_goal 15 => apply EvLe.var);
                          (on_goal 16 => exact EvLL.nil); (on_goal 15 => rfl);
                          (on_goal 15 => assumption); (on_goal 12 => exact EvLL.nil);
                          (on_goal 12 => assumption); (on_goal 10 => exact EvLL.nil);
                          (on_goal 2 => omega); (on_goal 2 => rfl);
                          (on_goal 2 => omega); (on_goal 2 => rfl);
                          (on_goal 2 => omega); (on_goal 2 => rfl);
                          (on_goal 2 => assumption)) <;> assumption)
                     | ((apply Runs.evle ?_ ?_; (on_goal 2 => apply EvLL.cons);
                          apply EvLe.lit; (on_goal 3 => apply EvLL.cons);
                          (on_goal 3 => apply EvLe.cons);
                          (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLe.lit);
                          (on_goal 9 => apply EvLL.cons);
                          (on_goal 9 => apply Runs.evle ?_ ?_);
                          (on_goal 11 => apply EvLL.cons);
                          (on_goal 10 => apply EvLe.fst);
                          (on_goal 10 => apply Runs.evle ?_ ?_);
                          (on_goal 13 => apply EvLL.cons);
                          (on_goal 12 => apply EvLe.var);
                          (on_goal 13 => exact EvLL.nil); (on_goal 12 => rfl);
                          (on_goal 12 => assumption); (on_goal 10 => exact EvLL.nil);
                          (on_goal 10 => assumption); (on_goal 9 => exact EvLL.nil);
                          omega; rfl; omega; rfl; omega; rfl; assumption) <;> assumption))
  · omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.MatchingPlan
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Functional
variable {q : ℕ}
def plainJob (p : Branch q) : BranchJob q := ⟨false,false,p.first,p.copy,p.middle,p.last⟩
def planOfBranch (short : Bool) (p : Branch q) := if short then [plainJob p] else branchJobs p
def planOfExpression (short : Bool) (e : Expr q) := (matchingBranches e).flatMap (planOfBranch short)
theorem planned_branch_correct (short : Bool) (p : Branch q) (w : Word q) :
    (planOfBranch short p).any (fun j => plannedBit short j w)=true ↔ ABCBD p w := by
  cases short
  · exact branch_jobs_correct p w
  · simp only [planOfBranch,if_true,List.any_cons,List.any_nil,Bool.or_false,plannedBit]
    exact shortMatcher_correct _
theorem planned_expression_correct (short : Bool) (e : Expr q) (w : Word q) (use : BoundedUse 1 e) :
    (planOfExpression short e).any (fun j => plannedBit short j w)=true ↔ Matches e w := by
  rw [matches_iff_branch e use w]
  simp only [planOfExpression,List.any_eq_true,List.mem_flatMap]
  constructor
  · rintro ⟨j,⟨p,hp,hj⟩,ok⟩
    exact ⟨p,hp,(planned_branch_correct short p w).mp (List.any_eq_true.mpr ⟨j,hj,ok⟩)⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨j,hj,hb⟩ := List.any_eq_true.mp ((planned_branch_correct short p w).mpr h)
    exact ⟨j,⟨p,hp,hj⟩,hb⟩
theorem plan_words (short : Bool) (p : Branch q) : (planOfBranch short p).flatMap BranchJob.words=branchStream short p := by
  cases short
  · simp only [planOfBranch,Bool.false_eq_true,if_false,branchJobs,List.flatMap_assoc,branchStream]
    apply congrArg (List.flatMap · (statePairs p.middle p.last))
    funext ij
    simp [pairJobs,BranchJob.words,pairPackets]
  · simp [planOfBranch,plainJob,BranchJob.words,branchStream]
theorem planned_valid (short : Bool) (p : Branch q) (j : BranchJob q) (mem : j∈planOfBranch short p) :
    j.backwards=true → j.adjacent=false := by
  cases short
  · obtain ⟨ij,_,inside⟩ := List.mem_flatMap.mp mem
    simp only [pairJobs,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl <;> simp
  · simp only [planOfBranch,if_true,List.mem_singleton] at mem
    subst j
    simp [plainJob]
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.BranchParameterBounds
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Automata.ResidualMask
variable {q : ℕ}
def growth (s : ℕ) := 2^(s^2)
def expandBase (q s : ℕ) := (2*q+s+12)*(growth s)^16
theorem scale_power {b e k a s : ℕ} (h : b ≤ 2^a) (exp : e ≤ k*s^2) :
    b^e ≤ growth s^(a*k) := calc
  b^e ≤ (2^a)^e := Nat.pow_le_pow_left h e
  _ ≤ (2^a)^(k*s^2) := Nat.pow_le_pow_right (by positivity) exp
  _ = _ := by unfold growth;rw [←pow_mul,←pow_mul];congr 1;ring
theorem branch_size_pos (p : Branch q) : 1 ≤ p.size := by
  have h : 1 ≤ regSize p.first := by cases p.first <;> simp [regSize]
  unfold Branch.size;omega
theorem small_positions (r : Reg q) : (positions r).length ≤ regSize r+1 := by simpa using positionNFA_card r
theorem square_range {s u v : ℕ} (pos : 1 ≤ s) (x : u ≤ s) (y : v ≤ s) : (u+1)*(v+1) ≤ 4*s^2 := by
  have a := Nat.mul_le_mul (show u+1 ≤ s+s by omega) (show v+1 ≤ s+s by omega)
  nlinarith only [a]
theorem envelope_piece {q s : ℕ} (a b : ℕ) (lo : a ≤ 2*q+s+12) (deg : b ≤ 16) : a*growth s^b ≤ expandBase q s :=
  Nat.mul_le_mul lo (Nat.pow_le_pow_right (by unfold growth;positivity) deg)
theorem original_envelope {s : ℕ} (r : Reg q) (h : regSize r ≤ s) : regSize r+1 ≤ expandBase q s := by
  simpa using envelope_piece (q := q) (s := s) (regSize r+1) 0 (by omega) (by decide)
theorem continuation_limits {s : ℕ} (p : Reg q) (i : Position p) (pos : 1 ≤ s) (h : regSize p ≤ s) :
    regSize (continuation p i) ≤ 4*s^2 ∧ 2^(positions (continuation p i)).length ≤ expandBase q s := by
  have x := PositionMatcher.continuation_size p i
  have quad := square_range pos h h
  rw [←pow_two] at quad
  have width := small_positions (continuation p i)
  have positive : 1 ≤ s^2 := Nat.one_le_pow _ _ pos
  have number := scale_power (b := 2) (a := 1) (k := 5) (s := s) (by decide) (show (positions (continuation p i)).length ≤ 5*s^2 by omega)
  exact ⟨x.trans quad,number.trans (by simpa using envelope_piece (q := q) (s := s) 1 5 (by omega) (by decide))⟩
theorem product_limits (p : Branch q) (i : Position p.middle) (j : Position p.last) :
    regSize (copyRegex p.copy p.middle p.last i j)+1 ≤ expandBase q p.size ∧
    5^(statePairs p.middle p.last).length ≤ expandBase q p.size := by
  let s := p.size
  have positive : 1 ≤ s := branch_size_pos p
  have hc : regSize p.middle ≤ s := by dsimp [s,Branch.size];omega
  have hd : regSize p.last ≤ s := by dsimp [s,Branch.size];omega
  have hb : regSize p.copy ≤ s := by dsimp [s,Branch.size];omega
  have quad := square_range positive hc hd
  have N := Nat.mul_le_mul (small_positions p.middle) (small_positions p.last)
  have pairs : (statePairs p.middle p.last).length ≤ 4*s^2 := by rw [statePairs_size];exact N.trans quad
  have four := scale_power (b := 4) (a := 2) (k := 4) (s := s) (by decide) quad
  have five := scale_power (b := 5) (a := 3) (k := 4) (s := s) (by decide) pairs
  have size := copyRegex_size p.copy p.middle p.last i j
  have exp := Nat.mul_le_mul_left (2*q+5) four
  have grow : 1 ≤ growth s^8 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
  have extra := Nat.mul_le_mul_left (s+2) grow
  have fin := envelope_piece (q := q) (s := s) ((2*q+5)+(s+2)) 8 (by omega) (by decide)
  change regSize _+1 ≤ expandBase q s ∧ _ ≤ expandBase q s
  refine ⟨?_,five.trans (by simpa using envelope_piece (q := q) (s := s) 1 12 (by omega) (by decide))⟩
  rw [Nat.add_mul] at fin
  rw [Nat.mul_comm (4^_) (2*q+5)] at size
  change (2*q+5)*_ ≤ (2*q+5)*growth s^8 at exp
  omega
theorem expression_growth {a b : ℕ} (bound : b ≤ 8*a^2) : growth b ≤ (2^(a^4))^64 := by
  have exp := Nat.pow_le_pow_left bound 2
  unfold growth
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [exp]
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.CappedPowerSwitch
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
def capDouble : Com :=
  let twice := Lax808846Proofs.Imp.Expr.add (.var "padding") (.var "padding")
  .assign "padding" (.sub twice (.sub twice (.var "padLimit")))
def cappedPower := Com.seq (.assign "padding" (.lit 1)) (forRange "powerIndex" "exponent" capDouble)
theorem capped_double (n k : ℕ) :
    let v := min (2^k) n
    (v+v)-((v+v)-n)=min (2^(k+1)) n := by
  rw [pow_succ]
  by_cases le : 2^k ≤ n
  · simp only [Nat.min_eq_left le];omega
  · simp only [Nat.min_eq_right (by omega : n ≤ 2^k)];omega
/-- Doubling saturates at a text-dependent threshold. The algorithm never materializes a larger power on short inputs. -/
theorem capped_power_native {B : ℕ} (k cap : ℕ) (s : Env) (exponent : s.vars "exponent"=k) (limit : s.vars "padLimit"=cap)
    (kf : k < B) (pos : 1 ≤ cap) (fit : cap+cap < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B cappedPower s t (18*k+8) ∧ t.vars "padding"=min (2^k) cap := by
  let I (i : ℕ) (z : Env) := z.vars "powerIndex"=i ∧ z.vars "exponent"=k ∧ z.vars "padLimit"=cap ∧ z.vars "padding"=min (2^i) cap
  have one := Lax808846Proofs.Reasoning.Run.assign (x := "padding") (evalB_lit (σ := s) (show 1 < B by omega))
  let a := s.setVar "padding" 1
  have init : I 0 (a.setVar "powerIndex" 0) := by simp [I,a,exponent,limit,Nat.min_eq_left pos]
  obtain ⟨t,loop,inv⟩ := for_range (B := B) (C := 10) "powerIndex" "exponent" capDouble I kf (fun _ _ h => ⟨h.1,h.2.1⟩) (fun i _ z h => by
    let v := min (2^i) cap
    have le : v ≤ cap := Nat.min_le_right .. 
    have cur := read_scalar h.2.2.2 (show v < B by omega)
    have maxVal := read_scalar h.2.2.1 (show cap < B by omega)
    have twice := evalB_bin (op := .add) cur cur (show v+v < B by omega)
    have diff := evalB_bin (op := .sub) twice maxVal (show (v+v)-cap < B by omega)
    have eval := evalB_bin (op := .sub) twice diff (show (v+v)-((v+v)-cap) < B by omega)
    have hz := capped_double cap i
    change v+v-(v+v-cap)=_ at hz
    change _=some (v+v-(v+v-cap)) at eval
    rw [hz] at eval
    have put := Lax808846Proofs.Reasoning.Run.assign (x := "padding") eval
    exact ⟨_,put,by simpa using h.1,by simp [I,h.2.1,h.2.2.1]⟩) a init
  exact ⟨t,(one.seq loop).mono (by change 2+((10+8)*k+6) ≤ _;omega),inv.2.2.2⟩
def scaleExponent (expression : Bool) (nodes : ℕ) := if expression then (nodes*nodes)*(nodes*nodes) else nodes*nodes
def exponentExpr (expression : Bool) : Lax808846Proofs.Imp.Expr :=
  let square := Lax808846Proofs.Imp.Expr.mul (.var "nodes") (.var "nodes")
  if expression then .mul square square else square
def prepareSwitch (expression : Bool) := Com.seq (.assign "exponent" (exponentExpr expression))
  (.seq (.assign "padLimit" (.add (.var "originalLength") (.lit 2))) cappedPower)
theorem switch_native {B s n : ℕ} (expression : Bool) (u : Env) (nodes : u.vars "nodes"=s) (len : u.vars "originalLength"=n)
    (sf : s < B) (ef : scaleExponent expression s < B) (nf : 2*(n+2) < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareSwitch expression) u t (18*scaleExponent expression s+20) ∧
      t.vars "padLimit"=n+2 ∧ t.vars "padding"=min (2^(scaleExponent expression s)) (n+2) := by
  have word := read_scalar nodes sf
  have sq : s*s < B := by cases expression <;> simp [scaleExponent] at ef <;> first | exact ef | nlinarith [Nat.le_mul_self (s*s)]
  have power := evalB_bin (op := .mul) word word sq
  have e : (exponentExpr expression).evalB B u=some (scaleExponent expression s) := by
    cases expression
    · exact power
    · exact evalB_bin (op := .mul) power power ef
  have reg := Lax808846Proofs.Reasoning.Run.assign (x := "exponent") e
  let a := u.setVar "exponent" (scaleExponent expression s)
  have lim := Lax808846Proofs.Reasoning.Run.assign (x := "padLimit") (evalB_bin (op := .add)
    (read_scalar (show a.vars "originalLength"=n by simpa [a] using len) (show n < B by omega)) (evalB_lit (show 2 < B by omega)) (show n+2 < B by omega))
  let v := a.setVar "padLimit" (n+2)
  obtain ⟨t,pow,ok⟩ := capped_power_native _ (n+2) v (by simp [v,a]) (by simp [v]) ef (by omega) (by omega)
  exact ⟨t,(reg.seq (lim.seq pow)).mono (by cases expression <;> simp [exponentExpr,Lax808846Proofs.Imp.Expr.size] <;> omega),
    (pow.frame_var _ (by decide)).trans (by simp [v]),ok⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ExpressionForestLayout
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
def headTag : BackreferenceMatching.Expr q → Fin 8
  | .zero => 0 | .eps => 1 | .letter _ => 2 | .alt .. => 3 | .seq .. => 4 | .star _ => 5 | .capture .. => 6 | .read _ => 7
def subTrees : BackreferenceMatching.Expr q → List (BackreferenceMatching.Expr q)
  | .alt e f | .seq e f => [e,f]
  | .star e | .capture _ e => [e]
  | _ => []
def headWords (names : List ℕ) (e : BackreferenceMatching.Expr q) : List ℕ :=
  match e with
  | .letter a => [2,a.val] | .capture x _ => [6,names.idxOf x] | .read x => [7,names.idxOf x]
  | e => [(headTag e).val]
def forestSize (es : List (BackreferenceMatching.Expr q)) := (es.map BackreferenceMatching.Expr.size).sum
theorem head_skip (names : List ℕ) (e : BackreferenceMatching.Expr q) (es : List (BackreferenceMatching.Expr q)) :
    (e::es).flatMap (exprCodeWith names)=headWords names e++(subTrees e++es).flatMap (exprCodeWith names) := by
  cases e <;> simp [headWords,headTag,subTrees,exprCodeWith,List.append_assoc]
theorem size_skip (e : BackreferenceMatching.Expr q) (es : List (BackreferenceMatching.Expr q)) :
    forestSize (e::es)=forestSize (subTrees e++es)+1 := by
  cases e <;> simp [subTrees,forestSize,BackreferenceMatching.Expr.size] <;> omega
theorem forest_count (es : List (BackreferenceMatching.Expr q)) : es.length ≤ forestSize es := by
  induction es with
  | nil => simp [forestSize]
  | cons e es ih =>
    have pos : 0 < e.size := by cases e <;> simp [BackreferenceMatching.Expr.size]
    simp only [List.length_cons,forestSize,List.map_cons,List.sum_cons] at ih ⊢;omega
def arityField (k : ℕ) := Nat.land (5760 / 2^(k+k)) 3
def widthField (k : ℕ) := (Nat.land (196 / (2^k)) 1) + 1
theorem tag_fields (names : List ℕ) (e : BackreferenceMatching.Expr q) :
    arityField (headTag e).val=(subTrees e).length ∧ widthField (headTag e).val=(headWords names e).length ∧
      (headWords names e)[0]?=some (headTag e).val := by
  cases e <;> simp only [headTag,subTrees,headWords,List.length_cons,List.length_nil,List.getElem?_cons_zero] <;> decide
/-- Arity uses two bits per token tag. The payload mask selects tags with a second input word. -/
def tagArity := Lax808846Proofs.Imp.Expr.and (.bin .shiftr (.lit 5760) (.add (.var "tag") (.var "tag"))) (.lit 3)
def tagWidth := Lax808846Proofs.Imp.Expr.add (.and (.bin .shiftr (.lit 196) (.var "tag")) (.lit 1)) (.lit 1)
theorem tag_fields_native {B : ℕ} (s : Env) (tag : Fin 8) (eq : s.vars "tag"=tag.val) (room : 5760 < B) :
    tagArity.evalB B s=some (arityField tag.val) ∧ tagWidth.evalB B s=some (widthField tag.val) := by
  have small := tag.isLt
  have k := read_scalar eq (show tag.val < B by omega)
  have two := evalB_bin (op := .add) k k (show tag.val+tag.val < B by omega)
  have left := evalB_bin (op := .shiftr) (evalB_lit (σ := s) room) two
    ((Nat.div_le_self 5760 (2^(tag.val+tag.val))).trans_lt room)
  have right := evalB_bin (op := .shiftr) (evalB_lit (σ := s) (show 196 < B by omega)) k
    ((Nat.div_le_self 196 (2^tag.val)).trans_lt (by omega))
  have a3 : arityField tag.val ≤ 3 := Nat.and_le_right
  have b1 : Nat.land (196/2^tag.val) 1 ≤ 1 := Nat.and_le_right
  have a := evalB_bin (op := .and) left (evalB_lit (show 3 < B by omega)) (show arityField tag.val < B by omega)
  have w := evalB_bin (op := .and) right (evalB_lit (show 1 < B by omega)) (show Nat.land (196/2^tag.val) 1 < B by omega)
  exact ⟨a,evalB_bin (op := .add) w (evalB_lit (show 1 < B by omega)) (show widthField tag.val < B by unfold widthField;omega)⟩
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.MatchingSource
section
namespace BackreferenceMatching
open SubstringIndex.ContextQueries.Native Functional
inductive MatchingSource (q : ℕ) where
  | branch (p : Branch q)
  | expression (e : Expr q)
namespace MatchingSource
variable {q : ℕ}
def isExpr : MatchingSource q → Bool | .branch _ => false | .expression _ => true
def nodes : MatchingSource q → ℕ | .branch p => p.size | .expression e => e.size
def syntaxCode : MatchingSource q → List ℕ | .branch p => p.code | .expression e => exprCode e
def branches : MatchingSource q → List (Branch q) | .branch p => [p] | .expression e => matchingBranches e
def plan (x : MatchingSource q) (short : Bool) := x.branches.flatMap (planOfBranch short)
def stream (x : MatchingSource q) (short : Bool) := (x.plan short).flatMap BranchJob.words
def exponent (x : MatchingSource q) := ArrayRAM.scaleExponent x.isExpr x.nodes
def argument (x : MatchingSource q) (short : Bool) := x.syntaxCode++List.replicate (if short then 0 else 2^x.exponent) 0
def query (x : MatchingSource q) (w : Word q) : Prop := match x with | .branch p => ABCBD p w | .expression e => Matches e w
def valid : MatchingSource q → Prop | .branch _ => True | .expression e => BoundedUse 1 e
theorem stream_eq (x : MatchingSource q) (short : Bool) : x.stream short=x.branches.flatMap (branchStream short) := by
  simp [stream,plan,List.flatMap_assoc,plan_words]
theorem decides (x : MatchingSource q) (short : Bool) (w : Word q) (hx : x.valid) :
    (x.plan short).any (fun j => plannedBit short j w)=true ↔ x.query w := by
  cases x with
  | branch p => simpa [plan,branches,query] using planned_branch_correct short p w
  | expression e => exact planned_expression_correct short e w hx
theorem nodes_pos (x : MatchingSource q) : 1 ≤ x.nodes := by
  cases x with
  | branch p => exact branch_size_pos p
  | expression e => exact expr_size_pos e
theorem syntax_sizes (x : MatchingSource q) : x.nodes ≤ x.syntaxCode.length ∧ x.syntaxCode.length ≤ 2*x.nodes := by
  cases x with
  | branch p =>
    have one (r : Reg q) : regSize r ≤ (regCode r).length := by induction r <;> simp_all [regSize,regCode] <;> omega
    have a := one p.first;have b := one p.copy;have c := one p.middle;have d := one p.last
    exact ⟨by simp only [nodes,syntaxCode,Branch.size,Branch.code,List.length_append];omega,branchCode_length_le p⟩
  | expression e =>
    have law (e : Expr q) (names : List ℕ) : e.size ≤ (exprCodeWith names e).length ∧ (exprCodeWith names e).length ≤ 2*e.size := by
      induction e <;> simp_all [Expr.size,exprCodeWith] <;> omega
    exact law _ _
theorem argument_bounds (x : MatchingSource q) (short : Bool) : x.nodes ≤ (x.argument short).length ∧ x.argument short≠[] := by
  have nz := nodes_pos x
  have size := (syntax_sizes x).1
  have n : x.nodes ≤ (x.argument short).length := by simp [argument];omega
  exact ⟨n,fun eq => by rw [eq,List.length_nil] at n;omega⟩
theorem branch_bound (x : MatchingSource q) (p : Branch q) (inside : p∈x.branches) : p.size ≤ 8*x.nodes^2 := by
  cases x with
  | branch b =>
    have same : p=b := List.mem_singleton.mp inside
    subst p
    change b.size ≤ 8*b.size^2
    have h := branch_size_pos b
    nlinarith [Nat.mul_le_mul_left b.size h]
  | expression e => exact matching_branches_size _ inside
theorem count_bound (x : MatchingSource q) : x.branches.length ≤ x.nodes^2+1 := by
  cases x with
  | branch p => simp [branches,nodes]
  | expression e =>
    have le := (normalize_sizes e).1
    change (matchingBranches e).length ≤ e.size^2+1
    simpa [matchingBranches] using Nat.add_le_add_right le 1
theorem exponent_eq (x : MatchingSource q) :
    x.exponent=(if x.isExpr then x.nodes^4 else x.nodes^2) := by cases x <;> simp [exponent,ArrayRAM.scaleExponent,isExpr,nodes] <;> ring
theorem growth_in_argument (x : MatchingSource q) (p : Branch q) (mem : p∈x.branches) :
    growth p.size ≤ ((x.argument false).length+1)^64 := by
  have avail : 2^x.exponent ≤ (x.argument false).length+1 := by simp [argument];omega
  cases x with
  | branch b =>
    have same : p=b := List.mem_singleton.mp mem
    subst p
    have st : (MatchingSource.branch b).exponent=b.size^2 := by simp [exponent_eq,isExpr,nodes]
    have one := Nat.pow_le_pow_right (show 0 < ((MatchingSource.branch b).argument false).length+1 by omega) (by decide : 1 ≤ 64)
    rw [pow_one] at one
    exact (st ▸ avail).trans one
  | expression e =>
    have st : (MatchingSource.expression e).exponent=e.size^4 := by simp [exponent_eq,isExpr,nodes]
    rw [st] at avail
    exact (expression_growth (matching_branches_size e mem)).trans (Nat.pow_le_pow_left avail 64)
end MatchingSource
end BackreferenceMatching
end

-- BackreferenceMatching.BufferedEvaluator
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram ToVal
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem buffered_initial_view {B extent : ℕ} {input : List ℕ} (s : Env) (args : s.vars "argCount"=input.length)
    (words : Window s "argWords" input.length (fun i => input[i.val])) (native : FreshPrivate s extent)
    (fit : input.length < B) :
    let guest := (initEnv (fun _ => extent) input).setVar "tot" input.length
    ∃ v, Lax808846Proofs.Reasoning.Run B preparePrivate s v 6 ∧ Buffered.MachineView input guest v := by
  intro guest
  let key := Buffered.privateName "tot"
  have first := Lax808846Proofs.Reasoning.Run.assign (x := key) (read_scalar args fit)
  let a := s.setVar key input.length
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "argCursor") (evalB_lit (σ := a) (show 0 < B by omega))
  let b := a.setVar "argCursor" 0
  have third := Lax808846Proofs.Reasoning.Run.assign (x := "returnCount") (evalB_lit (σ := b) (show 0 < B by omega))
  let t := b.setVar "returnCount" 0
  refine ⟨t,first.seq (second.seq third),⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases eq : x="tot"
    · subst x; simp [t,b,a,key,guest,Env.setVar,Buffered.privateName]
    · have ne : Buffered.privateName x≠key := fun h => eq (Buffered.private_inj h)
      simp [t,b,a,guest,Env.setVar,initEnv,ne,eq,Buffered.private_ne x "returnCount" (by decide),
        Buffered.private_ne x "argCursor" (by decide),native.scalars]
  · intro x; simpa [guest,initEnv,t,b,a,Env.setVar] using native.space x
  · intro x i z get
    change (List.replicate extent 0)[i]?=some z at get
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp get
    simp only [List.length_replicate] at bound
    have same : (0:ℕ)=z := by simpa using eq
    rw [←same]; exact native.zero x i bound
  · exact words.copy rfl
  · simp [t,b]
  · simp [t,b,guest,initEnv,Env.setVar]
  · simp [t,guest,initEnv,Env.setVar]
  · simp [guest,initEnv,Env.setVar]
def evaluateBuffer (T : ℕ → Option Tm) (N main C d : ℕ) := Com.seq preparePrivate
  (Buffered.command (rawCom T N main (WordRAM.Functional.polynomialKP C d)))
theorem evaluate_buffer_native {B : ℕ} (T : ℕ → Option Tm) (N main C d : ℕ) (endTable : ∀ i,N ≤ i → T i=none)
    (hc : 1 ≤ C) (x y : List ℕ) (s : Env) (nonempty : x≠[]) (ptr : s.vars "argCount"=x.length)
    (arg : Window s "argWords" x.length (fun i => x[i.val])) :
    let p := WordRAM.Functional.polynomialKP C d
    let K := rawCost T N main p x
    FreshPrivate s (rawW T N main p x+1) → rawBi T N main p x ≤ B → x.length < B → (∀ z∈x,z < B) →
    K < B → K ≤ (s.arrs "returnWords").length →
    Runs T (rawB p x) main [toVal x] (toVal y) (rawK p x) → y.length ≤ rawK p x →
    ∃ t,Lax808846Proofs.Reasoning.Run B (evaluateBuffer T N main C d) s t (7*K+6) ∧ t.vars "returnCount"=y.length ∧
      Window t "returnWords" y.length (fun i => y[i.val]) := by
  intro p K fresh large xf xs kf space spec ys
  obtain ⟨z,source,result⟩ := polynomial_word_run T endTable main C d hc nonempty spec ys
  change Lax808846Proofs.Reasoning.Run (rawBi T N main p x) (rawCom T N main p)
    ((initEnv (fun _ => rawW T N main p x+1) x).setVar "tot" x.length) z K at source
  obtain ⟨v,prep,view⟩ := buffered_initial_view s ptr arg fresh xf
  obtain ⟨t,go,mir⟩ := Buffered.run large xf xs source v view (by change 0+K < B;omega)
    (by change 0+K ≤ (v.arrs "returnWords").length;rw [array_length prep];omega)
  have size := mir.outputCount.trans (congrArg List.length result)
  have growth : z.out.length ≤ K := by
    obtain ⟨j,lim,run⟩ := source;have h := Buffered.output_growth run;change z.out.length ≤ 0+j at h;omega
  exact ⟨t,(prep.seq go).mono (by omega),size,⟨by rw [array_length (prep.seq go)];exact (congrArg List.length result ▸ growth).trans space,
    fun i => mir.outputBank i.val _ (by rw [result];exact List.getElem?_eq_getElem i.isLt)⟩⟩
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.MatchingModeMachine
section
namespace BackreferenceMatching.MatchingSource
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram ToVal
open SubstringIndex.ContextQueries.Native Functional Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
def jobCost (x : MatchingSource q) (short : Bool) (A h : ℕ) :=
  rawCost (upperTable q x.isExpr short) 113 fPlanMain (WordRAM.Functional.polynomialKP A h) (x.argument short)
def jobExtent (x : MatchingSource q) (short : Bool) (A h : ℕ) :=
  rawW (upperTable q x.isExpr short) 113 fPlanMain (WordRAM.Functional.polynomialKP A h) (x.argument short)+1
def jobWord (x : MatchingSource q) (short : Bool) (A h : ℕ) :=
  rawBi (upperTable q x.isExpr short) 113 fPlanMain (WordRAM.Functional.polynomialKP A h) (x.argument short)
def modeBody (q : ℕ) (expr short : Bool) (A h : ℕ) := Com.seq (evaluateBuffer (upperTable q expr short) 113 fPlanMain A h)
  (.seq (orientText false) (.seq (prepareBase q) (.seq (runPlan q short) (.write (.var "allHits")))))
def modeTime (x : MatchingSource q) (short : Bool) (A h n : ℕ) :=
  (7*x.jobCost short A h+6)+(24*n+16)+baseTime q n+4+packetLoopCost (fun j => kernelTime short j n) (x.plan short)+2
structure ModeLimits (x : MatchingSource q) (short : Bool) (w : Word q) (A h B cap : ℕ) : Prop where
  text : GridLimits B cap q w.length
  index : IndexLimits B q w.length
  banks : indexSpace q w.length ≤ cap
  extent : x.jobExtent short A h ≤ cap
  vmWord : x.jobWord short A h ≤ B
  cost : x.jobCost short A h ≤ cap
  arg : (x.argument short).length ≤ cap
  values : ∀ z∈x.argument short,z < B
  address : cap < B
  jobs : ∀ j∈x.plan short,∀ base,nextOffset base j ≤ (x.stream short).length → Feasible B cap base short j w
def JobContract (q A h : ℕ) := 1 ≤ A ∧ ∀ (x : MatchingSource q) (short : Bool),
    let t := x.argument short
    let K := A*(t.length+1)^h
    (x.stream short).length ≤ K ∧ ∀ B,K < B → Runs (upperTable q x.isExpr short) B fPlanMain [toVal t] (toVal (x.stream short)) K
theorem evaluator_scalar (T : ℕ → Option Tm) (N main A h : ℕ) (x : String) (name : x.toList.head?≠some 'V')
    (cursor : x≠"argCursor") (out : x≠"returnCount") : x∉(evaluateBuffer T N main A h).wvars := by
  change x∉[Buffered.privateName "tot","argCursor","returnCount"]++(Buffered.command _).wvars
  simp [Buffered.public_scalar _ x name cursor out,(Buffered.private_ne "tot" x name).symm,cursor,out]
theorem evaluator_array (T : ℕ → Option Tm) (N main A h : ℕ) (x : String) (name : x.toList.head?≠some 'V')
    (out : x≠"returnWords") : x∉(evaluateBuffer T N main A h).warrs := Buffered.public_array _ x name out
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6500000 in
theorem mode_native {A h B cap : ℕ} (x : MatchingSource q) (short : Bool) (w : Word q) (s : Env) (contract : JobContract q A h)
    (lim : ModeLimits x short w A h B cap) (snap : TextSource s w) (room : ∀ k,cap ≤ (s.arrs k).length)
    (fresh : FreshPrivate s (x.jobExtent short A h)) (count : s.vars "argCount"=(x.argument short).length)
    (arg : Window s "argWords" (x.argument short).length (fun i => (x.argument short)[i.val])) :
    let bit := (x.plan short).any (fun j => plannedBit short j w)
    ∃ t,Lax808846Proofs.Reasoning.Run B (modeBody q x.isExpr short A h) s t (x.modeTime short A h w.length) ∧ t.out=s.out++[bit.toNat] := by
  intro bit
  let T := upperTable q x.isExpr short
  let p := WordRAM.Functional.polynomialKP A h
  let v := x.argument short
  have time : rawK p v=A*(v.length+1)^h := by simp [p,rawK,WordRAM.Functional.polynomialKP,KP.k]
  obtain ⟨ys,execute⟩ := contract.2 x short
  have wb : A*(v.length+1)^h < rawB p v := by rw [←time];exact bexp_gt_K _ _
  obtain ⟨t,ev,num,words⟩ := evaluate_buffer_native (B := B) T 113 fPlanMain A h (upper_end q x.isExpr short) contract.1 v (x.stream short) s
    (x.argument_bounds short).2 count arg fresh lim.vmWord (lim.arg.trans_lt lim.address) lim.values (lim.cost.trans_lt lim.address)
    (lim.cost.trans (room _)) (by rw [time];exact execute _ wb) (by rw [time];exact ys)
  have src : TextSource t w := ⟨(ev.frame_var _ (evaluator_scalar T 113 fPlanMain A h _ (by decide) (by decide) (by decide))).trans snap.length,
    snap.forward.copy (ev.frame_arr _ (evaluator_array T 113 fPlanMain A h _ (by decide) (by decide))),
    snap.backward.copy (ev.frame_arr _ (evaluator_array T 113 fPlanMain A h _ (by decide) (by decide)))⟩
  have nf := lim.index.words
  have qf := lim.index.keys
  have space : w.length ≤ cap := by have le := lim.text.logSpace;omega
  obtain ⟨g,orient,len,_,letters,_⟩ := orient_text_native (B := B) false w t src (by omega) (by omega) (fun k => by rw [array_length ev];exact space.trans (room k))
  have leading :=  ev.seq orient
  obtain ⟨z,base,data,suffix⟩ := prepare_base_native w g (src.frame orient (by decide)) len letters lim.text lim.index lim.banks
    (fun k => by rw [array_length leading];exact room k)
  have prepare := orient.seq base
  have ctx : JobWorkspace z short cap w (x.stream short) := ⟨data,fun _ => suffix,
    (prepare.frame_var _ (by change "returnCount"∉(Com.seq (orientText false) (prepareBase 0)).wvars;decide)).trans num,
    words.copy (prepare.frame_arr _ (by change "returnWords"∉(Com.seq (orientText false) (prepareBase 0)).warrs;decide)),
    fun k => by rw [array_length (ev.seq prepare)];exact room k⟩
  have outputFit : (x.stream short).length < B := by
    have bound : 2*rawB p v+4*(rawK p v+v.length+8)+kappa T 113 fPlanMain p ≤ B := lim.vmWord
    have outLen : (x.stream short).length ≤ rawK p v := by rw [time];exact ys
    omega
  obtain ⟨last,loop,result⟩ := run_plan_native short w (x.plan short) z ctx (by omega) outputFit lim.jobs
  have out := Lax808846Proofs.Reasoning.Run.write (read_scalar result (bool_word (B := B) bit (by omega)))
  have unit : quiet (evaluateBuffer T 113 fPlanMain A h)=true := by simp [evaluateBuffer,quiet,Buffered.command_quiet,preparePrivate]
  have before := ev.seq (orient.seq (base.seq loop))
  have empty := quiet_out before (by
    simp only [quiet,unit,Bool.true_and]
    cases short
    · change quiet (orientText false) && (quiet (prepareBase 0) && quiet (runPlan 0 false))=true;decide
    · change quiet (orientText false) && (quiet (prepareBase 0) && quiet (runPlan 0 true))=true;decide)
  exact ⟨_,(ev.seq (orient.seq (base.seq (loop.seq out)))).mono (by change _+(_+(_+(_+2))) ≤ _;unfold modeTime jobCost;dsimp only [T,p,v];omega),
    congrArg (fun l : List ℕ => l++[bit.toNat]) empty⟩
end BackreferenceMatching.MatchingSource
end

-- BackreferenceMatching.ExpressionForestMachine
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
def stepExpr := Com.seq (.assign "tag" (.get "letters" (.var "parseCursor")))
  (.seq (.assign "pending" (.add (.sub (.var "pending") (.lit 1)) tagArity))
    (.seq (.assign "parseCursor" (.add (.var "parseCursor") tagWidth)) (next "nodes")))
def walkExpr := Com.while (.lt (.lit 0) (.var "pending")) stepExpr
def CodeAt (s : Env) (base : ℕ) (xs : List ℕ) := ∀ i a,xs[i]?=some a → (s.arrs "letters")[base+i]?=some a
theorem CodeAt.copy {s t : Env} {base : ℕ} {xs : List ℕ} (h : CodeAt s base xs) (eq : t.arrs "letters"=s.arrs "letters") : CodeAt t base xs :=
  fun i a hi => by rw [eq];exact h i a hi
theorem CodeAt.dropHead {s : Env} {base : ℕ} (a xs : List ℕ) (h : CodeAt s base (a++xs)) : CodeAt s (base+a.length) xs := by
  intro i x hi
  have hit : (a++xs)[a.length+i]?=some x := by rw [List.getElem?_append_right (by omega)];simpa using hi
  simpa [Nat.add_assoc] using h _ _ hit
theorem step_expr_native {B base nodes : ℕ} (names : List ℕ) (e : BackreferenceMatching.Expr q) (es : List (BackreferenceMatching.Expr q)) (s : Env)
    (cell : (s.arrs "letters")[base]?=some (headTag e).val) (cursor : s.vars "parseCursor"=base) (count : s.vars "nodes"=nodes)
    (pend : s.vars "pending"=(e::es).length) (big : 5760 < B) (nf : nodes+1 < B) (endFit : base+(headWords names e).length < B)
    (curFit : (e::es).length < B) (pFit : (subTrees e++es).length < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B stepExpr s t 40 ∧ t.vars "parseCursor"=base+(headWords names e).length ∧
      t.vars "pending"=(subTrees e++es).length ∧ t.vars "nodes"=nodes+1 := by
  have tf := (headTag e).isLt
  have tag := Lax808846Proofs.Reasoning.Run.assign (x := "tag") (evalB_get (read_scalar cursor (show base < B by omega)) cell (show (headTag e).val < B by omega))
  let a := s.setVar "tag" (headTag e).val
  have fields := tag_fields_native (B := B) a (headTag e) (by simp [a]) big
  obtain ⟨arity,width,_⟩ := tag_fields names e
  have av := fields.1
  rw [arity] at av
  have past := evalB_bin (op := .sub) (read_scalar (show a.vars "pending"=(e::es).length by simpa [a] using pend) curFit)
    (evalB_lit (show 1 < B by omega)) (show (e::es).length-1 < B by simp at curFit ⊢;omega)
  change _=some es.length at past
  rw [List.length_append] at pFit
  have nextP := evalB_bin (op := .add) past av (show es.length+(subTrees e).length < B by omega)
  change _=some (es.length+(subTrees e).length) at nextP
  rw [show es.length+(subTrees e).length=(subTrees e++es).length by simp [Nat.add_comm]] at nextP
  have pending := Lax808846Proofs.Reasoning.Run.assign (x := "pending") nextP
  let v := a.setVar "pending" (subTrees e++es).length
  have ws := (tag_fields_native (B := B) v (headTag e) (by simp [v,a]) big).2
  rw [width] at ws
  have pos := Lax808846Proofs.Reasoning.Run.assign (x := "parseCursor") (evalB_bin (op := .add)
    (read_scalar (show v.vars "parseCursor"=base by simpa [v,a] using cursor) (show base < B by omega)) ws endFit)
  let z := v.setVar "parseCursor" (base+(headWords names e).length)
  have inc := advance (B := B) z "nodes" nodes (by simpa [z,v,a] using count) nf
  exact ⟨_,(tag.seq (pending.seq (pos.seq inc))).mono (by change 3+(_+(_+4)) ≤ 40;decide),
    by simp [z],by simp [z,v],by simp⟩
theorem walk_expr_native {B : ℕ} (names : List ℕ) (es : List (BackreferenceMatching.Expr q)) (base nodes : ℕ) (s : Env)
    (data : CodeAt s base (es.flatMap (exprCodeWith names))) (cur : s.vars "parseCursor"=base) (count : s.vars "nodes"=nodes)
    (pending : s.vars "pending"=es.length) (large : 5760 < B) (endFit : base+(es.flatMap (exprCodeWith names)).length < B)
    (nf : nodes+forestSize es < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B walkExpr s t (44*forestSize es+4) ∧ t.vars "parseCursor"=base+(es.flatMap (exprCodeWith names)).length ∧
      t.vars "nodes"=nodes+forestSize es := by
  have pendingFit := (forest_count es).trans_lt (by omega : forestSize es < B)
  have test := evalB_condLt (evalB_lit (σ := s) (show 0 < B by omega)) (read_scalar pending pendingFit)
  cases es with
  | nil =>
    have halt : (Cond.lt (.lit 0) (.var "pending")).evalB B s=some false := test
    have no := Lax808846Proofs.Reasoning.Run.while_false (c := stepExpr) halt
    exact ⟨s,by simpa [walkExpr,forestSize] using no,by simpa using cur,by simpa [forestSize] using count⟩
  | cons e es =>
    let rest := subTrees e++es
    let h := headWords names e
    have peel := head_skip names e es
    have lens := congrArg List.length peel
    simp only [List.length_append] at lens
    have sizes := size_skip e es
    have tailSize : forestSize (e::es)=forestSize rest+1 := sizes
    have first := (tag_fields names e).2.2
    have head : CodeAt s base (h++rest.flatMap (exprCodeWith names)) := peel ▸ data
    have token := head 0 (headTag e).val (by
      rw [List.getElem?_append_left (by have x := (List.getElem?_eq_some_iff.mp first).1;exact x)]
      exact first)
    simp only [Nat.add_zero] at token
    obtain ⟨v,step,ptr,next,cnt⟩ := step_expr_native names e es s token cur count pending large (by omega) (by omega) pendingFit
      ((forest_count rest).trans_lt (by omega))
    have remain := (CodeAt.dropHead h _ head).copy (step.frame_arr _ (by decide))
    obtain ⟨z,more,done,number⟩ := walk_expr_native names rest (base+h.length) (nodes+1) v remain ptr cnt next large
      (by dsimp [rest,h];omega) (by omega)
    obtain ⟨k,hk,hstep⟩ := step
    obtain ⟨l,hl,hmore⟩ := more
    have yes : (Cond.lt (.lit 0) (.var "pending")).evalB B s=some true := by simpa using test
    have loop := BigStepB.while_true yes hstep hmore
    exact ⟨z,⟨_,by change 1+3+k+l ≤ _;omega,loop⟩,
      by dsimp [rest,h] at done;omega,by omega⟩
termination_by forestSize es
decreasing_by simp_wf; first | omega | (subst_vars; rw [size_skip]; omega)
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.RegexTokens
section
namespace BackreferenceMatching.RegexInput
variable {q : ℕ}
structure Token where
  tag : ℕ
  symbol : ℕ
  deriving DecidableEq
def root : Reg q → Token
  | .zero => ⟨0,0⟩ | .epsilon => ⟨1,0⟩ | .char c => ⟨2,c.val⟩
  | .plus .. => ⟨3,0⟩ | .comp .. => ⟨4,0⟩ | .star .. => ⟨5,0⟩
def children : Reg q → List (Reg q)
  | .plus x y | .comp x y => [x,y]
  | .star x => [x]
  | _ => []
def Token.words (t : Token) := if t.tag=2 then [t.tag,t.symbol] else [t.tag]
def tokens : Reg q → List Token
  | .zero => [⟨0,0⟩] | .epsilon => [⟨1,0⟩] | .char c => [⟨2,c.val⟩]
  | .plus a b => ⟨3,0⟩::(tokens a++tokens b)
  | .comp a b => ⟨4,0⟩::(tokens a++tokens b)
  | .star a => ⟨5,0⟩::tokens a
@[simp] theorem tokens_length (r : Reg q) : (tokens r).length=regSize r := by
  induction r <;> simp_all [tokens,regSize]
theorem token_words (r : Reg q) : (tokens r).flatMap Token.words=regCode r := by
  induction r <;> simp_all [tokens,regCode,Token.words]
theorem token_peel (r : Reg q) (rs : List (Reg q)) :
    ((r::rs).flatMap tokens)=(root r)::((children r++rs).flatMap tokens) := by
  cases r <;> simp [tokens,root,children,List.append_assoc]
theorem words_peel (r : Reg q) (rs : List (Reg q)) :
    (r::rs).flatMap regCode=(root r).words++(children r++rs).flatMap regCode := by
  cases r <;> simp [regCode,root,children,Token.words,List.append_assoc]
theorem node_arity (r : Reg q) (rs : List (Reg q)) :
    (children r++rs).length=(if (root r).tag < 3 then (r::rs).length-1 else
      if (root r).tag < 5 then (r::rs).length+1 else (r::rs).length) := by
  cases r <;> simp [children,root] <;> omega
theorem token_bound (r : Reg q) :
    (root r).tag ≤ 5 ∧ ((root r).tag=2 → (root r).symbol < q) ∧ ((root r).tag≠2 → (root r).symbol=0) := by
  cases r <;> simp [root]
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.WordInputMachine
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def readLetter : Com := .seq (.read "letter") (.store "letters" (.var "textPos") (.var "letter"))
def readWord := forRange "textPos" "length" readLetter
theorem word_native {q B : ℕ} (w : List (Fin q)) (tail : List ℕ) (s : Env) (tape : s.inp=wordCode w++tail)
    (size : s.vars "length"=w.length) (nf : w.length < B) (alphabet : q < B) (room : w.length ≤ (s.arrs "letters").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B readWord s t (12*w.length+6) ∧
      Window t "letters" w.length (fun i => w[i.val].val) ∧ t.inp=tail := by
  let I k (v : Env) := v.vars "textPos"=k ∧ v.vars "length"=w.length ∧
    v.inp=wordCode (w.drop k)++tail ∧ w.length ≤ (v.arrs "letters").length ∧
    ∀ i : Fin w.length, i.val < k → (v.arrs "letters")[i.val]?=some w[i.val].val
  have init : I 0 (s.setVar "textPos" 0) :=
    ⟨by simp,by simpa using size,by simpa using tape,room,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  have item k (lt : k < w.length) u (inv : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B readLetter u t 4 ∧ t.vars "textPos"=k ∧ I (k+1) (t.setVar "textPos" (k+1)) := by
    obtain ⟨idx,len,remaining,space,old⟩ := inv
    have peel : u.inp=w[k].val::(wordCode (w.drop (k+1))++tail) := by
      rw [remaining,←List.getElem_cons_drop lt]; rfl
    have read := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "letter") peel
    let a : Env := {u.setVar "letter" w[k].val with inp := wordCode (w.drop (k+1))++tail}
    have loc : a.vars "textPos"=k := by simpa [a,Env.setVar] using idx
    have symbol : a.vars "letter"=w[k].val := by simp [a,Env.setVar]
    have put := Lax808846Proofs.Reasoning.Run.store (a := "letters")
      (read_scalar loc (lt.trans nf)) (read_scalar symbol (w[k].isLt.trans alphabet)) (lt.trans_le space)
    let t := a.setArr "letters" k w[k].val
    have run := read.seq put
    refine ⟨t,run,loc,by simp,?_,rfl,?_,?_⟩
    · simpa [t,a,Env.setArr,Env.setVar] using len
    · change w.length ≤ (t.arrs "letters").length
      rw [array_length run]; exact space
    · intro i before
      change (t.arrs "letters")[i.val]?=some w[i.val].val
      have arr : t.arrs "letters"=(u.arrs "letters").set k w[k].val := by simp [t,a,Env.setArr,Env.setVar]
      rw [arr]
      by_cases eq : k=i.val
      · have same : i=⟨k,lt⟩ := Fin.ext eq.symm
        subst i; exact List.getElem?_set_self (lt.trans_le space)
      · rw [List.getElem?_set_ne eq]; exact old i (by omega)
  obtain ⟨t,run,_,_,last,space,full⟩ := for_range "textPos" "length" readLetter I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run,⟨space,fun i => full i i.isLt⟩,by simpa [wordCode] using last⟩
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.BufferedSyntaxInput
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM
def embedTape (m : ℕ) (xs : List ℕ) : Word (m+1) := xs.map (fun k => Fin.ofNat (m+1) k)
theorem embed_tape_eq (m : ℕ) (xs : List ℕ) (bound : ∀ k∈xs,k ≤ m) : wordCode (embedTape m xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := bound a (by simp)
    simp only [embedTape,wordCode,List.map_cons,Fin.ofNat_eq_cast,Nat.cast_ofNat] at ih ⊢
    congr 1
    · change a%(m+1)=a
      exact Nat.mod_eq_of_lt (by omega)
    · exact ih (fun k hk => bound k (by simp [hk]))
def loadTape := Com.seq (.assign "length" (.var "inputLength")) readWord
theorem load_tape_native {B m : ℕ} (xs : List ℕ) (s : Env) (inp : s.inp=xs) (size : s.vars "inputLength"=xs.length)
    (bound : ∀ k∈xs,k ≤ m) (mf : m+1 < B) (fit : xs.length < B) (space : xs.length ≤ (s.arrs "letters").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B loadTape s t (12*xs.length+8) ∧
      Window t "letters" xs.length (fun i => xs[i.val]) ∧ t.inp=[] := by
  let raw := embedTape m xs
  have n : raw.length=xs.length := by simp [raw,embedTape]
  have eq : wordCode raw=xs := embed_tape_eq m xs bound
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar size fit)
  let a := s.setVar "length" xs.length
  obtain ⟨t,read,data,done⟩ := word_native (B := B) raw [] a (by simp [a,eq,inp]) (by simp [a,n]) (n ▸ fit) mf (n ▸ space)
  have h : Window t "letters" (wordCode raw).length (fun i => (wordCode raw)[i.val]) :=
    ⟨by simpa [wordCode] using data.size,fun i => by
      have f : i.val < raw.length := by simpa [wordCode] using i.isLt
      simpa [wordCode,List.getElem_map] using data.get ⟨i.val,f⟩⟩
  exact ⟨t,(set.seq read).mono (by change 2+(12*raw.length+6) ≤ _;rw [n];omega),
    (congrArg (fun xs : List ℕ => Window t "letters" xs.length (fun i => xs[i.val])) eq).mp h,done⟩
def textAfterPrefix := tabulate "savedInput" (.var "index") (.get "letters" (.add (.var "argCount") (.var "index")))
def splitTape := Com.seq (.assign "length" (.var "parseCursor")) (.seq (copyRange "letters" "argWords")
  (.seq (.assign "argCount" (.var "parseCursor")) (.seq (.assign "length" (.sub (.var "inputLength") (.var "argCount")))
    (.seq textAfterPrefix (copyRange "savedInput" "letters")))))
structure SplitTape {q : ℕ} (s : Env) (xs : List ℕ) (w : Word q) : Prop where
  count : s.vars "argCount"=xs.length
  packed : Window s "argWords" xs.length (fun i => xs[i.val])
  length : s.vars "length"=w.length
  chars : Window s "letters" w.length (fun i => w[i.val].val)
theorem split_tape_native {q B : ℕ} (xs : List ℕ) (w : Word q) (s : Env) (all : List ℕ) (parts : all=xs++wordCode w)
    (tape : Window s "letters" all.length (fun i => all[i.val])) (cursor : s.vars "parseCursor"=xs.length) (sz : s.vars "inputLength"=all.length)
    (fit : all.length < B) (alph : q < B) (words : ∀ z∈xs,z < B) (room : ∀ bank,all.length ≤ (s.arrs bank).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B splitTape s t (12*xs.length+26*w.length+26) ∧ SplitTape t xs w := by
  have total : all.length=xs.length+w.length := by simp [parts,wordCode]
  have arg : Window s "letters" xs.length (fun i => xs[i.val]) := ⟨(by omega : xs.length ≤ all.length).trans tape.size,fun i => by
    have a := window_slice tape [] xs (wordCode w) (by simpa using parts) i.val _ (List.getElem?_eq_getElem i.isLt);simpa using a⟩
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar cursor (show xs.length < B by omega))
  let a := s.setVar "length" xs.length
  obtain ⟨u,copy,compiled⟩ := copy_range (B := B) (dstName := "argWords") (by decide) (arg.setVar "length" xs.length)
    (fun i => words _ (List.getElem_mem i.isLt)) (show a.vars "length"=xs.length by simp [a]) (by omega) ((by omega : xs.length ≤ all.length).trans (room _))
  have begin := init.seq copy
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "argCount") (read_scalar ((begin.frame_var _ (by decide)).trans cursor) (show xs.length < B by omega))
  let b := u.setVar "argCount" xs.length
  have setup := begin.seq count
  have use := evalB_bin (op := .sub) (read_scalar ((setup.frame_var _ (by decide)).trans sz) fit)
    (read_scalar (show b.vars "argCount"=xs.length by simp [b]) (show xs.length < B by omega)) (show all.length-xs.length < B by omega)
  change _=some (all.length-xs.length) at use
  rw [show all.length-xs.length=w.length by omega] at use
  have length := Lax808846Proofs.Reasoning.Run.assign (x := "length") use
  let g := b.setVar "length" w.length
  have hdr := setup.seq length
  have live := tape.copy (hdr.frame_arr _ (by decide))
  have tsize : g.vars "length"=w.length := by simp [g]
  have argPtr : g.vars "argCount"=xs.length := by simp [g,b]
  have suffix := window_slice live xs (wordCode w) [] (by simpa using parts)
  have reads : ReadAt B "savedInput" g (.get "letters" (.add (.var "argCount") (.var "index"))) (fun i : Fin w.length => w[i.val].val) := by
    intro i v atI same
    have off := (same.scalar _ (by decide : "argCount"≠"index")).trans argPtr
    have cell := suffix i.val w[i.val].val (by simp [wordCode,i.isLt])
    rw [←same.array _ (by decide : "letters"≠"savedInput")] at cell
    exact evalB_get (evalB_bin (op := .add) (read_scalar off (by omega : xs.length < B)) (read_scalar atI (by omega : i.val < B))
      (show xs.length+i.val < B by omega)) cell (w[i.val].isLt.trans alph)
  obtain ⟨z,save,text⟩ := map_native "savedInput" _ _ tsize (by omega) (by rw [array_length hdr];exact (by omega : w.length ≤ all.length).trans (room _)) reads
  have before := hdr.seq save
  obtain ⟨t,restore,out⟩ := copy_range (B := B) (dstName := "letters") (by decide) text (fun i => w[i.val].isLt.trans alph)
    ((save.frame_var _ (by decide)).trans tsize) (by omega) (by rw [array_length before];exact (by omega : w.length ≤ all.length).trans (room _))
  have last := save.seq restore
  have endStep := count.seq (length.seq last)
  exact ⟨t,(init.seq (copy.seq endStep)).mono (by change 2+((12*xs.length+6)+(2+(4+((14*w.length+6)+(12*w.length+6))))) ≤ _;omega),
    (last.frame_var _ (by decide)).trans argPtr,compiled.copy (endStep.frame_arr _ (by decide)),(last.frame_var _ (by decide)).trans tsize,out⟩
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.ExpressionInputMachine
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM
variable {q : ℕ}
def exprHeader := Com.seq (.assign "nodes" (.lit 0)) (.seq (.assign "parseCursor" (.lit 0)) (.assign "pending" (.lit 1)))
def readExpressionInput := Com.seq loadTape (.seq exprHeader (.seq walkExpr splitTape))
theorem variables_length (e : BackreferenceMatching.Expr q) : e.variables.length ≤ e.size := by
  induction e <;> simp_all [BackreferenceMatching.Expr.variables,BackreferenceMatching.Expr.size] <;> omega
theorem code_bounds (names : List ℕ) (e : BackreferenceMatching.Expr q) :
    e.size ≤ (exprCodeWith names e).length ∧ (exprCodeWith names e).length ≤ 2*e.size ∧
    ∀ x∈exprCodeWith names e,x ≤ max 7 (max q names.length) := by
  have name (x : ℕ) : names.idxOf x ≤ max 7 (max q names.length) := (List.idxOf_le_length ..).trans (le_max_of_le_right (le_max_right ..))
  induction e with
  | zero | eps => simp [exprCodeWith,BackreferenceMatching.Expr.size] <;> omega
  | read x => have h := name x; simp [exprCodeWith,BackreferenceMatching.Expr.size] <;> omega
  | letter a => have h := a.isLt; simp [exprCodeWith,BackreferenceMatching.Expr.size] <;> omega
  | alt e f h j | seq e f h j => simp only [exprCodeWith,BackreferenceMatching.Expr.size,List.length_cons,List.length_append,List.mem_cons,List.mem_append]
                                 refine ⟨by omega,by omega,?_⟩;intro x inList;rcases inList with rfl|hl|hr
                                 · omega
                                 · exact h.2.2 x hl
                                 · exact j.2.2 x hr
  | star e h => simp only [exprCodeWith,BackreferenceMatching.Expr.size,List.length_cons,List.mem_cons]
                refine ⟨by omega,by omega,?_⟩;intro x inList;rcases inList with rfl|h'
                · omega
                · exact h.2.2 x h'
  | capture x e h => simp only [exprCodeWith,BackreferenceMatching.Expr.size,List.length_cons,List.mem_cons]
                     refine ⟨by omega,by omega,?_⟩;intro y inList;rcases inList with rfl|rfl|h'
                     · omega
                     · exact name x
                     · exact h.2.2 y h'
theorem names_length_le (xs : List ℕ) : xs.eraseDups.length ≤ xs.length := by
  have dedup (l acc : List ℕ) : (List.eraseDupsBy.loop (· == ·) l acc).length ≤ l.length + acc.length := by
    induction l generalizing acc with
    | nil => simp [List.eraseDupsBy.loop]
    | cons a l ih =>
      simp only [List.eraseDupsBy.loop,List.length_cons]
      split
      · have := ih acc; omega
      · have := ih (a::acc); simp only [List.length_cons] at this; omega
  simpa [List.eraseDups,List.eraseDupsBy] using dedup xs []
theorem expression_input_native {B : ℕ} (e : BackreferenceMatching.Expr q) (w : Word q) (s : Env)
    (inp : s.inp=regexInput e w) (len : s.vars "inputLength"=s.inp.length) (fit : s.inp.length+q+5762 < B)
    (room : ∀ k,s.inp.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B readExpressionInput s t (100*(s.inp.length+1)) ∧ t.vars "nodes"=e.size ∧
      SplitTape t (exprCode e) w ∧ t.inp=[] := by
  let xs := exprCode e
  let all := regexInput e w
  let names := e.variables.eraseDups
  let m := max 7 (max q names.length)
  have word : all=xs++wordCode w := rfl
  have sz : all.length=xs.length+w.length := by simp [word,wordCode]
  have eq : s.inp.length=all.length := congrArg List.length inp
  have parts := code_bounds names e
  change e.size ≤ xs.length ∧ xs.length ≤ 2*e.size ∧ ∀ x∈xs,x ≤ m at parts
  have nd := names_length_le e.variables
  have nr : names.length ≤ e.size := nd.trans (variables_length e)
  have mf : m+1 < B := by dsimp [m];omega
  have af : all.length < B := by omega
  have output : ∀ v∈all,v ≤ m := by
    intro v hv;rw [word,List.mem_append] at hv
    rcases hv with inCode|inText
    · exact parts.2.2 _ inCode
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp inText;have := a.isLt;dsimp [m];omega
  obtain ⟨u,load,raw,ended⟩ := load_tape_native (B := B) all s inp (len.trans eq) output mf af (eq ▸ room _)
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "nodes") (evalB_lit (σ := u) (show 0 < B by omega))
  let a := u.setVar "nodes" 0
  have cur := Lax808846Proofs.Reasoning.Run.assign (x := "parseCursor") (evalB_lit (σ := a) (show 0 < B by omega))
  let v := a.setVar "parseCursor" 0
  have one := Lax808846Proofs.Reasoning.Run.assign (x := "pending") (evalB_lit (σ := v) (show 1 < B by omega))
  let z := v.setVar "pending" 1
  have init := zero.seq (cur.seq one)
  have arena := raw.copy (init.frame_arr _ (by decide))
  have data : CodeAt z 0 ([e].flatMap (exprCodeWith names)) := by
    rw [List.flatMap_singleton]
    change CodeAt z 0 xs
    exact window_slice arena [] xs (wordCode w) (by simpa using word)
  have ns : forestSize [e]=e.size := by simp [forestSize]
  have count : ([e].flatMap (exprCodeWith names)).length=xs.length := by simp only [List.flatMap_singleton];rfl
  obtain ⟨g,walk,head,nodes⟩ := walk_expr_native (B := B) names [e] 0 0 z data (by simp [z,v]) (by simp [z,v,a]) (by simp [z]) (by omega)
    (by rw [count];omega) (by rw [ns];omega)
  have before := load.seq (init.seq walk)
  obtain ⟨t,split,info⟩ := split_tape_native (B := B) xs w g all word (arena.copy (walk.frame_arr _ (by decide)))
    (by simpa only [Nat.zero_add,count] using head) ((before.frame_var _ (by decide)).trans (len.trans eq)) af (by omega)
    (fun k h => (parts.2.2 k h).trans_lt (by omega)) (fun k => by rw [array_length before];exact eq ▸ room k)
  have last := init.seq (walk.seq split)
  exact ⟨t,(load.seq last).mono (by change 12*all.length+8+(2+(2+2)+(44*forestSize [e]+4+(12*xs.length+26*w.length+26))) ≤ _;rw [ns];omega),
    (split.frame_var _ (by decide)).trans (by simpa only [Nat.zero_add,ns] using nodes),info,(last.frame_inp (by decide)).trans ended⟩
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.RegexTokenRead
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def readToken := Com.seq (.read "tag") (.ite (.eq (.var "tag") (.lit 2)) (.read "symbol") (.assign "symbol" (.lit 0)))
def adjust := Com.ite (.lt (.var "tag") (.lit 3))
  (.assign "pending" (.sub (.var "pending") (.lit 1)))
  (.ite (.lt (.var "tag") (.lit 5)) (.assign "pending" (.add (.var "pending") (.lit 1))) .skip)
def writeToken := Com.seq (.store "syntax" (.var "nodes") (.var "tag")) (.store "literal" (.var "nodes") (.var "symbol"))
def tokenStep := Com.seq readToken (.seq adjust (.seq writeToken (next "nodes")))
def readForest := Com.while (.lt (.lit 0) (.var "pending")) tokenStep
theorem token_read {B : ℕ} (s : Env) (t : Token) (rest : List ℕ) (input : s.inp=t.words++rest)
    (tag : t.tag < B) (two : 2 < B) (plain : t.tag≠2 → t.symbol=0) :
    ∃ a, Lax808846Proofs.Reasoning.Run B readToken s a 7 ∧
      a.vars "tag"=t.tag ∧ a.vars "symbol"=t.symbol ∧ a.inp=rest := by
  by_cases literal : t.tag=2
  · have head : s.inp=t.tag::t.symbol::rest := by simpa [Token.words,literal] using input
    let v := {s.setVar "tag" t.tag with inp := t.symbol::rest}
    have read := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "tag") head
    have value : v.vars "tag"=t.tag := by simp [v,Env.setVar]
    have cond := evalB_condEq (read_scalar (B := B) value tag) (evalB_lit two)
    have branch := Lax808846Proofs.Reasoning.Run.ite_true (d := Com.assign "symbol" (.lit 0))
      (cond.trans (congrArg some (by simp [literal]))) (Lax808846Proofs.Reasoning.Run.read (x := "symbol") (show v.inp=t.symbol::rest from rfl))
    exact ⟨_,(read.seq branch).mono (by decide),by simp [v,Env.setVar],by simp [Env.setVar],rfl⟩
  · have head : s.inp=t.tag::rest := by simpa [Token.words,literal] using input
    let v := {s.setVar "tag" t.tag with inp := rest}
    have read := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "tag") head
    have value : v.vars "tag"=t.tag := by simp [v,Env.setVar]
    have cond := evalB_condEq (read_scalar (B := B) value tag) (evalB_lit two)
    have branch := Lax808846Proofs.Reasoning.Run.ite_false (c := Com.read "symbol")
      (cond.trans (congrArg some (by simp [literal]))) (Lax808846Proofs.Reasoning.Run.assign (x := "symbol") (evalB_lit (σ := v) (by omega : 0 < B)))
    exact ⟨_,read.seq branch,by simp [v,Env.setVar],by simp [plain literal],rfl⟩
theorem adjust_native {B q : ℕ} (r : Reg q) (rs : List (Reg q)) (s : Env) (op : s.vars "tag"=(root r).tag)
    (p : s.vars "pending"=(r::rs).length) (headers : 5 < B) (fit : (r::rs).length < B)
    (afterFits : (children r++rs).length < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B adjust s t 12 ∧ t.vars "pending"=(children r++rs).length := by
  let d := (r::rs).length
  let code := (root r).tag
  have f := (token_bound r).1.trans_lt headers
  have tag := read_scalar op f
  have lt3 := evalB_condLt tag (evalB_lit (by omega : 3 < B))
  have lt5 := evalB_condLt tag (evalB_lit headers)
  have rd := read_scalar p fit
  have spec := node_arity r rs
  change (children r++rs).length=(if code < 3 then d-1 else if code < 5 then d+1 else d) at spec
  by_cases leaf : code < 3
  · rw [if_pos leaf] at spec
    have dec := Lax808846Proofs.Reasoning.Run.assign (x := "pending") (evalB_bin (op := .sub) rd
      (evalB_lit (by omega : 1 < B)) (show d-1 < B by omega))
    have branch := Lax808846Proofs.Reasoning.Run.ite_true (d := .ite (.lt (.var "tag") (.lit 5))
      (.assign "pending" (.add (.var "pending") (.lit 1))) .skip) (lt3.trans (congrArg some (by simpa [code] using leaf))) dec
    exact ⟨_,branch.mono (by decide),by simp [spec,d]⟩
  · rw [if_neg leaf] at spec
    by_cases binary : code < 5
    · rw [if_pos binary] at spec
      have inc := Lax808846Proofs.Reasoning.Run.assign (x := "pending") (evalB_bin (op := .add) rd
        (evalB_lit (by omega : 1 < B)) (show d+1 < B by rwa [←spec]))
      have b := Lax808846Proofs.Reasoning.Run.ite_true (d := .skip) (lt5.trans (congrArg some (by simpa [code] using binary))) inc
      have op := Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "pending" (.sub (.var "pending") (.lit 1)))
        (lt3.trans (congrArg some (by simpa [code] using leaf))) b
      exact ⟨_,op,by simp [spec,d]⟩
    · rw [if_neg binary] at spec
      have b := Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "pending" (.add (.var "pending") (.lit 1)))
        (lt5.trans (congrArg some (by simpa [code] using binary))) Lax808846Proofs.Reasoning.Run.skip
      have op := Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "pending" (.sub (.var "pending") (.lit 1)))
        (lt3.trans (congrArg some (by simpa [code] using leaf))) b
      exact ⟨_,op.mono (by decide),p.trans spec.symm⟩
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.RegexTokenStore
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- The preorder token arrays may start anywhere in the shared syntax arena. -/
structure Stored (s : Env) (base : ℕ) (xs : List Token) : Prop where
  get : ∀ (i : ℕ) (v : Token), xs[i]?=some v →
    (s.arrs "syntax")[base+i]?=some v.tag ∧ (s.arrs "literal")[base+i]?=some v.symbol
theorem Stored.copy {s t : Env} {base : ℕ} {xs : List Token} (h : Stored s base xs)
    (tags : t.arrs "syntax"=s.arrs "syntax") (symbols : t.arrs "literal"=s.arrs "literal") : Stored t base xs :=
  ⟨fun i v hv => by rw [tags,symbols]; exact h.get i v hv⟩
theorem store_native {B : ℕ} (s : Env) (base : ℕ) (xs : List Token) (v : Token) (old : Stored s base xs)
    (index : s.vars "nodes"=base+xs.length) (fit : base+xs.length < B) (tag : s.vars "tag"=v.tag)
    (symbol : s.vars "symbol"=v.symbol) (tf : v.tag < B) (sf : v.symbol < B)
    (space : base+xs.length < (s.arrs "syntax").length ∧ base+xs.length < (s.arrs "literal").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B writeToken s t 6 ∧ Stored t base (xs++[v]) := by
  let n := base+xs.length
  have put := Lax808846Proofs.Reasoning.Run.store (a := "syntax") (read_scalar index fit) (read_scalar tag tf) space.1
  let u := s.setArr "syntax" n v.tag
  have put' := Lax808846Proofs.Reasoning.Run.store (a := "literal")
    (read_scalar (show u.vars "nodes"=n from index) fit) (read_scalar (show u.vars "symbol"=v.symbol from symbol) sf)
    (show n < (u.arrs "literal").length by simpa [u,n,Env.setArr] using space.2)
  let t := u.setArr "literal" n v.symbol
  refine ⟨t,put.seq put',⟨?_⟩⟩
  intro i w found
  have first : t.arrs "syntax"=(s.arrs "syntax").set n v.tag := by simp [t,u,Env.setArr]
  have second : t.arrs "literal"=(s.arrs "literal").set n v.symbol := by simp [t,u,Env.setArr]
  rw [first,second]
  by_cases prior : i < xs.length
  · have live : xs[i]?=some w := by simpa [List.getElem?_append_left prior] using found
    have ne : n≠base+i := by dsimp [n]; omega
    rw [List.getElem?_set_ne ne,List.getElem?_set_ne ne]
    exact old.get i w live
  · obtain ⟨size,_⟩ := List.getElem?_eq_some_iff.mp found
    have eq : i=xs.length := by simp at size; omega
    subst i
    have same : v=w := by simpa using found
    rw [←same]
    exact ⟨List.getElem?_set_self space.1,List.getElem?_set_self space.2⟩
theorem forest_width {q : ℕ} (rs : List (Reg q)) : rs.length ≤ (rs.flatMap tokens).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have nonempty : 0 < regSize r := by cases r <;> simp [regSize]
    simp only [List.length_cons,List.flatMap_cons,List.length_append,tokens_length]; omega
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.RegexForestMachine
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem forest_from {q B : ℕ} (rs : List (Reg q)) (base : ℕ) (done : List Token)
    (tail : List ℕ) (s : Env) (large : max q 5 < B)
    (pending : s.vars "pending"=rs.length) (nodes : s.vars "nodes"=base+done.length)
    (tape : s.inp=rs.flatMap regCode++tail) (stored : Stored s base done)
    (fit : base+done.length+(rs.flatMap tokens).length < B)
    (space : ∀ x, x∈["syntax","literal"] → base+done.length+(rs.flatMap tokens).length ≤ (s.arrs x).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B readForest s t (33*(rs.flatMap tokens).length+4) ∧
      t.vars "nodes"=base+done.length+(rs.flatMap tokens).length ∧ t.inp=tail ∧
      Stored t base (done++rs.flatMap tokens) := by
  have pendingFits : rs.length < B := (forest_width rs).trans_lt (by omega)
  have test := evalB_condLt (evalB_lit (σ := s) (show 0 < B by omega)) (read_scalar pending pendingFits)
  cases rs with
  | nil =>
    have halt := Lax808846Proofs.Reasoning.Run.while_false (c := tokenStep) (test.trans (congrArg some (by simp)))
    exact ⟨s,by simpa [readForest] using halt,by simpa using nodes,by simpa using tape,by simpa using stored⟩
  | cons r others =>
    let todo := children r++others
    let v := root r
    have split := token_peel r others
    have len : ((r::others).flatMap tokens).length=(todo.flatMap tokens).length+1 := by rw [split]; rfl
    have input : s.inp=v.words++(todo.flatMap regCode++tail) := by rw [tape,words_peel,List.append_assoc]
    obtain ⟨tf,sf,plain⟩ := token_bound r
    have tagFits : v.tag < B := tf.trans_lt (by omega)
    have symbolFits : v.symbol < B := by
      by_cases lit : (root r).tag=2
      · exact (sf lit).trans (by omega)
      · change (root r).symbol < B; rw [plain lit]; omega
    obtain ⟨u,read,tag,symbol,rest⟩ := token_read s v _ input tagFits (by omega) plain
    have pend := (read.frame_var "pending" (by decide)).trans pending
    have nextFits : todo.length < B := (forest_width todo).trans_lt (by omega)
    obtain ⟨a,adj,future⟩ := adjust_native r others u tag pend (by omega) pendingFits nextFits
    have pre := read.seq adj
    have eq := (pre.frame_var "nodes" (by decide)).trans nodes
    obtain ⟨b,store,cells⟩ := store_native a base done v
      (stored.copy (pre.frame_arr _ (by decide)) (pre.frame_arr _ (by decide)))
      eq (by omega) ((adj.frame_var "tag" (by decide)).trans tag)
      ((adj.frame_var "symbol" (by decide)).trans symbol) tagFits symbolFits
      ⟨by rw [array_length pre]; have := space "syntax" (by simp); omega,
       by rw [array_length pre]; have := space "literal" (by simp); omega⟩
    have afterStore := (store.frame_var "nodes" (by decide)).trans eq
    have inc := advance (B := B) b "nodes" _ afterStore (by omega)
    let c := b.setVar "nodes" (base+done.length+1)
    have run := read.seq (adj.seq (store.seq inc))
    have atNode : c.vars "nodes"=base+(done++[v]).length := by simp [c,Nat.add_assoc]
    have tape' : c.inp=todo.flatMap regCode++tail :=
      ((adj.seq (store.seq inc)).frame_inp (by decide)).trans rest
    have pending' : c.vars "pending"=todo.length := ((store.seq inc).frame_var "pending" (by decide)).trans future
    obtain ⟨z,more,count,endTape,result⟩ := forest_from todo base (done++[v]) tail c large pending' atNode
      tape' (cells.copy rfl rfl) (by simp only [List.length_append,List.length_singleton]; omega)
      (fun x hx => by rw [array_length run]; have h := space x hx; simp only [List.length_append,List.length_singleton]; omega)
    obtain ⟨k,hk,first⟩ := run
    obtain ⟨l,hl,following⟩ := more
    have yes : (Cond.lt (.lit 0) (.var "pending")).evalB B s=some true := by simpa using test
    have loop := BigStepB.while_true yes first following
    refine ⟨z,⟨_,?_,loop⟩,?_,endTape,?_⟩
    · change 1+3+k+l ≤ _
      omega
    · simp only [List.length_append,List.length_singleton] at count; omega
    · rw [split]; simpa [List.append_assoc,todo,v] using result
termination_by (rs.flatMap tokens).length
decreasing_by subst rs; rw [token_peel]; simp
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.RepetitionInputMachine
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem tag_limit {q : ℕ} (r : Reg q) : ∀ v∈tokens r, v.tag ≤ 5 := by
  induction r <;> simp_all [tokens] <;> grind
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.TokenArgumentBuffer
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure ArgPrefix (s : Env) (words : List ℕ) : Prop where
  count : s.vars "argCount"=words.length
  present : ∀ (i v : ℕ), words[i]?=some v → (s.arrs "argWords")[i]?=some v
theorem ArgPrefix.transfer {s t : Env} {words : List ℕ} (h : ArgPrefix s words)
    (ptr : t.vars "argCount"=s.vars "argCount") (buf : t.arrs "argWords"=s.arrs "argWords") : ArgPrefix t words :=
  ⟨ptr.trans h.count,fun i v hv => by rw [buf]; exact h.present i v hv⟩
def pushWord (src : String) := Com.seq (.store "argWords" (.var "argCount") (.get src (.var "rawIndex"))) (next "argCount")
def pushToken := Com.seq (pushWord "syntax") (.ite (.eq (.get "syntax" (.var "rawIndex")) (.lit 2)) (pushWord "literal") .skip)
def encodeTokens := Com.seq (.assign "argCount" (.lit 0)) (forRange "rawIndex" "nodes" pushToken)
private theorem push_word {B i v : ℕ} (s : Env) (src : String) (xs : List ℕ) (old : ArgPrefix s xs)
    (key : s.vars "rawIndex"=i) (read : (s.arrs src)[i]?=some v) (iv : i < B) (vf : v < B)
    (fit : xs.length+1 < B) (space : xs.length < (s.arrs "argWords").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (pushWord src) s t 8 ∧ ArgPrefix t (xs++[v]) := by
  have get := evalB_get (read_scalar key iv) read vf
  have put := Lax808846Proofs.Reasoning.Run.store (a := "argWords") (read_scalar old.count (show xs.length < B by omega)) get space
  let a := s.setArr "argWords" xs.length v
  have inc := advance (B := B) a "argCount" xs.length old.count fit
  let t := a.setVar "argCount" (xs.length+1)
  refine ⟨t,put.seq inc,⟨by simp [t],?_⟩⟩
  intro j val hit
  have arr : t.arrs "argWords"=(s.arrs "argWords").set xs.length v := by simp [t,a,Env.setArr]
  rw [arr]
  by_cases prior : j < xs.length
  · rw [List.getElem?_set_ne (by omega : xs.length≠j)]
    exact old.present j val (by simpa [List.getElem?_append_left prior] using hit)
  · obtain ⟨idx,_⟩ := List.getElem?_eq_some_iff.mp hit
    have pos : j=xs.length := by simp at idx; omega
    subst j
    have same : v=val := by simpa using hit
    rw [←same]; exact List.getElem?_set_self space
theorem encode_native {B : ℕ} (s : Env) (xs : List Token) (nodes : s.vars "nodes"=xs.length) (storedTokens : Stored s 0 xs)
    (fit : (xs.flatMap Token.words).length < B) (nf : xs.length < B) (headers : 2 < B)
    (values : ∀ v∈xs, v.tag < B ∧ v.symbol < B) (room : (xs.flatMap Token.words).length ≤ (s.arrs "argWords").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B encodeTokens s t (29*xs.length+8) ∧
      t.vars "argCount"=(xs.flatMap Token.words).length ∧
      Window t "argWords" (xs.flatMap Token.words).length (fun i => (xs.flatMap Token.words)[i.val]) := by
  let pre := fun k => (xs.take k).flatMap Token.words
  let I k (u : Env) := u.vars "rawIndex"=k ∧ u.vars "nodes"=xs.length ∧ Stored u 0 xs ∧
    ArgPrefix u (pre k) ∧ (xs.flatMap Token.words).length ≤ (u.arrs "argWords").length
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "argCount") (evalB_lit (σ := s) (show 0 < B by omega))
  let a := s.setVar "argCount" 0
  let first := a.setVar "rawIndex" 0
  have init : I 0 first := ⟨by simp [first],by simpa [a,first] using nodes,storedTokens.copy rfl rfl,
    ⟨by simp [first,a,pre],by simp [pre]⟩,room⟩
  have item k (lt : k < xs.length) u (inv : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B pushToken u t 21 ∧ t.vars "rawIndex"=k ∧ I (k+1) (t.setVar "rawIndex" (k+1)) := by
    obtain ⟨index,sz,stored,input,cap⟩ := inv
    let v := xs[k]
    have get := stored.get k v (List.getElem?_eq_getElem lt)
    simp only [Nat.zero_add] at get
    have hlen : pre (k+1)=pre k++v.words := by
      simp only [pre,←List.take_concat_get lt,List.concat_eq_append,List.flatMap_append,List.flatMap_singleton,v]
    have bound : (pre (k+1)).length ≤ (xs.flatMap Token.words).length := by
      have eq := congrArg (fun ts : List Token => (ts.flatMap Token.words).length) (List.take_append_drop (k+1) xs)
      simp only [List.flatMap_append,List.length_append] at eq
      change ((xs.take (k+1)).flatMap Token.words).length ≤ _; omega
    have width : 1 ≤ v.words.length := by unfold Token.words; split <;> simp
    have vf := values v (List.getElem_mem lt)
    have space : (pre k).length+v.words.length ≤ (xs.flatMap Token.words).length := by rwa [hlen,List.length_append] at bound
    obtain ⟨z,tag,buf⟩ := push_word u "syntax" (pre k) input index get.1 (lt.trans nf) vf.1 (by omega) (by omega)
    have idx := (tag.frame_var "rawIndex" (by decide)).trans index
    have op := evalB_get (read_scalar idx (lt.trans nf)) (by rw [tag.frame_arr "syntax" (by decide)]; exact get.1) vf.1
    have test := evalB_condEq op (evalB_lit headers)
    have clause : ∃ t, Lax808846Proofs.Reasoning.Run B (.ite (.eq (.get "syntax" (.var "rawIndex")) (.lit 2)) (pushWord "literal") .skip) z t 13 ∧
        ArgPrefix t (pre (k+1)) := by
      by_cases literal : v.tag=2
      · have len : v.words.length=2 := by simp [Token.words,literal]
        obtain ⟨t,lit,endBuf⟩ := push_word z "literal" (pre k++[v.tag]) buf idx
          (by rw [tag.frame_arr "literal" (by decide)]; exact get.2) (lt.trans nf) vf.2 (by simp; omega)
          (by rw [array_length tag]; simp; omega)
        exact ⟨t,Lax808846Proofs.Reasoning.Run.ite_true (d := .skip) (test.trans (congrArg some (by simp [literal]))) lit,
          by simpa [hlen,Token.words,literal,List.append_assoc] using endBuf⟩
      · have run := Lax808846Proofs.Reasoning.Run.ite_false (c := pushWord "literal") (test.trans (congrArg some (by simp [literal]))) Lax808846Proofs.Reasoning.Run.skip
        exact ⟨z,run.mono (by decide),by simpa [hlen,Token.words,literal] using buf⟩
    obtain ⟨t,more,result⟩ := clause
    have run := tag.seq more
    exact ⟨t,run,(run.frame_var _ (by decide)).trans index,by simp,by simpa using (run.frame_var _ (by decide)).trans sz,
      (stored.copy (run.frame_arr _ (by decide)) (run.frame_arr _ (by decide))).copy rfl rfl,
      result.transfer (by simp) rfl,by change _ ≤ (t.arrs "argWords").length; rwa [array_length run]⟩
  obtain ⟨t,loop,_,_,_,result,space⟩ := for_range "rawIndex" "nodes" pushToken I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item a init
  have endBuf : ArgPrefix t (xs.flatMap Token.words) := by simpa [pre] using result
  exact ⟨t,(zero.seq loop).mono (by change 2+(29*xs.length+6) ≤ _; omega),endBuf.count,
    ⟨space,fun i => endBuf.present _ _ (List.getElem?_eq_getElem i.isLt)⟩⟩
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.RepetitionFrontData
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RegexInput BackreferenceMatching.Functional Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram
theorem symbols_bounded {q : ℕ} (r : Reg q) : ∀ t∈tokens r,t.symbol ≤ q := by
  induction r with
  | zero | epsilon => simp [tokens]
  | char a => simpa [tokens] using a.isLt.le
  | plus a b left right | comp a b left right =>
    intro t mem; simp only [tokens,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|h|h
    · exact Nat.zero_le _
    · exact left _ h
    · exact right _ h
  | star a ih =>
    intro t mem; simp only [tokens,List.mem_cons] at mem
    rcases mem with rfl|h
    · exact Nat.zero_le _
    · exact ih _ h
theorem code_bounded {q : ℕ} (r : Reg q) : ∀ v∈regCode r,v ≤ max q 5 := by
  intro v mem
  rw [←token_words] at mem
  obtain ⟨t,hit,word⟩ := List.mem_flatMap.mp mem
  have tag := tag_limit r t hit
  have symbol := symbols_bounded r t hit
  unfold Token.words at word
  split at word <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at word
  · rcases word with rfl|rfl <;> omega
  · subst v; omega
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.NativePatternInput
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RegexInput BackreferenceMatching.Functional
def physicalStart (capacity : ℕ) (input : List ℕ) := (initEnv (fun _ => capacity) input).setVar "inputLength" input.length
theorem isolated_names (names : List String) (proof : names.all (fun a => decide (a.toList.head?≠some 'V'))=true) (x : String) :
    Buffered.privateName x∉names := by
  intro h
  have eq := of_decide_eq_true (List.all_eq_true.mp proof (Buffered.privateName x) h)
  exact eq (by simp [Buffered.privateName])
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.BranchInputMachine
section
namespace BackreferenceMatching.RegexInput
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Repetition.IndexRAM
variable {q : ℕ}
def branchTrees (p : Branch q) := [p.first,p.copy,p.middle,p.last]
def readBranchInput := Com.seq (.assign "nodes" (.lit 0)) (.seq (.assign "pending" (.lit 4)) (.seq readForest
  (.seq encodeTokens (.seq (.assign "length" (.sub (.var "inputLength") (.var "argCount"))) readWord))))
structure RawBranch (s : Env) (p : Branch q) (w : Word q) : Prop where
  nodes : s.vars "nodes"=p.size
  width : s.vars "argCount"=p.code.length
  pattern : Window s "argWords" p.code.length (fun i => p.code[i.val])
  length : s.vars "length"=w.length
  text : Window s "letters" w.length (fun i => w[i.val].val)
theorem branch_input_native {B : ℕ} (p : Branch q) (w : Word q) (s : Env)
    (input : s.inp=p.code++wordCode w) (total : s.vars "inputLength"=s.inp.length)
    (fit : s.inp.length < B) (alphabet : max q 5 < B) (room : ∀ k,s.inp.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B readBranchInput s t (64*p.size+12*w.length+26) ∧ RawBranch t p w ∧ t.inp=[] := by
  let rs := branchTrees p
  let ts := rs.flatMap tokens
  have encoded : s.inp.length=p.code.length+w.length := by simp [input,wordCode]
  have len : ts.length=p.size := by simp [ts,rs,branchTrees,Branch.size,Nat.add_assoc]
  have words : ts.flatMap Token.words=p.code := by simp [ts,rs,branchTrees,Branch.code,token_words,List.append_assoc]
  have atLeast (r : Reg q) : regSize r ≤ (regCode r).length := by induction r <;> simp_all [regCode,regSize] <;> omega
  have count : p.size ≤ p.code.length := by
    have ha := atLeast p.first;have hb := atLeast p.copy;have hc := atLeast p.middle;have hd := atLeast p.last
    simp only [Branch.size,Branch.code,List.length_append];omega
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "nodes") (evalB_lit (σ := s) (show 0 < B by omega))
  let a := s.setVar "nodes" 0
  have four := Lax808846Proofs.Reasoning.Run.assign (x := "pending") (evalB_lit (σ := a) (show 4 < B by omega))
  let v := a.setVar "pending" 4
  obtain ⟨u,parse,nodes,tail,stored⟩ := forest_from rs 0 [] (wordCode w) v alphabet (by simp [v,rs,branchTrees]) (by simp [v,a])
    (by simpa [v,a,Branch.code,rs,branchTrees,List.append_assoc] using input) ⟨by simp⟩
    (by change 0+0+ts.length < B;omega) (fun k _ => by change 0+0+ts.length ≤ (s.arrs k).length;exact (by omega : 0+0+ts.length ≤ s.inp.length).trans (room k))
  have nodes' : u.vars "nodes"=ts.length := by simpa only [Nat.zero_add,List.length_nil] using nodes
  have visible : Stored u 0 ts := by simpa only [List.nil_append] using stored
  have symbols (v : Token) (hv : v∈ts) : v.tag < B ∧ v.symbol < B := by
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hv
    have ht := tag_limit r v hr;have hs := symbols_bounded r v hr;omega
  have parseAll := zero.seq (four.seq parse)
  obtain ⟨z,emit,width,data⟩ := encode_native u ts nodes' visible (by rw [words];omega) (by omega) (by omega) symbols
    (by rw [words,array_length parseAll];exact (by omega : p.code.length ≤ s.inp.length).trans (room _))
  rw [words] at width
  have data' := (congrArg (fun xs : List ℕ => Window z "argWords" xs.length (fun i => xs[i.val])) words).mp data
  have before := parseAll.seq emit
  have all := (before.frame_var _ (by decide)).trans total
  have size := evalB_bin (op := .sub) (read_scalar all fit) (read_scalar width (show p.code.length < B by omega))
    (show s.inp.length-p.code.length < B by omega)
  change _=some (s.inp.length-p.code.length) at size
  rw [show s.inp.length-p.code.length=w.length by omega] at size
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "length") size
  let z' := z.setVar "length" w.length
  have rem := ((emit.seq set).frame_inp (by decide)).trans tail
  obtain ⟨t,load,ws,done⟩ := word_native (B := B) w [] z' (by simpa only [List.append_nil] using rem) (by simp [z']) (by omega) (by omega)
    (by rw [show (z'.arrs "letters").length=(s.arrs "letters").length from array_length before _];exact (by omega : w.length ≤ s.inp.length).trans (room _))
  have after := set.seq load
  have ending := emit.seq after
  refine ⟨t,(zero.seq (four.seq (parse.seq ending))).mono ?_,
    ⟨(ending.frame_var _ (by decide)).trans (nodes'.trans len),(after.frame_var _ (by decide)).trans width,
     data'.copy (after.frame_arr _ (by decide)),(load.frame_var _ (by decide)).trans (by simp [z']),ws⟩,done⟩
  change 2+(2+((33*ts.length+4)+((29*ts.length+8)+(4+(12*w.length+6))))) ≤ _
  omega
end BackreferenceMatching.RegexInput
end

-- BackreferenceMatching.MatchingSourceInput
section
namespace BackreferenceMatching.MatchingSource
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open RegexInput Repetition.IndexRAM
variable {q : ℕ}
def input (x : MatchingSource q) (w : Word q) := x.syntaxCode++wordCode w
def shortMode (x : MatchingSource q) (n : ℕ) := decide (n+2 ≤ 2^x.exponent)
def sourceReader (expression : Bool) := if expression then readExpressionInput else readBranchInput
theorem input_length (x : MatchingSource q) (w : Word q) : (x.input w).length=x.syntaxCode.length+w.length := by simp [input,wordCode]
theorem syntax_values (x : MatchingSource q) (v : ℕ) (mem : v∈x.syntaxCode) : v ≤ q+x.nodes+8 := by
  cases x with
  | branch p =>
    change v∈regCode p.first++regCode p.copy++regCode p.middle++regCode p.last at mem
    simp only [List.mem_append] at mem
    rcases mem with ((h|h)|h)|h
    all_goals have t := code_bounded _ _ h;omega
  | expression e =>
    have h := (code_bounds e.variables.eraseDups e).2.2 _ mem
    have n := (names_length_le e.variables).trans (RegexInput.variables_length e)
    change v ≤ q+e.size+8
    omega
theorem input_values (x : MatchingSource q) (w : Word q) (v : ℕ) (mem : v∈x.input w) : v ≤ q+x.nodes+8 := by
  rcases List.mem_append.mp mem with h|h
  · exact syntax_values x v h
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h;have := a.isLt;omega
theorem argument_values (x : MatchingSource q) (short : Bool) (v : ℕ) (mem : v∈x.argument short) : v ≤ q+x.nodes+8 := by
  rcases List.mem_append.mp mem with h|h
  · exact syntax_values x v h
  · have eq := (List.mem_replicate.mp h).2;omega
theorem selected_argument (x : MatchingSource q) (n : ℕ) :
    (x.argument (x.shortMode n)).length ≤ x.syntaxCode.length+n+1 ∧
    (x.argument (x.shortMode n)).length ≤ x.syntaxCode.length+2^x.exponent := by
  by_cases boundary : n+2 ≤ 2^x.exponent
  · simp [argument,shortMode,boundary] <;> omega
  · simp [argument,shortMode,boundary];omega
theorem read_source {B : ℕ} (x : MatchingSource q) (w : Word q) (s : Env) (iv : s.inp=x.input w)
    (length : s.vars "inputLength"=s.inp.length) (fit : s.inp.length+q+5762 < B) (room : ∀ k,s.inp.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (sourceReader x.isExpr) s t (100*(s.inp.length+1)) ∧
      t.vars "nodes"=x.nodes ∧ SplitTape t x.syntaxCode w ∧ t.inp=[] := by
  cases x with
  | expression e => exact expression_input_native e w s iv length fit room
  | branch p =>
    obtain ⟨t,run,raw,done⟩ := branch_input_native (B := B) p w s iv length (by omega) (by omega) room
    have size := (syntax_sizes (.branch p)).1
    have count := input_length (.branch p) w
    change p.size ≤ p.code.length at size
    change _=p.code.length+w.length at count
    exact ⟨t,run.mono (by change _ ≤ 100*(s.inp.length+1);rw [iv,count];omega),raw.nodes,⟨raw.width,raw.pattern,raw.length,raw.text⟩,done⟩
end BackreferenceMatching.MatchingSource
end

-- BackreferenceMatching.GradedPolynomial
section
namespace BackreferenceMatching
/-- The degrees track the independent multiplicities used by a RAM cost analysis. -/
structure SizeMeasures (I : Type) where
  size : I → ℕ
  copies : I → ℕ
  text : I → ℕ
  levels : I → ℕ
  copies_pos : ∀ i, 0 < copies i
  text_pos : ∀ i, 0 < text i
  levels_pos : ∀ i, 0 < levels i
namespace SizeMeasures
variable {I : Type} {G : SizeMeasures I}
def weight (G : SizeMeasures I) (a n l : ℕ) (i : I) := (G.copies i)^a*(G.text i)^n*(G.levels i)^l
def Rate (G : SizeMeasures I) (a n l : ℕ) (f : I → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomialBound p ∧ ∀ i, f i ≤ p (G.size i)*G.weight a n l i
theorem Rate.smaller {a n l : ℕ} {f g : I → ℕ} (h : G.Rate a n l g) (le : ∀ i,f i ≤ g i) : G.Rate a n l f := by
  obtain ⟨p,deg,ok⟩ := h
  exact ⟨p,deg,fun i => (le i).trans (ok i)⟩
theorem scalar (G : SizeMeasures I) {p : ℕ → ℕ} (poly : PolynomialBound p) : G.Rate 0 0 0 (fun i => p (G.size i)) :=
  ⟨p,poly,by simp [weight]⟩
theorem constant (G : SizeMeasures I) (c : ℕ) : G.Rate 0 0 0 (fun _ => c) :=
  G.scalar (PolynomialBound.constant c)
theorem sizeRate (G : SizeMeasures I) : G.Rate 0 0 0 G.size := G.scalar PolynomialBound.variable
theorem textRate (G : SizeMeasures I) : G.Rate 0 1 0 G.text :=
  ⟨fun _ => 1,PolynomialBound.constant 1,by simp [weight]⟩
theorem levelsRate (G : SizeMeasures I) : G.Rate 0 0 1 G.levels :=
  ⟨fun _ => 1,PolynomialBound.constant 1,by simp [weight]⟩
private theorem weight_mono (G : SizeMeasures I) {a b n m l k : ℕ} (i : I) (ab : a ≤ b) (nm : n ≤ m) (lk : l ≤ k) :
    G.weight a n l i ≤ G.weight b m k i :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (G.copies_pos i) ab) (Nat.pow_le_pow_right (G.text_pos i) nm))
    (Nat.pow_le_pow_right (G.levels_pos i) lk)
theorem Rate.add {a n l b m k : ℕ} {f g : I → ℕ} (x : G.Rate a n l f) (y : G.Rate b m k g) :
    G.Rate (max a b) (max n m) (max l k) (fun i => f i+g i) := by
  obtain ⟨p,hp,px⟩ := x
  obtain ⟨q,hq,qy⟩ := y
  refine ⟨fun s => p s+q s,hp.add hq,fun i => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((px i).trans (Nat.mul_le_mul_left _ (weight_mono G i (Nat.le_max_left ..) (Nat.le_max_left ..) (Nat.le_max_left ..))))
    ((qy i).trans (Nat.mul_le_mul_left _ (weight_mono G i (Nat.le_max_right ..) (Nat.le_max_right ..) (Nat.le_max_right ..))))
theorem Rate.mul {a n l b m k : ℕ} {f g : I → ℕ} (x : G.Rate a n l f) (y : G.Rate b m k g) :
    G.Rate (a+b) (n+m) (l+k) (fun i => f i*g i) := by
  obtain ⟨p,hp,px⟩ := x
  obtain ⟨q,hq,qy⟩ := y
  refine ⟨fun s => p s*q s,hp.mul hq,fun i => (Nat.mul_le_mul (px i) (qy i)).trans_eq ?_⟩
  simp only [weight,pow_add]
  ring
theorem Rate.scalarPow {f : I → ℕ} (x : G.Rate 0 0 0 f) (k : ℕ) : G.Rate 0 0 0 (fun i => (f i)^k) := by
  obtain ⟨p,hp,px⟩ := x
  refine ⟨fun s => (p s)^k,hp.pow k,fun i => ?_⟩
  simpa [weight] using Nat.pow_le_pow_left (by simpa [weight] using px i : f i ≤ p (G.size i)) k
theorem Rate.coefficients {a n l : ℕ} {f : I → ℕ} (x : G.Rate a n l f) :
    ∃ c d, ∀ i, f i ≤ c*(G.size i+1)^d*G.weight a n l i := by
  obtain ⟨p,⟨c,d,degree⟩,bound⟩ := x
  exact ⟨c,d,fun i => (bound i).trans (Nat.mul_le_mul_right _ (degree _))⟩
end SizeMeasures
end BackreferenceMatching

end

-- BackreferenceMatching.JobGeneratorBounds
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun SubstringIndex.ContextQueries
variable {q : ℕ}
def wordsBound (q z : ℕ) := 1+z+q*(z*z)
def chargeCap (q z : ℕ) := patternBudget q z z+40*wordsBound q z+64
def packetCostCap (q z : ℕ) := chargeCap q z+chargeCap q z+chargeCap q z+chargeCap q z+100
def packetLenCap (q z : ℕ) := 6+(wordsBound q z+(wordsBound q z+(wordsBound q z+wordsBound q z)))
def choiceCap (q z : ℕ) := ((bitLookupTime (wordsBound q z)+bitLookupTime (wordsBound q z)+80)+100)*q+24
def pairCostCap (q z : ℕ) := 24*(z+z)+z*(choiceCap q z+240)+120*z+100*(z+z+z+z)+
  packetCostCap q z+packetCostCap q z+10*packetLenCap q z+200
def collectCap (q z : ℕ) := 2000*(z^2+z^2)+patternBudget q z z+patternBudget q z z+20*(z+z)+pairTime z z+24*q+
  (pairCostCap q z+10*(packetLenCap q z+packetLenCap q z)+20)*(z*z)+160
def planAllowance (q z : ℕ) := collectCap q z+packetCostCap q z+2*(z*z+1)*packetLenCap q z+
  8*wordsBound q z+8*z+z*z+q+200
theorem allowance_polynomial (q : ℕ) : PolynomialBound (planAllowance q) := by
  change PolynomialBound (fun z => planAllowance q z)
  unfold planAllowance collectCap pairCostCap choiceCap packetCostCap packetLenCap chargeCap wordsBound patternBudget letterBudget rowBudget pairTime bitLookupTime
  repeat' first | apply PolynomialBound.variable | apply PolynomialBound.constant | apply PolynomialBound.add
                | apply PolynomialBound.mul | apply PolynomialBound.pow
theorem reg_limits (r : Reg q) {z : ℕ} (h : regSize r+1 ≤ z) : regSize r ≤ z ∧ (positions r).length ≤ z := by
  have pos : (positions r).length ≤ regSize r+1 := by simpa using positionNFA_card r
  omega
theorem word_cap (r : Reg q) {z : ℕ} (h : regSize r+1 ≤ z) : (patternWords r).length ≤ wordsBound q z := by
  have pos := (reg_limits r h).2
  rw [pattern_words_length]
  unfold wordsBound
  gcongr
theorem pattern_cap (r : Reg q) {z : ℕ} (h : regSize r+1 ≤ z) : patternBudget q (regSize r) (positions r).length ≤ patternBudget q z z := by
  obtain ⟨s,p⟩ := reg_limits r h
  unfold patternBudget letterBudget rowBudget
  dsimp only
  gcongr
theorem charge_cap (r : Reg q) {z : ℕ} (h : regSize r+1 ≤ z) : packetCharge r ≤ chargeCap q z := by
  unfold packetCharge chargeCap
  gcongr
  · exact pattern_cap _ h
  · exact word_cap _ h
theorem packet_caps {z : ℕ} {a e d c : Reg q} (dir keep : ℕ)
    (ha : regSize a+1 ≤ z) (he : regSize e+1 ≤ z) (hd : regSize d+1 ≤ z) (hc : regSize c+1 ≤ z) :
    (packetWords dir keep a e d c).length ≤ packetLenCap q z ∧ packetTime a e d c ≤ packetCostCap q z := by
  have as := word_cap _ ha;have es := word_cap _ he;have ds := word_cap _ hd;have cs := word_cap _ hc
  have ac := charge_cap _ ha;have ec := charge_cap _ he;have dc := charge_cap _ hd;have cc := charge_cap _ hc
  constructor
  · simp [packetWords,packetLenCap];omega
  · unfold packetTime packetCostCap;omega
structure ExpansionBound (p : Branch q) (z : ℕ) : Prop where
  roots : ∀ r∈[p.first,p.copy,p.middle,p.last],regSize r+1 ≤ z
  middle : ∀ i,regSize (continuation p.middle i)+1 ≤ z
  last : ∀ i,regSize (continuation p.last i)+1 ≤ z
  copy : ∀ i j,regSize (copyRegex p.copy p.middle p.last i j)+1 ≤ z
  power : 5^(statePairs p.middle p.last).length ≤ z
theorem job_pair_caps {z : ℕ} (p : Branch q) (ij : Position p.middle × Position p.last) (h : ExpansionBound p z) :
    (pairPackets p ij).length ≤ packetLenCap q z+packetLenCap q z ∧ pairPacketTime p ij ≤ pairCostCap q z := by
  let c := continuation p.middle ij.1
  let d := continuation p.last ij.2
  let e := copyRegex p.copy p.middle p.last ij.1 ij.2
  have cs : regSize c+1 ≤ z := h.middle _
  have ds : regSize d+1 ≤ z := h.last _
  have es : regSize e+1 ≤ z := h.copy _ _
  have as := h.roots p.first (by simp)
  have m := h.roots p.middle (by simp)
  have l := h.roots p.last (by simp)
  have mc := reg_limits _ m
  have dl := reg_limits _ l
  have mw := word_cap _ m
  have dw := word_cap _ l
  have pow := h.power
  have f := packet_caps 0 c.matchEpsilon.toNat as es ds cs
  have g := packet_caps 1 0 (a := reverseReg d) (e := reverseReg e) (d := reverseReg p.first) (c := reverseReg c)
    (by simpa only [reverse_size] using ds) (by simpa only [reverse_size] using es) (by simpa only [reverse_size] using as) (by simpa only [reverse_size] using cs)
  have edge : choiceTime p.middle p.last q ≤ choiceCap q z := by unfold choiceTime choiceCap syncTime bitLookupTime;gcongr
  have cost := Nat.mul_le_mul pow (Nat.add_le_add_right edge 240)
  rcases f with ⟨fl,fc⟩;rcases g with ⟨gl,gc⟩
  constructor
  · unfold pairPackets;dsimp only;rw [List.length_append];change (packetWords 0 c.matchEpsilon.toNat p.first e d c).length+(packetWords 1 0 (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c)).length ≤ _;omega
  · change 24*((positions p.middle).length+(positions p.last).length)+
      5^(statePairs p.middle p.last).length*(choiceTime p.middle p.last q+240)+120*regSize c+
      100*(regSize d+regSize e+regSize p.first+regSize c)+packetTime p.first e d c+
      packetTime (reverseReg d) (reverseReg e) (reverseReg p.first) (reverseReg c)+10*(packetWords 0 c.matchEpsilon.toNat p.first e d c).length+200 ≤ _
    unfold pairCostCap
    omega
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PlanParameterScale
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Functional Automata.ResidualMask
variable {q : ℕ}
theorem roots_small (p : Branch q) (r : Reg q) (h : r∈[p.first,p.copy,p.middle,p.last]) : regSize r ≤ p.size := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold Branch.size <;> omega
theorem small_suffix_parameters (s : ℕ) (r : Reg q) (pos : 1 ≤ s) (size : regSize r ≤ 4*s^2) :
    regSize r+1 ≤ expandBase q s ∧ maskCount r ≤ expandBase q s := by
  have one : 1 ≤ s^2 := Nat.one_le_pow _ _ pos
  have width := small_positions r
  have pk := scale_power (s := s) (a := 1) (k := 5) (b := 2) (by decide) (show (positions r).length ≤ 5*s^2 by omega)
  have e := envelope_piece (q := q) (s := s) 1 5 (by omega) (by decide)
  simp only [one_mul] at e pk
  have value : 2^(5*s^2)=growth s^5 := by unfold growth;rw [←pow_mul];congr 1;ring
  have enough := Nat.lt_two_pow_self (n := 5*s^2)
  rw [value] at enough
  exact ⟨by omega,pk.trans e⟩
theorem expansion_within (p : Branch q) : ExpansionBound p (expandBase q p.size) := by
  have pos := branch_size_pos p
  have mid := roots_small p p.middle (by simp)
  have last := roots_small p p.last (by simp)
  refine ⟨fun r hr => original_envelope r (roots_small _ _ hr),?_,?_,fun i j => (product_limits p i j).1,?_⟩
  · intro i
    exact (small_suffix_parameters _ _ pos (continuation_limits _ i pos mid).1).1
  · intro j
    exact (small_suffix_parameters _ _ pos (continuation_limits _ j pos last).1).1
  · exact (product_limits p (startPosition p.middle) (startPosition p.last)).2
structure JobDimensions (j : BranchJob q) (z : ℕ) : Prop where
  roots : ∀ r∈[j.first,j.copy,j.middle,j.last],regSize r+1 ≤ z
  gap : maskCount j.middle ≤ z
  suffix : maskCount j.last ≤ z
theorem dim_for_long_job (p : Branch q) (j : BranchJob q) (chosen : j∈branchJobs p) : JobDimensions j (expandBase q p.size) := by
  obtain ⟨⟨i,k⟩,_,ins⟩ := List.mem_flatMap.mp chosen
  let c := continuation p.middle i
  let d := continuation p.last k
  let e := copyRegex p.copy p.middle p.last i k
  have pos := branch_size_pos p
  have first := roots_small p p.first (by simp)
  have orig : regSize p.first ≤ 4*p.size^2 := by nlinarith [Nat.mul_le_mul_left p.size pos]
  have cs : regSize c ≤ 4*p.size^2 := (continuation_limits _ i pos (roots_small p p.middle (by simp))).1
  have ds : regSize d ≤ 4*p.size^2 := (continuation_limits _ k pos (roots_small p p.last (by simp))).1
  have bounds := expansion_within p
  have b₁ := bounds.roots p.first (by simp)
  have b₂ : regSize e+1 ≤ _ := bounds.copy i k
  have b₃ : regSize c+1 ≤ _ := bounds.middle i
  have b₄ : regSize d+1 ≤ _ := bounds.last k
  have reverse (r : Reg q) (small : regSize r ≤ 4*p.size^2) := (small_suffix_parameters _ (reverseReg r) pos (by simpa only [reverse_size] using small)).2
  change j∈[⟨false,c.matchEpsilon,p.first,e,c,d⟩,⟨true,false,reverseReg d,reverseReg e,reverseReg c,reverseReg p.first⟩] at ins
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ins
  rcases ins with rfl|rfl
  · exact ⟨fun r h => by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl <;> assumption,
    (small_suffix_parameters _ c pos cs).2,(small_suffix_parameters _ d pos ds).2⟩
  · refine ⟨?_,reverse c cs,reverse p.first orig⟩
    intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp only [reverse_size] <;> assumption
theorem scale_as_polynomial (q : ℕ) {s n d : ℕ} (ss : s ≤ 8*(n+1)^2) (gs : growth s ≤ (n+1)^d) :
    expandBase q s ≤ (2*q+20)*(n+1)^(2+16*d) := by
  unfold expandBase
  have sub : 2*q+s+12 ≤ (2*q+20)*(n+1)^2 := by
    have one : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_left (2*q+12) one
    nlinarith only [ss,this]
  have a := Nat.mul_le_mul sub (Nat.pow_le_pow_left gs 16)
  rw [←pow_mul,Nat.mul_assoc,←pow_add] at a
  simpa only [Nat.mul_comm d 16] using a
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MatchingJobTime
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory.Native Repetition Repetition.IndexRAM SizeMeasures
structure TimingSample (q : ℕ) (short : Bool) where
  j : BranchJob q
  n : ℕ
  z : ℕ
  widths : ∀ r∈[j.first,j.copy,j.middle,j.last],(positions r).length ≤ z
  middle : short=false → maskCount j.middle ≤ z
  last : short=false → maskCount j.last ≤ z
  smallText : short=true → n ≤ z
def sampleMeasures (q : ℕ) (b : Bool) : SizeMeasures (TimingSample q b) :=
  ⟨TimingSample.z,fun _ => 1,fun i => i.n+1,fun i => logFactor i.n,fun _ => by decide,fun _ => by omega,fun _ => by simp [logFactor]⟩
theorem log_le_factor {n m : ℕ} (le : m ≤ n+2) : m.log2 ≤ logFactor n := by
  have bound : m.log2 ≤ (n+2).log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) le
  unfold logFactor;omega
theorem double_log_factor (n : ℕ) : (2*n+1).log2 ≤ 2*logFactor n := by
  have bound : (2*n+1).log2 ≤ (2*(n+2)).log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (by omega : 2*n+1 ≤ 2*(n+2))
  have twice : (2*(n+2)).log2=(n+2).log2+1 := by
    exact Nat.log2_two_mul (by omega)
  unfold logFactor;omega
theorem Rate.raiseLog {I : Type} {G : SizeMeasures I} {f : I → ℕ} (h : G.Rate 0 1 1 f) : G.Rate 0 1 2 f := by
  obtain ⟨p,hp,b⟩ := h
  refine ⟨p,hp,fun i => (b i).trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold SizeMeasures.weight
  gcongr <;> first | exact G.levels_pos i | decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem job_time_rate (q : ℕ) (short : Bool) :
    (sampleMeasures q short).Rate 0 1 2 (fun i => kernelTime short i.j i.n) := by
  let G := sampleMeasures q short
  let c := G.constant
  have a : G.Rate 0 0 0 (fun i => (positions i.j.first).length) := G.sizeRate.smaller (fun i => i.widths _ (by simp))
  have b : G.Rate 0 0 0 (fun i => (positions i.j.copy).length) := G.sizeRate.smaller (fun i => i.widths _ (by simp))
  have e : G.Rate 0 0 0 (fun i => (positions i.j.middle).length) := G.sizeRate.smaller (fun i => i.widths _ (by simp))
  have d : G.Rate 0 0 0 (fun i => (positions i.j.last).length) := G.sizeRate.smaller (fun i => i.widths _ (by simp))
  have text : G.Rate 0 1 0 (fun i => i.n) := G.textRate.smaller (fun i => Nat.le_succ _)
  have lg : G.Rate 0 0 1 (fun i => i.n.log2) := G.levelsRate.smaller (fun _ => log_le_factor (by omega))
  have plus : G.Rate 0 0 1 (fun i => (i.n+1).log2) := G.levelsRate.smaller (fun _ => log_le_factor (by omega))
  have doubled : G.Rate 0 0 1 (fun i => (2*i.n+1).log2) := ((Rate.mul (c 2) (G.levelsRate))).smaller (fun i => double_log_factor i.n)
  have install {v : TimingSample q short → ℕ} (p : G.Rate 0 0 0 v) :
      G.Rate 0 1 1 (fun i => installationTime (v i) i.n) := by
    have sq := (Rate.mul (p) (p))
    have copy := (Rate.add (c 10) ((Rate.mul (c 16) (sq))))
    have update := (Rate.add ((Rate.add (((Rate.add ((Rate.mul (((Rate.add ((Rate.mul (c 28) (p))) (c 31)))) (sq))) (c 12)))) (copy))) (c 8))
    have row := (Rate.add (copy) (((Rate.add ((Rate.mul (((Rate.add ((Rate.add ((Rate.add (c 30) (update))) (copy))) (c 8)))) (text))) (c 6)))))
    have build := (Rate.add ((Rate.mul (((Rate.add ((Rate.add ((Rate.mul (c 2) (row))) (c 10))) (c 8)))) (((Rate.add (lg) (c 1)))))) (c 14))
    exact (Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.add (c 25) (((Rate.add ((Rate.mul (c 16) (p))) (c 8)))))) (((Rate.add ((Rate.mul (c 31) (((Rate.mul (text) (sq)))))) (c 14)))))) (c 2))) (((Rate.add ((Rate.mul (c 40) (sq))) (c 6)))))) (build))) (c 5))
  have query {v : TimingSample q short → ℕ} (p : G.Rate 0 0 0 v) : G.Rate 0 0 0 (fun i => queryTime (v i)) :=
    (Rate.add ((Rate.mul (((Rate.add ((Rate.mul (c 28) (p))) (c 100)))) (((Rate.add ((Rate.mul (p) (p))) (c 1)))))) (c 70))
  have ff := (Rate.add ((Rate.add ((Rate.add ((Rate.add (query a) ((Rate.mul (c 21) (a))))) (query b))) ((Rate.mul (c 21) (b))))) (c 54))
  have ix := (Rate.add ((Rate.add (install a) (install b))) (install d))
  have orient := (Rate.add ((Rate.mul (c 24) (text))) (c 16))
  by_cases sh : short=true
  · have small : G.Rate 0 0 0 (fun i => i.n) := G.sizeRate.smaller (fun i => i.smallText sh)
    have tail := (Rate.add ((Rate.add ((Rate.add ((Rate.add (query e) ((Rate.mul (c 21) (e))))) (query d))) ((Rate.mul (c 21) (d))))) (c 54))
    have term := (Rate.add ((Rate.add ((Rate.add (ff) (tail))) (c 4))) (c 105))
    have one := (Rate.add ((Rate.mul (((Rate.add (term) (c 12)))) (((Rate.add (small) (c 1)))))) (c 8))
    have two := (Rate.add ((Rate.mul (((Rate.add (one) (c 12)))) (((Rate.add (small) (c 1)))))) (c 8))
    have scan := (Rate.add ((Rate.mul (((Rate.add (two) (c 12)))) (((Rate.add (text) (c 1)))))) (c 8))
    have total := (Rate.add (c (ScalarAssignments.cost packetSlots)) (((Rate.add ((Rate.add ((Rate.add (orient) (((Rate.add ((Rate.add (ix) (install e))) (c 8)))))) (scan))) (c 2)))))
    apply Rate.raiseLog
    apply total.smaller
    intro i
    simp only [kernelTime,sh,if_true,runShortTime,shortPrepareTime,installJobTime,shortJob,BranchJob.branch,shortScanTime,secondTime,lengthTime,shortTime,termsTime,SubstringIndex.ContextQueries.Native.frontTime]
    first | exact le_rfl | apply le_of_eq;ring
  · have hl : short=false := by cases short <;> simp_all
    have mc : G.Rate 0 0 0 (fun i => maskCount i.j.middle) := G.sizeRate.smaller (fun i => i.middle hl)
    have md : G.Rate 0 0 0 (fun i => maskCount i.j.last) := G.sizeRate.smaller (fun i => i.last hl)
    have table {f m : TimingSample q short → ℕ} (p : G.Rate 0 0 0 f) (masks : G.Rate 0 0 0 m) :=
      (Rate.add ((Rate.add ((Rate.mul (((Rate.add (((Rate.add ((Rate.add ((Rate.mul (c 16) (((Rate.mul (p) (p)))))) ((Rate.mul (((Rate.add ((Rate.mul (c 21) (p))) (c 54)))) (p))))) (c 54)))) (c 11)))) (((Rate.mul (c q) (masks)))))) ((Rate.mul (c 36) (p))))) (c 66))
    have gap := (Rate.add ((Rate.add ((Rate.add (c 2) (table e mc))) (c 4))) (((Rate.add ((Rate.add ((Rate.mul (((Rate.add ((Rate.mul (c 138) (mc))) (c 118)))) (text))) ((Rate.mul (c 57) (mc))))) (c 50)))))
    have hist := (Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.mul (((Rate.add ((Rate.add ((Rate.mul (c 29) (((Rate.add ((Rate.add ((Rate.mul (md) (md))) (md))) (c 1)))))) ((Rate.mul (c 77) (md))))) (c 68)))) (text))) ((Rate.mul (c 27) (md))))) (c 22))) (((Rate.add ((Rate.mul (c 27) (text))) (c 11)))))) (((Rate.add ((Rate.mul (c 38) (((Rate.add (text) (c 1)))))) (c 20)))))) (((Rate.add ((Rate.mul (c 14) (text))) (c 9)))))) (c 13))
    have idx := (Rate.add ((Rate.add ((Rate.mul (c 60) (((Rate.add (text) (c 1)))))) (c 30))) ((Rate.mul ((Rate.mul (c 700) (((Rate.add ((Rate.add (c q) (text))) (c 2)))))) (((Rate.add (lg) (c 2)))))))
    have dbl := (Rate.add ((Rate.mul (c 2) (text))) (c 1))
    have colour := (Rate.add ((Rate.add (c 13) (((Rate.add ((Rate.mul (c 12) (dbl))) (c 6)))))) (((Rate.add ((Rate.add ((Rate.mul (c 60) (((Rate.add (dbl) (c 1)))))) (c 30))) ((Rate.mul ((Rate.mul (c 700) (((Rate.add ((Rate.add ((Rate.add (md) (c q))) (dbl))) (c 2)))))) (((Rate.add (doubled) (c 2))))))))))
    have box := (Rate.add ((Rate.add (c 46) (((Rate.add ((Rate.mul (c 42) (((Rate.add ((Rate.mul (c 2) (text))) (c 2)))))) (c 6)))))) (((Rate.add ((Rate.mul (((Rate.add ((Rate.mul (c 130) (((Rate.add ((Rate.mul (c 2) (text))) (c 3)))))) (c 68)))) (((Rate.add (plus) (c 1)))))) (c 6)))))
    have setup := (Rate.add ((Rate.add ((Rate.add (orient) (((Rate.add ((Rate.add ((Rate.mul (c 12) (text))) (c 10))) (idx)))))) (ix))) (((Rate.add ((Rate.add (gap) (((Rate.add ((Rate.add (c 2) (table d md))) (hist)))))) (((Rate.add ((Rate.add (colour) (box))) (c 4))))))))
    have seg := (Rate.add ((Rate.add (query d) ((Rate.mul (((Rate.add ((Rate.mul (c 21) (d))) (c 54)))) (d))))) (c 38))
    have cmp := (Rate.add ((Rate.add ((Rate.add ((Rate.add (c 69) (c 23))) (seg))) (c 55))) (c 155))
    have bound := (Rate.add ((Rate.mul (((Rate.add ((Rate.add (cmp) (c 40))) (c 22)))) (((Rate.add ((Rate.add (plus) (c 1))) (c 1)))))) (c 10))
    have mask := (Rate.add ((Rate.add (seg) (((Rate.add ((Rate.add ((Rate.mul (c 2) (bound))) ((Rate.mul (c 136) (((Rate.add (plus) (c 1)))))))) (c 90)))))) (c 19))
    have regex := (Rate.add ((Rate.mul (((Rate.add ((Rate.add ((Rate.mul (((Rate.add (mask) (c 12)))) (md))) (c 8))) (c 20)))) (mc))) (c 8))
    have cut := (Rate.add ((Rate.add ((Rate.mul (((Rate.add ((Rate.add ((Rate.add ((Rate.add (ff) (regex))) (c 4))) (c 31))) (c 17)))) (((Rate.mul (((Rate.add (text) (c 1)))) (plus)))))) ((Rate.mul (c 46) (text))))) (c 8))
    have N := (Rate.add (a) (((Rate.add ((Rate.mul (c (1+1)) (b))) (d)))))
    have K := (Rate.add (a) (((Rate.add (b) (d)))))
    have advance := (Rate.add ((Rate.add ((Rate.mul (c 23) (N))) ((Rate.mul (c 22) (((Rate.mul (N) (K)))))))) (c 26))
    have graph := (Rate.add ((Rate.add ((Rate.mul (c 242) (N))) ((Rate.mul (c 443) (((Rate.mul (N) (K)))))))) (c 30))
    have fetch := (Rate.add ((Rate.add ((Rate.add ((Rate.mul (c 2) (query a))) (query b))) ((Rate.mul (c 2) (query d))))) (c 60))
    have eval := (Rate.add ((Rate.add ((Rate.add ((Rate.add (fetch) (((Rate.add ((Rate.mul (((Rate.add ((Rate.mul (c 21) (d))) (c 19)))) (d))) (c 8)))))) (c 28))) (graph))) (((Rate.add ((Rate.add ((Rate.mul (advance) (c 0))) ((Rate.mul (c 16) (N))))) (c 14)))))
    have records := (Rate.add ((Rate.mul (((Rate.add ((Rate.add (c 32) (eval))) (advance)))) (((Rate.mul ((Rate.mul (c 4) (((Rate.add (text) (c 1)))))) (((Rate.add (lg) (c 1))))))))) (c 6))
    have empty := (Rate.add ((Rate.mul (((Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.add (query a) ((Rate.mul (c 21) (a))))) (query d))) ((Rate.mul (c 21) (d))))) (c 54))) (c 12)))) (((Rate.add (text) (c 1)))))) (c 19))
    have total := (Rate.add (c (ScalarAssignments.cost packetSlots)) (((Rate.add ((Rate.add (setup) (((Rate.add ((Rate.add (cut) (((Rate.add (empty) (records)))))) (c 10)))))) (c 4)))))
    apply total.smaller
    intro i
    simp only [kernelTime,hl,Bool.false_eq_true,if_false,longJobTime,longSetupTime,jobDecisionTime,cutScanTime,workPerCandidate,itemTime,preparedTime,SubstringIndex.ContextQueries.Native.frontTime,
      regexTime,suffixTime,maskTime,segmentTime,hitTime,boundTime,primaryTime,compareTime,adjacentTime,emptyTime,splitTime,testTime,evaluateTime,queryCost,networkTime,recordLimit,
      stateCount,candidateCount,installJobTime,prepareQueryTime,prepareGapTime,maskTableTime,parentTime,prepareHistoryTime,historyTime,alphabetRange,decoratedTime,indexCost,
      rectangleIndexTime,queryRounds,queryHeight,maskCount]
    first | exact le_rfl | apply le_of_eq;ring
end BackreferenceMatching.SubstringIndex.ContextQueries.Native

end

-- BackreferenceMatching.MatchingSourceScale
section
namespace BackreferenceMatching.MatchingSource
open SubstringIndex.ContextQueries.Native Functional
variable {q : ℕ}
def argEnvelope (q n : ℕ) := (2*q+20)*(n+1)^1026
theorem envelope_mono (q : ℕ) {m n : ℕ} (h : m ≤ n) : argEnvelope q m ≤ argEnvelope q n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 1026)
theorem envelope_polynomial (q : ℕ) : PolynomialBound (argEnvelope q) :=
  (PolynomialBound.constant _).mul ((PolynomialBound.variable.add (PolynomialBound.constant 1)).pow 1026)
theorem branch_in_argument (x : MatchingSource q) (short : Bool) (p : Branch q) (mem : p∈x.branches) :
    p.size ≤ 8*((x.argument short).length+1)^2 :=
  (branch_bound x p mem).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.le_succ_of_le (argument_bounds x short).1) 2))
theorem small_envelope (q n : ℕ) : 8*(n+1)^2+1 ≤ argEnvelope q n := by
  have one : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have le := Nat.pow_le_pow_right (show 0 < n+1 by omega) (by decide : 2 ≤ 1026)
  have bound := Nat.mul_le_mul (by omega : 9 ≤ 2*q+20) le
  change 8*(n+1)^2+1 ≤ (2*q+20)*(n+1)^1026
  omega
theorem original_in_argument (x : MatchingSource q) (short : Bool) (p : Branch q) (mem : p∈x.branches)
    (r : Reg q) (hr : r∈[p.first,p.copy,p.middle,p.last]) : regSize r+1 ≤ argEnvelope q (x.argument short).length :=
  (Nat.add_le_add_right ((roots_small p r hr).trans (branch_in_argument x short p mem)) 1).trans (small_envelope ..)
theorem expansion_in_argument (x : MatchingSource q) (p : Branch q) (mem : p∈x.branches) :
    expandBase q p.size ≤ argEnvelope q (x.argument false).length := by
  have bound := scale_as_polynomial q (n := (x.argument false).length) (d := 64) (branch_in_argument x false p mem) (growth_in_argument x p mem)
  exact bound
theorem source_exponent (x : MatchingSource q) : 1 ≤ x.nodes ∧ x.nodes ≤ x.exponent := by
  have positive := nodes_pos x
  obtain ⟨lo,hi⟩ : 1 ≤ x.nodes^2 ∧ x.nodes ≤ x.nodes^2 :=
    ⟨Nat.one_le_pow _ _ positive,by simpa using Nat.pow_le_pow_right positive (by decide : 1 ≤ 2)⟩
  refine ⟨positive,?_⟩
  rw [exponent_eq]
  split
  · exact hi.trans (Nat.pow_le_pow_right positive (by decide : 2 ≤ 4))
  · exact hi
theorem syntax_to_power (x : MatchingSource q) : x.syntaxCode.length ≤ 2*(2^x.exponent) :=
  (syntax_sizes x).2.trans (Nat.mul_le_mul_left 2 ((source_exponent x).2.trans (Nat.lt_two_pow_self.le)))
theorem envelope_for_job (x : MatchingSource q) (j : BranchJob q) (mem : j∈x.plan false) :
    JobDimensions j (argEnvelope q (x.argument false).length) := by
  obtain ⟨p,inSource,inBranch⟩ := List.mem_flatMap.mp mem
  have dim := dim_for_long_job p j inBranch
  have bound := expansion_in_argument x p inSource
  exact ⟨fun r h => (dim.roots r h).trans bound,dim.gap.trans bound,dim.suffix.trans bound⟩
theorem short_job_in_source (x : MatchingSource q) (j : BranchJob q) (mem : j∈x.plan true) :
    ∃ p∈x.branches,j=plainJob p := by
  obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp mem
  exact ⟨p,hp,List.mem_singleton.mp inside⟩
end BackreferenceMatching.MatchingSource
end

-- BackreferenceMatching.MatchingPlanTime
section
namespace BackreferenceMatching.MatchingSource
open SubstringIndex.ContextQueries.Native SubstringIndex.RadixMachine Functional Automata.ResidualMask SizeMeasures
variable {q : ℕ}
structure Instance (q : ℕ) where
  source : MatchingSource q
  w : Word q
namespace Instance
def short (i : Instance q) := i.source.shortMode i.w.length
def argument (i : Instance q) := i.source.argument i.short
def power (i : Instance q) := 2^i.source.exponent
def scale (i : Instance q) := argEnvelope q i.argument.length+i.power
def jobs (i : Instance q) := i.source.plan i.short
def measures (q : ℕ) : SizeMeasures (Instance q) :=
  ⟨power,fun _ => 1,fun i => i.w.length+1,fun i => logFactor i.w.length,fun _ => by decide,fun _ => by omega,fun _ => by simp [logFactor]⟩
theorem arg_size (i : Instance q) : i.argument.length ≤ 3*i.power := by
  have bound := (selected_argument i.source i.w.length).2
  have head := syntax_to_power i.source
  change (i.source.argument (i.source.shortMode i.w.length)).length ≤ 3*2^i.source.exponent;omega
theorem sample (i : Instance q) (j : BranchJob q) (mem : j∈i.jobs) :
    ∃ p : TimingSample q i.short,p.j=j ∧ p.n=i.w.length ∧ p.z=i.scale := by
  have env : argEnvelope q i.argument.length ≤ i.scale := Nat.le_add_right ..
  by_cases sh : i.short=true
  · have inside : j∈i.source.plan true := by simpa only [jobs,sh] using mem
    obtain ⟨p,hp,eq⟩ := short_job_in_source i.source j inside
    have width (r : Reg q) (hr : r∈[j.first,j.copy,j.middle,j.last]) : (positions r).length ≤ i.scale := by
      rw [eq] at hr
      have b := original_in_argument i.source true p hp r hr
      have same : i.argument=i.source.argument true := by simp [argument,sh]
      rw [same] at env
      exact ((reg_limits _ b).2).trans env
    have small : i.w.length ≤ i.power := by
      have cut : decide (i.w.length+2 ≤ 2^i.source.exponent)=true := sh
      change i.w.length ≤ 2^i.source.exponent
      have le := of_decide_eq_true cut;omega
    exact ⟨⟨j,i.w.length,i.scale,width,by simp [sh],by simp [sh],fun _ => small.trans (Nat.le_add_left ..)⟩,rfl,rfl,rfl⟩
  · have hl : i.short=false := by cases b : i.short <;> simp_all
    have inside : j∈i.source.plan false := by simpa only [jobs,hl] using mem
    have bound := envelope_for_job i.source j inside
    have same : i.argument=i.source.argument false := by simp [argument,hl]
    rw [same] at env
    exact ⟨⟨j,i.w.length,i.scale,fun r hr => ((reg_limits _ (bound.roots _ hr)).2).trans env,
      fun _ => bound.gap.trans env,fun _ => bound.suffix.trans env,by simp [hl]⟩,rfl,rfl,rfl⟩
theorem uniform_job_time (q : ℕ) : ∃ C d,∀ (i : Instance q) (j : BranchJob q),j∈i.jobs →
    kernelTime i.short j i.w.length ≤ C*(i.scale+1)^d*(i.w.length+1)*logFactor i.w.length^2 := by
  obtain ⟨a,h,short⟩ := (job_time_rate q true).coefficients
  obtain ⟨b,k,long⟩ := (job_time_rate q false).coefficients
  have all (mode : Bool) (s : TimingSample q mode) : kernelTime mode s.j s.n ≤ (a+b)*(s.z+1)^(h+k)*(s.n+1)*logFactor s.n^2 := by
    have combine {c e : ℕ} (cost : kernelTime mode s.j s.n ≤ c*(s.z+1)^e*(s.n+1)*logFactor s.n^2) (coef : c ≤ a+b) (pow : e ≤ h+k) :
        kernelTime mode s.j s.n ≤ (a+b)*(s.z+1)^(h+k)*(s.n+1)*logFactor s.n^2 :=
      cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul coef (Nat.pow_le_pow_right (by omega) pow))))
    cases mode
    · exact combine (by simpa [SizeMeasures.weight,sampleMeasures,Nat.mul_assoc] using long s) (by omega) (by omega)
    · exact combine (by simpa [SizeMeasures.weight,sampleMeasures,Nat.mul_assoc] using short s) (by omega) (by omega)
  refine ⟨a+b,h+k,?_⟩
  intro i j mem
  obtain ⟨s,eq,n,z⟩ := sample i j mem
  simpa only [eq,n,z] using all i.short s
theorem job_count (js : List (BranchJob q)) : js.length ≤ (js.flatMap BranchJob.words).length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have pos : 0 < j.words.length := by simp [BranchJob.words,packetWords]
    simp only [List.length_cons,List.flatMap_cons,List.length_append];omega
theorem loop_sum {f : BranchJob q → ℕ} (js : List (BranchJob q)) (K : ℕ) (bound : ∀ j∈js,f j ≤ K) :
    packetLoopCost f js ≤ (K+10)*js.length+4 := by
  induction js with
  | nil => simp [packetLoopCost]
  | cons j js ih =>
    have jle := bound j (by simp)
    have sub := ih (fun a ha => bound _ (by simp [ha]))
    simp only [packetLoopCost,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at sub ⊢
    omega
theorem plan_rate (q A h : ℕ) (contract : JobContract q A h) :
    (measures q).Rate 0 1 2 (fun i => packetLoopCost (fun j => kernelTime i.short j i.w.length) i.jobs) := by
  let G := measures q
  let c := G.constant
  have arg : G.Rate 0 0 0 (fun i => i.argument.length) := ((Rate.mul (c 3) (G.sizeRate))).smaller arg_size
  have point : G.Rate 0 0 0 scale := (Rate.add ((Rate.mul (c (2*q+20)) (((Rate.add (arg) (c 1))).scalarPow 1026))) (G.sizeRate))
  have count : G.Rate 0 0 0 (fun i => i.jobs.length) := ((Rate.mul (c A) (((Rate.add (arg) (c 1))).scalarPow h))).smaller (fun i =>
    (job_count i.jobs).trans (contract.2 i.source i.short).1)
  obtain ⟨C,k,item⟩ := uniform_job_time q
  have K := (Rate.mul ((Rate.mul ((Rate.mul (c C) (((Rate.add (point) (c 1))).scalarPow k))) (G.textRate))) (((Rate.mul (G.levelsRate) (G.levelsRate)))))
  apply ((Rate.add ((Rate.mul (((Rate.add (K) (c 10)))) (count))) (c 4))).smaller
  intro i
  exact loop_sum i.jobs _ (fun j hj => by simpa only [G,measures,pow_two] using item i j hj)
end Instance
end BackreferenceMatching.MatchingSource

end

-- BackreferenceMatching.ParameterPadding
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
def padWords := tabulate "argWords" (.add (.var "argCount") (.var "index")) (.lit 0)
def appendPadding := Com.seq (.assign "length" (.var "padding")) (.seq padWords
  (.assign "argCount" (.add (.var "argCount") (.var "padding"))))
theorem append_padding_native {B m : ℕ} (xs : List ℕ) (s : Env) (ptr : s.vars "argCount"=xs.length) (len : s.vars "padding"=m)
    (input : Window s "argWords" xs.length (fun i => xs[i.val])) (fit : xs.length+m < B) (room : xs.length+m ≤ (s.arrs "argWords").length) :
    let padded := xs++List.replicate m 0
    ∃ t,Lax808846Proofs.Reasoning.Run B appendPadding s t (13*m+12) ∧ t.vars "argCount"=padded.length ∧
      Window t "argWords" padded.length (fun i => padded[i.val]) := by
  intro padded
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar len (show m < B by omega))
  let a := s.setVar "length" m
  have loc : a.vars "argCount"=xs.length := by simpa [a] using ptr
  let addr (i : Fin m) := xs.length+i.val
  have fits (i : Fin m) : addr i < B := by dsimp [addr];omega
  have address := ReadAt.bin (dst := "argWords") .add (ReadAt.scalar "argCount" xs.length (by decide) loc (by omega : xs.length < B))
    (ReadAt.index (show m < B by omega)) fits
  obtain ⟨v,write,cells,other⟩ := tabulate_native (B := B) "argWords" (.add (.var "argCount") (.var "index")) (.lit 0) a addr (fun _ => 0)
    (by simp [a]) (by omega) (fun i => (show addr i < xs.length+m by dsimp [addr];omega).trans_le room)
    (fun i j eq => Fin.ext (Nat.add_left_cancel eq))
    (fun i u ix same => ⟨address i u ix same,evalB_lit (by omega)⟩)
  have before := init.seq write
  have inc := Lax808846Proofs.Reasoning.Run.assign (x := "argCount") (evalB_bin (op := .add)
    (read_scalar ((write.frame_var _ (by decide)).trans loc) (show xs.length < B by omega))
    (read_scalar ((before.frame_var _ (by decide)).trans len) (show m < B by omega)) fit)
  let t := v.setVar "argCount" (xs.length+m)
  have total : padded.length=xs.length+m := by simp [padded]
  have cap : padded.length ≤ (t.arrs "argWords").length := by change padded.length ≤ (v.arrs "argWords").length;rw [total,array_length before];exact room
  refine ⟨t,(init.seq (write.seq inc)).mono (by change 2+((9+3+1)*m+6+4) ≤ _;omega),by simp [t,total],cap,?_⟩
  intro i
  change (v.arrs "argWords")[i.val]?=some padded[i.val]
  by_cases old : i.val < xs.length
  · rw [other _ (fun j eq => by change xs.length+j.val=i.val at eq;omega)]
    simpa [a,padded,List.getElem_append_left old] using input.get ⟨i.val,old⟩
  · have small : i.val < xs.length+m := i.isLt.trans_eq total
    let j : Fin m := ⟨i.val-xs.length,by omega⟩
    have pos : addr j=i.val := by dsimp [addr,j];omega
    have zero := cells j
    rw [pos] at zero
    have value : padded[i.val]=0 := by simp [padded,List.getElem_append_right (Nat.le_of_not_gt old)]
    exact zero.trans (congrArg some value.symm)
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.MatchingInputStage
section
namespace BackreferenceMatching.MatchingSource
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open SubstringIndex.ContextQueries.Native Functional RegexInput Repetition.IndexRAM
variable {q : ℕ}
def readAndSelect (expr : Bool) := Com.seq (sourceReader expr) (.seq snapshotText (prepareSwitch expr))
def readTime (x : MatchingSource q) (w : Word q) := 100*((x.input w).length+1)+(40*w.length+20)+(18*x.exponent+20)
structure InputState (s : Env) (x : MatchingSource q) (w : Word q) : Prop where
  source : TextSource s w
  count : s.vars "argCount"=x.syntaxCode.length
  packed : Window s "argWords" x.syntaxCode.length (fun i => x.syntaxCode[i.val])
  limit : s.vars "padLimit"=w.length+2
  padding : s.vars "padding"=min (2^x.exponent) (w.length+2)
theorem read_and_select {B : ℕ} (x : MatchingSource q) (w : Word q) (s : Env) (input : s.inp=x.input w)
    (length : s.vars "inputLength"=s.inp.length) (fit : (x.input w).length+q+5762 < B)
    (ef : x.exponent < B) (wide : 2*(w.length+2) < B) (room : ∀ k,(x.input w).length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (readAndSelect x.isExpr) s t (x.readTime w) ∧ InputState t x w := by
  have size := input_length x w
  have nodes := (syntax_sizes x).1
  obtain ⟨u,read,number,parts,_⟩ := read_source x w s input length (input ▸ fit) (input ▸ room)
  obtain ⟨v,save,snap⟩ := snapshot_text_native (B := B) w u parts.length parts.chars (by omega) (by omega)
    (fun k => by rw [array_length read];exact (by omega : w.length ≤ (x.input w).length).trans (room k))
  obtain ⟨t,power,limit,padding⟩ := switch_native (B := B) x.isExpr v ((save.frame_var _ (by decide)).trans number)
    snap.length (by omega) ef wide
  have endStep := save.seq power
  have keep := snap.frame power (by cases b : x.isExpr <;> decide)
  refine ⟨t,(read.seq endStep).mono (by unfold readTime exponent;rw [input];omega),keep,
    (endStep.frame_var _ (by cases b : x.isExpr <;> decide)).trans parts.count,parts.packed.copy
      (endStep.frame_arr _ (by cases b : x.isExpr <;> decide)),limit,padding⟩
def cleanPrivate (c : Com) := (c.wvars++c.warrs).all (fun x => decide (x.toList.head?≠some 'V'))
theorem fresh_after {B K extent : ℕ} {s t : Env} {c : Com} (raw : FreshPrivate s extent)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (clean : cleanPrivate c=true) : FreshPrivate t extent := by
  have outside (x : String) := isolated_names (c.wvars++c.warrs) clean x
  refine ⟨fun x => (run.frame_var _ (fun mem => outside x (List.mem_append_left _ mem))).trans (raw.scalars x),
    fun x => by rw [array_length run];exact raw.space x,?_⟩
  intro x i hi
  rw [run.frame_arr _ (fun mem => outside x (List.mem_append_right _ mem))]
  exact raw.zero x i hi
theorem fresh_start (cap extent : ℕ) (xs : List ℕ) (space : extent ≤ cap) : FreshPrivate (physicalStart cap xs) extent := by
  refine ⟨fun x => ?_,fun _ => by simpa [physicalStart,initEnv,Env.setVar] using space,?_⟩
  · simp [physicalStart,initEnv,Env.setVar,Buffered.private_ne _ "inputLength" (by decide)]
  · intro x i hi
    change (List.replicate cap 0)[i]?=some 0
    simp [List.getElem?_eq_getElem (by simpa using hi.trans_le space : i < (List.replicate cap 0).length)]
end BackreferenceMatching.MatchingSource
end

-- BackreferenceMatching.MatchingProgram
section
namespace BackreferenceMatching.MatchingSource
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open SubstringIndex.ContextQueries.Native Functional RegexInput Repetition.IndexRAM
variable {q : ℕ}
def longCase (q : ℕ) (expr : Bool) (A h : ℕ) := Com.seq appendPadding (modeBody q expr false A h)
def dispatch (q : ℕ) (expr : Bool) (A h : ℕ) := Com.ite (.lt (.var "padding") (.var "padLimit")) (longCase q expr A h) (modeBody q expr true A h)
def matchingCode (q : ℕ) (expr : Bool) (A h : ℕ) := Com.seq (readAndSelect expr) (dispatch q expr A h)
def matchingTime (x : MatchingSource q) (w : Word q) (A h : ℕ) :=
  x.readTime w+4+(13*(2^x.exponent)+12)+x.modeTime (x.shortMode w.length) A h w.length
structure ProgramLimits (x : MatchingSource q) (w : Word q) (A h cap : ℕ) : Prop where
  input : (x.input w).length+q+5762 < cap+1
  inputSpace : (x.input w).length ≤ cap
  scale : x.exponent < cap+1
  doubled : 2*(w.length+2) < cap+1
  mode : ModeLimits x (x.shortMode w.length) w A h (cap+1) cap
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5500000 in
theorem matching_native {A h cap : ℕ} (x : MatchingSource q) (w : Word q) (contract : JobContract q A h) (bounds : ProgramLimits x w A h cap) :
    let s := physicalStart cap (x.input w)
    let sh := x.shortMode w.length
    let bit := (x.plan sh).any (fun j => plannedBit sh j w)
    ∃ t,Lax808846Proofs.Reasoning.Run (cap+1) (matchingCode q x.isExpr A h) s t (x.matchingTime w A h) ∧ t.out=[bit.toNat] := by
  intro s sh bit
  let B := cap+1
  have blank (k : String) : (s.arrs k).length=cap := by simp [s,physicalStart,initEnv,Env.setVar]
  obtain ⟨u,read,data⟩ := read_and_select (B := B) x w s rfl (by simp [s,physicalStart,initEnv]) bounds.input bounds.scale bounds.doubled
    (fun k => (blank k) ▸ bounds.inputSpace)
  have room (k : String) : cap ≤ (u.arrs k).length := by rw [array_length read,blank]
  have clean : cleanPrivate (readAndSelect x.isExpr)=true := by cases x.isExpr <;> decide
  have fresh : FreshPrivate u (x.jobExtent sh A h) := fresh_after (fresh_start cap _ _ bounds.mode.extent) read clean
  have empty : u.out=[] := quiet_out read (by cases x.isExpr <;> decide)
  have nf := bounds.doubled
  have small : min (2^x.exponent) (w.length+2) < B := (Nat.min_le_right ..).trans_lt (by omega)
  have cond := evalB_condLt (read_scalar data.padding small) (read_scalar data.limit (by omega : w.length+2 < B))
  by_cases long : 2^x.exponent < w.length+2
  · have sel : sh=false := by simp [sh,shortMode,show ¬w.length+2 ≤ 2^x.exponent by omega]
    have result := data.padding.trans (Nat.min_eq_left long.le)
    have lim : ModeLimits x false w A h B cap := sel ▸ bounds.mode
    have size : x.syntaxCode.length+2^x.exponent ≤ cap := by simpa [argument] using lim.arg
    obtain ⟨z,pad,num,words⟩ := append_padding_native (B := B) x.syntaxCode u data.count result data.packed (size.trans_lt (Nat.lt_succ_self cap))
      (size.trans (room _))
    have newFresh := fresh_after (sel ▸ fresh : FreshPrivate u (x.jobExtent false A h)) pad (by decide)
    obtain ⟨t,run,answer⟩ := mode_native x false w z contract lim (data.source.frame pad (by decide))
      (fun k => by rw [array_length pad];exact room k) newFresh num words
    have test : (Cond.lt (.var "padding") (.var "padLimit")).evalB B u=some true := cond.trans (by simp [Nat.min_eq_left long.le,long])
    have branch := Lax808846Proofs.Reasoning.Run.ite_true (d := modeBody q x.isExpr true A h) test (pad.seq run)
    have silent := (quiet_out pad (by decide)).trans empty
    refine ⟨t,(read.seq branch).mono ?_,?_⟩
    · change _+(4+(13*2^x.exponent+12+_)) ≤ _
      change _ ≤ x.readTime w+4+(13*2^x.exponent+12)+x.modeTime sh A h w.length
      rw [sel];omega
    · simpa only [bit,sel,silent,List.nil_append] using answer
  · have sel : sh=true := by simp [sh,shortMode,show w.length+2 ≤ 2^x.exponent by omega]
    have lim : ModeLimits x true w A h B cap := sel ▸ bounds.mode
    have arg : x.argument true=x.syntaxCode := by simp [argument]
    have fresh' : FreshPrivate u (x.jobExtent true A h) := sel ▸ fresh
    have transport {ys zs : List ℕ} (eq : ys=zs) (buf : Window u "argWords" ys.length (fun i => ys[i.val])) :
        Window u "argWords" zs.length (fun i => zs[i.val]) := by subst zs;exact buf
    obtain ⟨t,go,answer⟩ := mode_native x true w u contract lim data.source room fresh' (by rw [arg];exact data.count) (transport arg.symm data.packed)
    have test : (Cond.lt (.var "padding") (.var "padLimit")).evalB B u=some false := cond.trans (by simp [Nat.min_eq_right (by omega : w.length+2 ≤ 2^x.exponent)])
    have branch := Lax808846Proofs.Reasoning.Run.ite_false (c := longCase q x.isExpr A h) test go
    refine ⟨t,(read.seq branch).mono ?_,?_⟩
    · change _+(4+_) ≤ x.readTime w+4+(13*2^x.exponent+12)+x.modeTime sh A h w.length
      rw [sel];omega
    · simpa only [bit,sel,empty,List.nil_append] using answer
end BackreferenceMatching.MatchingSource
end

-- BackreferenceMatching.PolynomialArena
section
namespace BackreferenceMatching.ArrayRAM
/-- A fixed-depth bound for address arithmetic over bounded indices. -/
def arenaLimit (u : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 => (arenaLimit u k+1)^2
theorem arena_step (u k : ℕ) : arenaLimit u k ≤ arenaLimit u (k+1) := by
  change arenaLimit u k ≤ (arenaLimit u k+1)^2
  nlinarith [Nat.zero_le ((arenaLimit u k)^2)]
theorem arena_atom {u x : ℕ} (k : ℕ) (h : x ≤ u) : x ≤ arenaLimit u k := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.trans (arena_step u k)
theorem arena_add {u k a b : ℕ} (aFit : a ≤ arenaLimit u k) (bFit : b ≤ arenaLimit u k) :
    a+b ≤ arenaLimit u (k+1) := by
  change a+b ≤ (arenaLimit u k+1)^2
  nlinarith [Nat.zero_le ((arenaLimit u k)^2)]
theorem arena_mul {u k a b : ℕ} (aFit : a ≤ arenaLimit u k) (bFit : b ≤ arenaLimit u k) :
    a*b ≤ arenaLimit u (k+1) := by
  change a*b ≤ (arenaLimit u k+1)^2
  exact (Nat.mul_le_mul aFit bFit).trans (by rw [pow_two];gcongr <;> omega)
theorem arena_polynomial {f : ℕ → ℕ} (h : PolynomialBound f) (k : ℕ) :
    PolynomialBound (fun n => arenaLimit (f n) k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (ih.add (PolynomialBound.constant 1)).pow 2
structure Arena (u cap B : ℕ) : Prop where
  constants : 4 ≤ u
  room : arenaLimit u 12 ≤ cap
  address : cap < B
theorem Arena.cell {u cap B x : ℕ} (h : Arena u cap B) (b : x ≤ arenaLimit u 12) : x ≤ cap := b.trans h.room
theorem Arena.word {u cap B x : ℕ} (h : Arena u cap B) (b : x ≤ arenaLimit u 12) : x < B := (h.cell b).trans_lt h.address
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.JobArenaBounds
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open BackreferenceMatching.ArrayRAM Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native
open BackreferenceMatching.SubstringIndex.RadixMachine Repetition Repetition.IndexRAM LayerGap.Native Functional
variable {q u B cap : ℕ}
structure RowBounds (u n : ℕ) : Prop where
  text : n ≤ u
  log : n.log2 ≤ u
  jump : 2^(n.log2+1) ≤ u
theorem row_bounds {u n : ℕ} (width : 2*(n+1) ≤ u) : RowBounds u n :=
  ⟨by omega,(Nat.log2_le_self n).trans (by omega),(log_capacity_le n).trans width⟩
theorem arena_index {a n : ℕ} (h : Arena u cap B) (alphabet : a ≤ u) (r : RowBounds u n) :
    IndexLimits B a n ∧ indexSpace a n ≤ cap ∧ GridLimits B cap a n := by
  obtain ⟨len,log,jump⟩ := r
  have four := h.constants
  unfold indexSpace
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
theorem arena_table {v n : ℕ} (h : Arena u cap B) (width : v ≤ u) (r : RowBounds u n) :
    TableLimits B n v ∧ patternCapacity n v ≤ cap ∧ v*v ≤ cap := by
  obtain ⟨len,log,jump⟩ := r
  have four := h.constants
  unfold patternCapacity
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try unfold logCapacity
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
theorem arena_front {n : ℕ} (x y z : Reg q) (h : Arena u cap B) (r : RowBounds u n)
    (dx : (positions x).length ≤ u) (dy : (positions y).length ≤ u) (dz : (positions z).length ≤ u) : MatchLimits B cap 1 x y z n := by
  have four := h.constants
  have a := arena_table h dx r
  have b := arena_table h dy r
  have c := arena_table h dz r
  refine ⟨a.1,b.1,c.1,⟨?_,?_,a.1.square,b.1.square,c.1.square,?_,?_,?_⟩,a.2.2,b.2.2,c.2.2,?_⟩
  all_goals try simp only [stateCount,candidateCount]
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
theorem arena_gap {n off : ℕ} (r : Reg q) (h : Arena u cap B) (alf : q ≤ u) (nFit : n ≤ u)
    (d : (positions r).length ≤ u) (m : maskCount r ≤ u) (pos : off+(patternWords r).length < B) :
    GapGeometry B cap off r n := by
  have four := h.constants
  have mask : 2^(positions r).length ≤ u := m
  refine ⟨⟨pos,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals try unfold maskSpace
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
def localScale (q n z : ℕ) := 16*(q+n+z+10)
theorem local_grid (q n z : ℕ) {B cap : ℕ} (room : arenaLimit (localScale q n z) 12 ≤ cap) (addr : cap < B) :
    IndexLimits B q n ∧ indexSpace q n ≤ cap ∧ GridLimits B cap q n := by
  let u := localScale q n z
  have eq : u=16*(q+n+z+10) := rfl
  have h : Arena u cap B := ⟨by omega,room,addr⟩
  exact arena_index h (by omega) (row_bounds (by omega))
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MatchingJobSpace
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open BackreferenceMatching.ArrayRAM Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native
open BackreferenceMatching.SubstringIndex.RadixMachine Repetition Repetition.IndexRAM LayerGap.Native Functional
variable {q B cap u : ℕ}
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
theorem arena_box (C D : Reg q) (w : Word q) (h : Arena u cap B) (wide : 8*(w.length+2) ≤ u)
    (gap : maskCount C ≤ u) : BoxLimits B C D w (queryRounds w.length) := by
  let n := w.length
  have four := h.constants
  have length : (coloured D w).length=2*n+1 := decorate_length ..
  have count : (gapPoints C D w).length=(coloured D w).length+1 := pointRow_length ..
  have txt : w.length ≤ u := by omega
  have log : (w.length+1).log2 ≤ u := (Nat.log2_le_self _).trans (by omega)
  have p := log_capacity_le (w.length+1)
  change 2^((w.length+1).log2+1) ≤ 2*(w.length+1+1) at p
  have pow : 2^((w.length+1).log2+1) ≤ u := by omega
  have times : 2^(queryRounds w.length)=2^((w.length+1).log2+1)*2 := pow_succ 2 _
  have high := Nat.lt_log2_self (n := w.length+1)
  have range : (coloured D w).length+1 < 2^(queryRounds w.length) := by rw [times,length];dsimp [n];omega
  have full : 2^(queryRounds w.length) ≤ u := by rw [times];omega
  have rows : (coloured D w).length ≤ u := by dsimp [n] at length;omega
  have points : (gapPoints C D w).length ≤ u := by dsimp [n] at length;omega
  refine ⟨?_,range,?_,?_,?_,?_,?_⟩
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
theorem arena_rectangle (C D : Reg q) (w : Word q) (h : Arena u cap B)
    (wide : 8*(w.length+2) ≤ u) (alphabet : maskCount D+q ≤ u)
    (gap : maskCount C ≤ u) (width : (positions D).length ≤ u) :
    RectangleGeometry B cap C D w := by
  have four := h.constants
  have d : maskCount D ≤ u := by omega
  have txt : w.length ≤ u := by omega
  have length : (coloured D w).length=2*w.length+1 := decorate_length ..
  have count : (gapPoints C D w).length=(coloured D w).length+1 := pointRow_length ..
  have points : (gapPoints C D w).length ≤ u := by omega
  have log : (w.length+1).log2 ≤ u := (Nat.log2_le_self _).trans (by omega)
  have idx := arena_index h alphabet (row_bounds (show 2*((coloured D w).length+1) ≤ u by omega))
  refine ⟨?_,?_,?_,?_,idx.1,arena_box C D w h wide gap,?_,idx.2.1,?_⟩
  all_goals try unfold alphabetRange
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
structure ScanArithmetic (q n m B cap : ℕ) : Prop where
  width : 2*n+3 < B
  levels : n.log2+1 < B
  sparse : (n.log2+1)*(n+1) < B
  addresses : (n+1)*m < B
  masks : m < B
  symbols : q+1 < B
  text : n ≤ cap
  records : recordLimit n < B
theorem arena_scan {n m : ℕ} (h : Arena u cap B) (r : RowBounds u n) (alf : q ≤ u) (mfit : m ≤ u) : ScanArithmetic q n m B cap := by
  obtain ⟨len,log,jump⟩ := r
  have four := h.constants
  constructor
  all_goals try unfold recordLimit
  all_goals first | apply h.word | apply h.cell
  all_goals repeat' (first | assumption | (apply arena_atom (u := u); first | assumption | omega) | apply arena_mul (u := u) | apply arena_add (u := u))
theorem limits_long_job {z base : ℕ} (j : BranchJob q) (w : Word q) (dims : JobDimensions j z)
    (space : arenaLimit (localScale q w.length z) 12 ≤ cap) (addr : cap < B) (packed : nextOffset base j < B) :
    LongJobLimits B cap base j w := by
  let u := localScale q w.length z
  have eq : u=16*(q+w.length+z+10) := rfl
  have h : Arena u cap B := ⟨by omega,space,addr⟩
  have four := h.constants
  have txt : w.length ≤ u := by omega
  have alf : q ≤ u := by omega
  have wide : 8*(w.length+2) ≤ u := by omega
  have rows : RowBounds u w.length := row_bounds (by omega)
  have log := rows.log
  have width (r : Reg q) (mem : r∈[j.first,j.copy,j.middle,j.last]) : (positions r).length ≤ u :=
    ((reg_limits _ (dims.roots _ mem)).2).trans (by omega)
  have a := width j.first (by simp)
  have e := width j.copy (by simp)
  have c := width j.middle (by simp)
  have d := width j.last (by simp)
  have cm : maskCount j.middle ≤ u := dims.gap.trans (by omega)
  have dm : maskCount j.last ≤ u := dims.suffix.trans (by omega)
  have dMask : 2^(positions j.last).length ≤ u := dm
  have dat := arena_index h alf rows
  have front := arena_front j.first j.copy j.last h rows a e d
  have last := arena_table h d rows
  have oc : middleOffset base j+(patternWords j.middle).length < B := packed
  have od : lastOffset base j+(patternWords j.last).length < B := by change middleOffset base j < B;omega
  have geo := arena_rectangle j.middle j.last w h wide (by have := dims.suffix;omega) cm d
  have v := arena_scan h rows alf dm
  have probe : ProbeLimits B j.last w.length := ⟨last.1,v.masks,v.width,v.levels,v.sparse,v.addresses,v.symbols⟩
  refine ⟨dat.1,dat.2.1,packed,?_,arena_gap j.middle h alf txt c cm oc,arena_gap j.last h alf txt d dm od,geo,⟨front,probe,geo.box⟩,v.records⟩
  intro r mem
  have inFour : r∈[j.first,j.copy,j.middle,j.last] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with z|z|z
    · exact Or.inl z
    · exact Or.inr (Or.inl z)
    · exact Or.inr (Or.inr (Or.inr z))
  have table := arena_table h (width r inFour) rows
  exact ⟨table.1,table.2.1⟩
theorem limits_short_job {z base : ℕ} (p : Branch q) (w : Word q) (dims : ∀ r∈[p.first,p.copy,p.middle,p.last],regSize r+1 ≤ z)
    (space : arenaLimit (localScale q w.length z) 12 ≤ cap) (addr : cap < B) (packed : nextOffset base (shortJob p) < B) :
    ShortJobLimits B cap base p w := by
  let u := localScale q w.length z
  have eq : u=16*(q+w.length+z+10) := rfl
  have h : Arena u cap B := ⟨by omega,space,addr⟩
  have four := h.constants
  have txt : w.length ≤ u := by omega
  have alf : q ≤ u := by omega
  have rows : RowBounds u w.length := row_bounds (by omega)
  have log := rows.log
  have width (r : Reg q) (mem : r∈[p.first,p.copy,p.middle,p.last]) : (positions r).length ≤ u :=
    ((reg_limits _ (dims _ mem)).2).trans (by omega)
  have a := width p.first (by simp)
  have b := width p.copy (by simp)
  have c := width p.middle (by simp)
  have d := width p.last (by simp)
  have gap := arena_table h c rows
  have facts := arena_scan h rows alf (m := 0) (Nat.zero_le _)
  refine ⟨⟨arena_front p.first p.copy p.last h rows a b d,gap.1,gap.2.2,facts.width,facts.levels,facts.sparse⟩,
    ?_,by have := facts.symbols;omega,packed,facts.text⟩
  intro r mem
  have inFour : r∈[p.first,p.copy,p.middle,p.last] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with z|z|z|z
    · exact Or.inl z
    · exact Or.inr (Or.inl z)
    · exact Or.inr (Or.inr (Or.inr z))
    · exact Or.inr (Or.inr (Or.inl z))
  have table := arena_table h (width r inFour) rows
  exact ⟨table.1,table.2.1⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MatchingStorage
section
namespace BackreferenceMatching.MatchingSource
open BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine SubstringIndex.ContextQueries.Native
open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram Functional
variable {q : ℕ}
def inputScale (x : MatchingSource q) (w : Word q) := (x.input w).length+q+8
def tableCoefficient (q A h : ℕ) (expression short : Bool) :=
  let T := upperTable q expression short
  kappa T 113 fPlanMain (WordRAM.Functional.polynomialKP A h)+progLen T 113 fPlanMain
def familyCoefficient (q A h : ℕ) := tableCoefficient q A h false false+tableCoefficient q A h false true+
  tableCoefficient q A h true false+tableCoefficient q A h true true
theorem family_bounds (q A h : ℕ) (expression short : Bool) :
    let T := upperTable q expression short
    let f := familyCoefficient q A h
    kappa T 113 fPlanMain (WordRAM.Functional.polynomialKP A h) ≤ f ∧ progLen T 113 fPlanMain ≤ f := by
  intro T f
  have one : tableCoefficient q A h expression short ≤ f := by
    cases expression <;> cases short <;> unfold f familyCoefficient <;> omega
  change _+_ ≤ f at one
  exact ⟨(Nat.le_add_right ..).trans one,(Nat.le_add_left ..).trans one⟩
def physicalCapacity (q A h s : ℕ) :=
  let t := s+2
  let k := A*(t+1)^h
  let b := (s+k+2)^2+1
  let f := familyCoefficient q A h
  arenaLimit (localScale q s (argEnvelope q t)) 12+
    ((b+t+1)+f+b+3*k+3+1)+(2*b+4*(k+t+8)+f)+f*(k+t+1)+s^4+2*(s+2)+s+6000
theorem capacity_polynomial (q A h : ℕ) : PolynomialBound (physicalCapacity q A h) := by
  let c := PolynomialBound.constant
  have s := PolynomialBound.variable
  have t := s.add (c 2)
  have k := (c A).mul ((t.add (c 1)).pow h)
  have b := (((s.add k).add (c 2)).pow 2).add (c 1)
  have f := c (familyCoefficient q A h)
  have z := (c (2*q+20)).mul ((t.add (c 1)).pow 1026)
  have cells := arena_polynomial ((c 16).mul ((((c q).add s).add z).add (c 10))) 12
  have base := (((b.add t).add (c 1)).add f).add b
  have ext := ((base.add ((c 3).mul k)).add (c 3)).add (c 1)
  have word := (((c 2).mul b).add ((c 4).mul ((k.add t).add (c 8)))).add f
  have work := f.mul ((k.add t).add (c 1))
  have comp := ((cells.add ext).add word).add work
  exact ((((comp.add (s.pow 4)).add ((c 2).mul (s.add (c 2)))).add s).add (c 6000))
theorem arena_mono {a b : ℕ} (ab : a ≤ b) (i : ℕ) : arenaLimit a i ≤ arenaLimit b i := by
  induction i with
  | zero => exact ab
  | succ i ih => exact Nat.pow_le_pow_left (Nat.add_le_add_right ih 1) 2
set_option maxRecDepth 9000 in
set_option maxHeartbeats 3500000 in
theorem physical_limits (x : MatchingSource q) (w : Word q) (A h : ℕ) (contract : JobContract q A h) : ProgramLimits x w A h (physicalCapacity q A h (x.inputScale w)) := by
  let s := x.inputScale w
  let sh := x.shortMode w.length
  let xs := x.argument sh
  let t := s+2
  let p := WordRAM.Functional.polynomialKP A h
  let k := A*(t+1)^h
  let b := (s+k+2)^2+1
  let T := upperTable q x.isExpr sh
  let f := familyCoefficient q A h
  let z := argEnvelope q xs.length
  let C := physicalCapacity q A h s
  have eq : arenaLimit (localScale q s (argEnvelope q t)) 12+
    ((b+t+1)+f+b+3*k+3+1)+(2*b+4*(k+t+8)+f)+f*(k+t+1)+s^4+2*(s+2)+s+6000=C := rfl
  have sz : s=(x.input w).length+q+8 := rfl
  have enc := input_length x w
  have parses := (syntax_sizes x).1
  have inputFit : (x.input w).length ≤ s := by omega
  have nodes : x.nodes ≤ s := by omega
  have text : w.length ≤ s := by omega
  have length : xs.length ≤ t := by have := (selected_argument x w.length).1;change xs.length ≤ _ at this;dsimp only [t];omega
  have maxWord : wordMax xs ≤ s := Nat.lt_succ_iff.mp (wordMax_lt (Nat.zero_lt_succ _) (fun v hv => by have := argument_values x sh v hv;omega))
  have effective : rawK p xs=A*(xs.length+1)^h := by simp [p,rawK,WordRAM.Functional.polynomialKP,KP.k]
  have fuel : rawK p xs ≤ k := effective.trans_le (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right length 1) h))
  have word : rawB p xs ≤ b := Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add maxWord fuel) 2) 2) 1
  obtain ⟨kv,pv⟩ := family_bounds q A h x.isExpr sh
  change kappa T 113 fPlanMain p ≤ f at kv
  change progLen T 113 fPlanMain ≤ f at pv
  have ext : x.jobExtent sh A h ≤ C := by
    change (rawB p xs+xs.length+1)+progLen T 113 fPlanMain+rawB p xs+3*rawK p xs+3+1 ≤ C
    omega
  have vm : x.jobWord sh A h ≤ C+1 := by
    change 2*rawB p xs+4*(rawK p xs+xs.length+8)+kappa T 113 fPlanMain p ≤ C+1;omega
  have cost : x.jobCost sh A h ≤ C := by
    have bound := Nat.mul_le_mul kv (Nat.add_le_add_right (Nat.add_le_add fuel length) 1)
    change kappa T 113 fPlanMain p*(rawK p xs+xs.length+1) ≤ C;omega
  have ez : z ≤ argEnvelope q t := envelope_mono q length
  have cell : arenaLimit (localScale q w.length z) 12 ≤ C :=
    (arena_mono (by unfold localScale;omega) 12).trans (by omega : arenaLimit (localScale q s (argEnvelope q t)) 12 ≤ C)
  have grid := local_grid q w.length z cell (Nat.lt_succ_self C)
  have exponent : x.exponent ≤ s^4 := by
    rw [exponent_eq];split
    · exact Nat.pow_le_pow_left nodes 4
    · exact (Nat.pow_le_pow_left nodes 2).trans (Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 4))
  have tc : t ≤ C := by dsimp [t];omega
  change ProgramLimits x w A h C
  refine ⟨by omega,by omega,by omega,by omega,⟨grid.2.2,grid.1,grid.2.1,ext,vm,cost,length.trans tc,?_,Nat.lt_succ_self C,?_⟩⟩
  · intro v hv;have := argument_values x sh v hv;omega
  · intro j chosen base offset
    change j∈x.plan sh at chosen
    change Feasible (C+1) C base sh j w
    have next : nextOffset base j < C+1 := by
      have num : (x.stream sh).length ≤ rawK p xs := by rw [effective];exact (contract.2 x sh).1
      have packet : (x.stream sh).length < C+1 := by omega
      exact offset.trans_lt packet
    by_cases short : sh=true
    · rw [short] at chosen
      obtain ⟨p,hp,rfl⟩ := short_job_in_source x j chosen
      rw [short]
      refine ⟨p,rfl,limits_short_job p w ?_ cell (Nat.lt_succ_self C) next⟩
      exact fun r hr => by have b := original_in_argument x true p hp r hr;change regSize r+1 ≤ argEnvelope q (x.argument sh).length;rw [short];exact b
    · have off : sh=false := by cases hs : sh with | false => rfl | true => exact (short hs).elim
      rw [off] at chosen
      have dim := envelope_for_job x j chosen
      have dims : JobDimensions j z := by change JobDimensions j (argEnvelope q (x.argument sh).length);rw [off];exact dim
      have mem := List.mem_flatMap.mp chosen
      obtain ⟨p,_,inBranch⟩ := mem
      have valid := planned_valid false p j inBranch
      rw [off]
      refine ⟨valid,limits_long_job j (orientedText j.backwards w) dims ?_ (Nat.lt_succ_self C) next⟩
      rw [oriented_length];exact cell
end BackreferenceMatching.MatchingSource
end

-- BackreferenceMatching.MatchingTotalTime
section
namespace BackreferenceMatching.MatchingSource.Instance
open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram
open SubstringIndex.ContextQueries.Native SubstringIndex.RadixMachine Functional SizeMeasures
set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem total_time_rate (q A h : ℕ) (contract : JobContract q A h) :
    (measures q).Rate 0 1 2 (fun i => i.source.matchingTime i.w A h) := by
  let G := measures q
  let c := G.constant
  have par := G.sizeRate
  have arg : G.Rate 0 0 0 (fun i => i.argument.length) := ((Rate.mul (c 3) (par))).smaller arg_size
  have encoding : G.Rate 0 0 0 (fun i => i.source.syntaxCode.length) := ((Rate.mul (c 2) (par))).smaller (fun i => syntax_to_power i.source)
  have exp : G.Rate 0 0 0 (fun i => i.source.exponent) := par.smaller (fun _ => Nat.lt_two_pow_self.le)
  have n : G.Rate 0 1 0 (fun i => i.w.length) := G.textRate.smaller (fun i => Nat.le_succ _)
  have L : G.Rate 0 0 1 (fun i => i.w.length.log2) := G.levelsRate.smaller (fun _ => log_le_factor (by omega))
  have input : G.Rate 0 1 0 (fun i => (i.source.input i.w).length) := ((Rate.add (encoding) (n))).smaller (fun i => (input_length i.source i.w).le)
  have read := (Rate.add ((Rate.add ((Rate.mul (c 100) (((Rate.add (input) (c 1)))))) (((Rate.add ((Rate.mul (c 40) (n))) (c 20)))))) (((Rate.add ((Rate.mul (c 18) (exp))) (c 20)))))
  have cmax : G.Rate 0 0 0 (fun i => kappa (upperTable q i.source.isExpr i.short) 113 fPlanMain (WordRAM.Functional.polynomialKP A h)) :=
    (c (familyCoefficient q A h)).smaller (fun i => (family_bounds q A h i.source.isExpr i.short).1)
  have work : G.Rate 0 0 0 (fun i => i.source.jobCost i.short A h) := by
    have size := (Rate.mul (c A) (((Rate.add (arg) (c 1))).scalarPow h))
    apply ((Rate.mul (cmax) (((Rate.add ((Rate.add (size) (arg))) (c 1)))))).smaller
    intro i
    simp [jobCost,rawCost,rawK,KP.k,WordRAM.Functional.polynomialKP,argument]
  have grid := (Rate.add ((Rate.add (((Rate.add ((Rate.mul (c 60) (((Rate.add (n) (c 1)))))) (c 30)))) (((Rate.mul ((Rate.mul (c 1420) (((Rate.add ((Rate.add (c q) (n))) (c 2)))))) (((Rate.add (L) (c 2))))))))) ((Rate.mul ((Rate.mul (c 600) (((Rate.add (n) (c 1)))))) (((Rate.add (L) (c 2)))))))
  have orient := (Rate.add ((Rate.mul (c 24) (n))) (c 16))
  have idx := (Rate.add ((Rate.add ((Rate.mul (c 60) (((Rate.add (n) (c 1)))))) (c 30))) ((Rate.mul ((Rate.mul (c 700) (((Rate.add ((Rate.add (c q) (n))) (c 2)))))) (((Rate.add (L) (c 2)))))))
  have cuts := (Rate.add ((Rate.add ((Rate.mul (c 2) (((Rate.add ((Rate.mul (((Rate.add ((Rate.add (c 5) (((Rate.add (c 10) (((Rate.add ((Rate.mul (c 72) (((Rate.add (L) (c 1)))))) (c 10))))))))) (c 11)))) (n))) (c 6)))))) ((Rate.mul (c 24) (((Rate.add (n) (c 1)))))))) (c 23))
  have base := (Rate.add ((Rate.add ((Rate.add ((Rate.add (grid) (orient))) (c 2))) (idx))) (cuts))
  have mode := (Rate.add ((Rate.add ((Rate.add ((Rate.add ((Rate.add (((Rate.add ((Rate.mul (c 7) (work))) (c 6)))) (orient))) (base))) (c 4))) (plan_rate q A h contract))) (c 2))
  exact (Rate.add ((Rate.add ((Rate.add (read) (c 4))) (((Rate.add ((Rate.mul (c 13) (par))) (c 12)))))) (mode))
theorem exponential_allowance (C d e : ℕ) (pos : 1 ≤ e) :
    C*(2^e+1)^d ≤ 2^((C+2*d+1)*e) := by
  have ep : 2 ≤ 2^e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have step : 2^e+1 ≤ (2^e)^2 := by nlinarith [Nat.mul_le_mul_left (2^e) ep]
  have c : C ≤ (2^e)^C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ep C)
  have bound := Nat.mul_le_mul c (Nat.pow_le_pow_left step d)
  rw [←pow_mul (2^e) 2 d,←pow_add,←pow_mul] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
theorem compiled_budget (q A h machine : ℕ) (contract : JobContract q A h) : ∃ c,0 < c ∧ ∀ i : Instance q,
    machine*i.source.matchingTime i.w A h+2 ≤ 2^(c*i.source.exponent)*(i.w.length+1)*logFactor i.w.length^2 := by
  let G := measures q
  have total := (Rate.add ((Rate.mul (G.constant machine) (total_time_rate q A h contract))) (G.constant 2))
  have typed : G.Rate 0 1 2 (fun i => machine*i.source.matchingTime i.w A h+2) := total
  obtain ⟨C,d,bound⟩ := typed.coefficients
  refine ⟨C+2*d+1,by omega,fun i => ?_⟩
  have room := exponential_allowance C d i.source.exponent ((source_exponent i.source).1.trans (source_exponent i.source).2)
  have time : machine*i.source.matchingTime i.w A h+2 ≤ C*(2^i.source.exponent+1)^d*(i.w.length+1)*logFactor i.w.length^2 := by
    simpa only [G,SizeMeasures.weight,measures,power,pow_zero,pow_one,one_mul,Nat.mul_assoc] using bound i
  exact time.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ room))
end BackreferenceMatching.MatchingSource.Instance

end

-- BackreferenceMatching.CertifiedJobStream
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal SubstringIndex.ContextQueries
variable {q : ℕ}
theorem flat_length_bound {X Y : Type} (xs : List X) (f : X → List Y) (n : ℕ) (bound : ∀ x∈xs,(f x).length ≤ n) :
    (xs.flatMap f).length ≤ n*xs.length := by
  simpa only [List.length_flatMap,Function.comp_def] using sum_map_bound xs (fun x => (f x).length) n bound
structure AllowanceRoom (q z B : ℕ) : Prop where
  numbers : 113 < B
  alphabet : q+2 < B
  widths : 8*z+8 < B
  tables : 8*wordsBound q z+8 < B
  matrix : z*z < B
theorem allowance_room {q z B : ℕ} (wide : planAllowance q z < B) : AllowanceRoom q z B := by
  unfold planAllowance at wide
  constructor <;> omega
theorem packet_room {z B : ℕ} (r : Reg q) (h : regSize r+1 ≤ z) (room : AllowanceRoom q z B) : PacketRoom B r := by
  have x := (reg_limits _ h).2;have y := word_cap _ h;have a := room.widths;have b := room.tables
  constructor <;> omega
theorem long_stream_bound {B z : ℕ} (mode : Bool) (p : Branch q) (h : ExpansionBound p z) (wide : planAllowance q z < B) :
    (branchStream false p).length ≤ planAllowance q z ∧
    Runs (upperTable q mode false) B fPlanBranch [planContext q false,toVal p] (toVal (branchStream false p)) (planAllowance q z) := by
  have room := allowance_room wide
  have origin (r : Reg q) (hr : r∈[p.first,p.copy,p.middle,p.last]) := h.roots r hr
  have c := origin p.middle (by simp)
  have d := origin p.last (by simp)
  have cm := reg_limits _ c
  have dm := reg_limits _ d
  have count : (statePairs p.middle p.last).length ≤ z*z := by rw [statePairs_size];exact Nat.mul_le_mul cm.2 dm.2
  have graph (r : Reg q) (h : regSize r+1 ≤ z) : graphRoom B r := by
    have w := word_cap _ h;have a := room.tables;have sz := (reg_limits _ h).2
    exact ⟨by omega,(Nat.mul_le_mul sz sz).trans_lt room.matrix⟩
  have bounds (ij : Position p.middle × Position p.last) := job_pair_caps p ij h
  have sizes := flat_length_bound (statePairs p.middle p.last) (pairPackets p) (packetLenCap q z+packetLenCap q z) (fun i _ => (bounds i).1)
  have upper := Nat.mul_le_mul_left (packetLenCap q z+packetLenCap q z) count
  have enough : (packetLenCap q z+packetLenCap q z)*(z*z) ≤ 2*(z*z+1)*packetLenCap q z := by ring_nf;omega
  let T := upperTable q mode false
  have law := upper_rules q mode false
  have rc := packet_room _ c room
  have rd := packet_room _ d room
  have run := collect_jobs_runs (Δ := T) law.1 law.2 rfl p (by have := room.numbers;omega) room.alphabet rc.positions rd.positions (graph _ c) (graph _ d)
    (fun ij r hr => by
      apply packet_room _ _ room
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try simp only [reverse_size]
      all_goals first | exact h.copy _ _ | exact h.middle _ | exact h.last _ | exact origin p.first (by simp))
    (fun ij => (bounds ij).2) (fun ij => (bounds ij).1)
  have patC := pattern_cap _ c
  have patD := pattern_cap _ d
  have pt : pairTime (positions p.middle).length (positions p.last).length ≤ pairTime z z := by unfold pairTime;gcongr <;> first | exact cm.2 | exact dm.2
  have cap : collectionTime p (pairCostCap q z) (packetLenCap q z+packetLenCap q z) ≤ collectCap q z := by
    unfold collectionTime collectCap
    dsimp only
    gcongr <;> first | exact cm.1 | exact dm.1 | exact cm.2 | exact dm.2 | exact pt | exact count | exact patC | exact patD
  have answer := plan_long_runs mode p run
  constructor
  · change ((statePairs p.middle p.last).flatMap (pairPackets p)).length ≤ _;unfold planAllowance;omega
  · exact answer.mono (by unfold planAllowance;omega)
theorem short_stream_bound {B z : ℕ} (mode : Bool) (p : Branch q)
    (roots : ∀ r∈[p.first,p.copy,p.middle,p.last],regSize r+1 ≤ z) (wide : planAllowance q z < B) :
    (branchStream true p).length ≤ planAllowance q z ∧
    Runs (upperTable q mode true) B fPlanBranch [planContext q true,toVal p] (toVal (branchStream true p)) (planAllowance q z) := by
  have room := allowance_room wide
  have a := roots p.first (by simp);have b := roots p.copy (by simp);have c := roots p.middle (by simp);have d := roots p.last (by simp)
  obtain ⟨len,time⟩ := packet_caps 0 0 a b d c
  have work := plan_short_runs mode p room.numbers room.alphabet (fun r hr => by
    apply packet_room _ _ room
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    rcases hr with rfl|rfl|rfl|rfl <;> assumption)
  constructor
  · change (packetWords 0 0 p.first p.copy p.last p.middle).length ≤ _
    have extra : packetLenCap q z ≤ 2*(z*z+1)*packetLenCap q z := by nlinarith [Nat.zero_le ((z*z)*packetLenCap q z)]
    unfold planAllowance;omega
  · exact work.mono (by unfold planAllowance;omega)
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.UniformEvaluatorBudget
section
namespace BackreferenceMatching
open Functional Lax689794Proofs.Fun ToVal SubstringIndex.ContextQueries.Native
theorem PolynomialBound.compose {f g : ℕ → ℕ} (outer : PolynomialBound f) (inner : PolynomialBound g) :
    PolynomialBound (fun n => f (g n)) := by
  obtain ⟨C,d,le⟩ := outer
  exact PolynomialBound.of_le ((PolynomialBound.constant C).mul ((inner.add (PolynomialBound.constant 1)).pow d)) (fun n => le _)
namespace MatchingSource
variable {q : ℕ}
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
def branchBudget (q n : ℕ) := planAllowance q (argEnvelope q n)
def compileAllowance (q n : ℕ) :=
  let T := branchBudget q n
  let count := (n+1)^2+1
  128*n+16000*(n+1)^3+(T+10*T+20)*count+T*count+T+200
theorem compile_allowance_polynomial (q : ℕ) : PolynomialBound (compileAllowance q) := by
  have env := envelope_polynomial q
  have t : PolynomialBound (branchBudget q) := (allowance_polynomial q).compose env
  let num := PolynomialBound.constant
  have n := PolynomialBound.variable
  have count := ((n.add (num 1)).pow 2).add (num 1)
  have head := ((num 128).mul n).add ((num 16000).mul ((n.add (num 1)).pow 3))
  have body := ((t.add ((num 10).mul t)).add (num 20)).mul count
  exact (((head.add body).add (t.mul count)).add t).add (num 200)
theorem stream_certificate (x : MatchingSource q) (short : Bool) {B : ℕ} (room : compileAllowance q (x.argument short).length < B) :
    let t := x.argument short
    let T := upperTable q x.isExpr short
    (x.stream short).length ≤ compileAllowance q t.length ∧ Runs T B fPlanMain [toVal t] (toVal (x.stream short)) (compileAllowance q t.length) := by
  intro t T
  let n := t.length
  let z := argEnvelope q n
  let K := branchBudget q n
  have budget : compileAllowance q n < B := room
  have large : K < B := by change 128*n+16000*(n+1)^3+(K+10*K+20)*((n+1)^2+1)+K*((n+1)^2+1)+K+200 < B at budget;omega
  have ar : AllowanceRoom q z B := allowance_room large
  have sizes := (argument_bounds x short).1
  change x.nodes ≤ n at sizes
  have count : x.branches.length ≤ (n+1)^2+1 := (count_bound x).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega : x.nodes ≤ n+1) 2) 1)
  have run (p : Branch q) (hp : p∈x.branches) :
      (branchStream short p).length ≤ K ∧ Runs T B fPlanBranch [planContext q short,toVal p] (toVal (branchStream short p)) K := by
    by_cases sh : short=true
    · subst short
      exact short_stream_bound x.isExpr p (original_in_argument x true p hp) large
    · have off : short=false := by cases short <;> simp_all
      subst short
      have scale := expansion_in_argument x p hp
      have real := expansion_within p
      have ready : ExpansionBound p z := ⟨fun r h => (real.roots _ h).trans scale,fun i => (real.middle i).trans scale,
        fun i => (real.last i).trans scale,fun i j => (real.copy i j).trans scale,real.power.trans scale⟩
      exact long_stream_bound x.isExpr p ready large
  have out := flat_length_bound x.branches (branchStream short) K (fun p hp => (run _ hp).1)
  have length : (x.stream short).length ≤ K*((n+1)^2+1) := by rw [stream_eq];exact out.trans (Nat.mul_le_mul_left K count)
  have high := ar.numbers
  have alf := ar.alphabet
  refine ⟨by change _ ≤ 128*n+16000*(n+1)^3+(K+10*K+20)*((n+1)^2+1)+K*((n+1)^2+1)+K+200;omega,?_⟩
  cases x with
  | branch p =>
    have spec := branch_entry_runs short p (List.replicate (if short then 0 else 2^(MatchingSource.branch p).exponent) 0) high (by omega)
      (run p (List.mem_singleton.mpr rfl)).2
    have outEq : (MatchingSource.branch p).stream short=branchStream short p := by rw [stream_eq];simp [branches]
    rw [outEq]
    apply spec.mono
    change p.size ≤ n at sizes
    change _ ≤ 128*n+16000*(n+1)^3+(K+10*K+20)*((n+1)^2+1)+K*((n+1)^2+1)+K+200
    omega
  | expression e =>
    have spec := expression_entry_runs short e (List.replicate (if short then 0 else 2^(MatchingSource.expression e).exponent) 0) high (by omega)
      (fun p hp => (run p hp).2) (fun p hp => (run p hp).1)
    rw [stream_eq]
    apply spec.mono
    change e.size ≤ n at sizes
    change (matchingBranches e).length ≤ (n+1)^2+1 at count
    have p := Nat.pow_le_pow_left (Nat.add_le_add_right sizes 1) 3
    have m := Nat.mul_le_mul_left (K+10*K+20) count
    change _ ≤ 128*n+16000*(n+1)^3+(K+10*K+20)*((n+1)^2+1)+K*((n+1)^2+1)+K+200
    omega
theorem evaluator_polynomial (q : ℕ) : ∃ C d,1 ≤ C ∧ 1 ≤ d ∧ ∀ (x : MatchingSource q) (short : Bool),
    let t := x.argument short
    let T := upperTable q x.isExpr short
    let K := C*(t.length+1)^d
    (x.stream short).length ≤ K ∧ ∀ B,K < B → Runs T B fPlanMain [toVal t] (toVal (x.stream short)) K := by
  obtain ⟨C,d,hc,hd,large⟩ := (compile_allowance_polynomial q).positive
  refine ⟨C,d,hc,hd,?_⟩
  intro x short t T K
  have limit : compileAllowance q t.length ≤ K := large _
  have enough := stream_certificate x short (B := K+1) (Nat.lt_succ_of_le limit)
  exact ⟨enough.1.trans limit,fun B h => (stream_certificate x short (B := B) (limit.trans_lt h)).2.mono limit⟩
end MatchingSource
end BackreferenceMatching
end

-- BackreferenceMatching.ProgramLayout
section
namespace BackreferenceMatching.InputRAM
open Lax808846Proofs.Imp Lax808846Proofs.Compile
def exprNames : Lax808846Proofs.Imp.Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .get a i => a::exprNames i
  | .bin _ e f => exprNames e++exprNames f
def commandNames : Com → List String
  | .skip => []
  | .assign x e => x::exprNames e
  | .store a i e => a::(exprNames i++exprNames e)
  | .seq c d => commandNames c++commandNames d
  | .ite b c d => exprNames (condExpr b)++commandNames c++commandNames d
  | .while b c => exprNames (condExpr b)++commandNames c
  | .read x => [x]
  | .write e => exprNames e
def commandDepth : Com → ℕ
  | .skip | .read _ => 1
  | .assign _ e | .write e => e.size+1
  | .store _ i e => i.size+e.size+2
  | .seq c d => commandDepth c+commandDepth d
  | .ite b c d => (condExpr b).size+commandDepth c+commandDepth d
  | .while b c => (condExpr b).size+commandDepth c
def NamesFit (L : Layout) (xs : List String) := ∀ x∈xs,x∈L.scalars ∧ x∈L.arrays
theorem NamesFit.part {L : Layout} {xs ys : List String} (h : NamesFit L ys) (inc : ∀ x∈xs,x∈ys) : NamesFit L xs :=
  fun x hx => h x (inc x hx)
theorem expr_layout_ok (L : Layout) (e : Lax808846Proofs.Imp.Expr) (depth : ℕ) (names : NamesFit L (exprNames e))
    (fits : depth+e.size ≤ L.temps) : Lax808846Proofs.Compile.Expr.Ok L e depth := by
  induction e generalizing depth with
  | lit => trivial
  | var x => exact (names x (by simp [exprNames])).1
  | get a i ih =>
    simp only [Lax808846Proofs.Imp.Expr.size] at fits
    exact ⟨(names a (by simp [exprNames])).2,ih _ (names.part (fun x hx => by simp [exprNames,hx])) (by omega),by omega⟩
  | bin op e f ih jh =>
    simp only [Lax808846Proofs.Imp.Expr.size] at fits
    exact ⟨jh _ (names.part (fun x hx => by simp [exprNames,hx])) (by omega),
      ih _ (names.part (fun x hx => by simp [exprNames,hx])) (by omega),by omega⟩
theorem command_layout_ok (L : Layout) (c : Com) (names : NamesFit L (commandNames c))
    (fits : commandDepth c ≤ L.temps) : Lax808846Proofs.Compile.Com.Ok L c := by
  induction c with
  | skip => trivial
  | assign x e =>
    simp only [commandDepth] at fits
    exact ⟨(names _ (by simp [commandNames])).1,expr_layout_ok _ _ _ (names.part (fun v h => by simp [commandNames,h])) (by omega)⟩
  | store a i e =>
    simp only [commandDepth] at fits
    exact ⟨(names _ (by simp [commandNames])).2,expr_layout_ok _ _ _ (names.part (fun v h => by simp [commandNames,h])) (by omega),
      expr_layout_ok _ _ _ (names.part (fun v h => by simp [commandNames,h])) (by omega),by omega⟩
  | seq c d ih jh =>
    simp only [commandDepth] at fits
    exact ⟨ih (names.part (fun v h => by simp [commandNames,h])) (by omega),jh (names.part (fun v h => by simp [commandNames,h])) (by omega)⟩
  | ite b c d ih jh =>
    simp only [commandDepth] at fits
    exact ⟨expr_layout_ok _ (condExpr b) 0 (names.part (fun v h => by simp [commandNames,h])) (by omega),
      ih (names.part (fun v h => by simp [commandNames,h])) (by omega),jh (names.part (fun v h => by simp [commandNames,h])) (by omega)⟩
  | «while» b c ih =>
    simp only [commandDepth] at fits
    exact ⟨expr_layout_ok _ (condExpr b) 0 (names.part (fun v h => by simp [commandNames,h])) (by omega),
      ih (names.part (fun v h => by simp [commandNames,h])) (by omega)⟩
  | read x => exact (names _ (by simp [commandNames])).1
  | write e =>
    simp only [commandDepth] at fits
    exact ⟨expr_layout_ok _ _ _ names (by omega),by omega⟩
/-- Pick a finite register layout from the fixed syntax of the program. Its
size and compilation factor are independent of the run-time input. -/
def programLayout (lengthName : String) (c : Com) : Layout :=
  ⟨(lengthName::commandNames c).eraseDups,(commandNames c).eraseDups,commandDepth c⟩
theorem program_layout_correct (lengthName : String) (c : Com) :
    lengthName∈(programLayout lengthName c).scalars ∧ Lax808846Proofs.Compile.Com.Ok (programLayout lengthName c) c := by
  refine ⟨by simp [programLayout],command_layout_ok _ _ ?_ (by rfl)⟩
  intro x hx; simp [programLayout,hx]
end BackreferenceMatching.InputRAM
end

-- BackreferenceMatching.BackreferenceUpperBounds
section
namespace BackreferenceMatching
open SubstringIndex.ContextQueries.Native Functional
set_option maxRecDepth 9000 in
set_option maxHeartbeats 3200000 in
theorem word_matcher (q : ℕ) (expr : Bool) :
    ∃ (p : Program) (a c : ℕ),0 < c ∧ ∀ (x : MatchingSource q),x.isExpr=expr → x.valid → ∀ w : Word q,
      DecidesWithin p a q (x.input w) (x.query w) (2^(c*x.exponent)*(w.length+1)*logFactor w.length^2) := by
  obtain ⟨A,h,hA,_,spec⟩ := MatchingSource.evaluator_polynomial q
  have contract : MatchingSource.JobContract q A h := ⟨hA,spec⟩
  let code := MatchingSource.matchingCode q expr A h
  let L := InputRAM.programLayout "inputLength" code
  let p := InputRAM.compileWithLength L "inputLength" code
  obtain ⟨registered,valid⟩ := InputRAM.program_layout_correct "inputLength" code
  obtain ⟨u,v,poly⟩ := (MatchingSource.capacity_polynomial q A h).add (PolynomialBound.constant 1)
  obtain ⟨a,fits⟩ := polynomial_layout_fits L u v
  obtain ⟨c,positive,clock⟩ := MatchingSource.Instance.compiled_budget q A h L.const contract
  refine ⟨p,a,c,positive,?_⟩
  intro x kind legal w
  let s := x.inputScale w
  let cap := MatchingSource.physicalCapacity q A h s
  have runtime := x.physical_limits w A h contract
  have limits : cap+1 ≤ u*(s+2)^v := (poly s).trans (Nat.mul_le_mul_left u (Nat.pow_le_pow_left (by omega) v))
  have reg : (x.input w).length+q+5762 < cap+1 := runtime.input
  have enough : 1 < cap+1 := by change (x.input w).length+q+5762 < cap+1 at reg;omega
  obtain ⟨t,⟨j,estimate,exec⟩,output⟩ := x.matching_native w contract runtime
  rw [kind] at exec
  have scale := x.input_length w
  have raw := (x.syntax_sizes).1
  obtain ⟨steps,bound,run⟩ := InputRAM.compileWithLength_runsTo (fits s (cap+1) enough limits) registered valid
    (fun v hv => (x.input_values w v hv).trans_lt (by change (x.input w).length+q+5762 < cap+1 at reg;omega)) (by change (x.input w).length < cap+1;omega) exec
  let i : MatchingSource.Instance q := ⟨x,w⟩
  have total := bound.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left L.const estimate) 2).trans (clock i))
  refine ⟨steps,t.out,run,total,?_⟩
  have semantic := x.decides (x.shortMode w.length) w legal
  generalize eq : (x.plan (x.shortMode w.length)).any (fun j => plannedBit (x.shortMode w.length) j w)=bit at output semantic
  cases bit with
  | true => exact Or.inl ⟨output,semantic.mp rfl⟩
  | false => exact Or.inr ⟨output,fun hx => Bool.noConfusion (semantic.mpr hx)⟩
end BackreferenceMatching
end


namespace BackreferenceMatching
theorem theorem_8 (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), 0 < c ∧
      ∀ (e : Expr q), BoundedUse 1 e → ∀ w : Word q,
        DecidesWithin p a q (regexInput e w) (Matches e w)
          (2 ^ (c * e.size^4) * (w.length + 1) * (logFactor w.length)^2) := by
  obtain ⟨p,a,c,positive,run⟩ := word_matcher q true
  refine ⟨p,a,c,positive,fun e uses w => ?_⟩
  have h := run (.expression e) rfl uses w
  simpa only [MatchingSource.input,MatchingSource.syntaxCode,MatchingSource.query,regexInput,MatchingSource.exponent_eq,MatchingSource.isExpr,MatchingSource.nodes,if_true] using h
end BackreferenceMatching

open BackreferenceMatching

theorem solution (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), 0 < c ∧
      ∀ (e : Expr q), BoundedUse 1 e → ∀ w : Word q,
        DecidesWithin p a q (regexInput e w) (Matches e w)
          (2 ^ (c * e.size^4) * (w.length + 1) * (logFactor w.length)^2) :=
  BackreferenceMatching.theorem_8 q
end
