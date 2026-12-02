-- Prove2me | solution 1 for BackreferenceMatching.normalization_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-01T19:37:15.01978+00:00
-- url     : https://prove2.me/submissions/7b859315-24c0-49a5-a442-c69ddd822d63

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Mathlib.Tactic.Linarith
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Mathlib.Tactic
import Theorems.hex_78.hex_f4.Thm_Lax808846Proofs_Simulation_compileProgram_runsTo

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
/-
The F virtual machine is adapted from yuvalyitz/treewidth-lax, revision b6743cf02087f552d8f023581f4718e68c42e444. The bounded-word IMP compiler is from lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.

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

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

theorem toVal_list (l : List α) : toVal l = listVal l := rfl

end simps

/-! ### sizes and maximal naturals -/

end Lax689794Proofs.Fun

end SourceModule45

-- Lax808846.RamComputes
section SourceModule75

/-!
---
title: Computing a function within a time bound
type: definition
---
A word RAM program computes a function of words within a time bound *T*
on a set *D* of admissible inputs if, started on any input *x* in *D* at
word length *w*, it halts after at most *T(x)* instructions having written the
value of the function at *x* to its output tape. The bound is a function
of the input, so that bounds like "linear in the length of the input"
are stated by instantiating *T*.

# Formalization notes

The count includes explicit `halt` and exhausted `read`, but charges
nothing for an out-of-range program counter. Input is the supplied raw
list: there is no implicit header or marker. EOF testing and indexed
read-only input access, with original length metadata, are available
at unit cost, as specified in `Ram`. No initial input-loading scan is
charged. The complete append-only output must equal the function value.

The number of instructions comes from the machine semantics, so a time bound is
a statement about the *program*: nothing is annotated onto the program
and then trusted. Only inputs in `D` are constrained; a program is free
to do anything at all on malformed input, which is what a statement
about an algorithm on encoded objects should say.

The bound is stated elementarily — an explicit `T` that the step count
does not exceed — rather than through asymptotic notation. Asymptotics
would require a filter on inputs and would obscure, rather than clarify,
a statement that quantifies over encodings of every graph; a linear
bound is spelled out at the point of use as `c * (x.length + 1)` with an
explicit constant, a fixed-parameter bound as
`c * 2 ^ k * (x.length + 1)` with the parameter dependence written in,
the `+ 1` making both meaningful for the empty input as well.

The word length `w` is an explicit argument, and statements built on
this notion quantify it visibly, in the order
`∃ p, ∀ …, ∀ w, (word-length hypothesis) → ComputesInTime w p D f T`.
The program is quantified *before* the word length: one program that
works at every sufficiently large word length, so that `w` cannot
smuggle advice into the machine — a program chosen after `w` could hide
an arbitrary amount of information in its literals. This is the same
uniformity discipline the quantifier order enforces for the parameter of
a fixed-parameter bound.

Word-length hypotheses are written as explicit inequalities against
`2 ^ w` — `c * (x.length + 1) ≤ 2 ^ w`, or "every entry of `x` is less
than `2 ^ w`" — never through logarithms. This keeps the no-asymptotics
style of the surrounding statements and says exactly what a proof needs:
that the quantities the program manipulates fit into a word. Where
honesty requires it, the same fitting conditions appear in the
admissible set `D` itself, alongside the well-formedness conditions of
the encoding, since the machine reduces oversized input entries modulo
`2 ^ w` rather than rejecting them.

Only the timed notion is defined: every statement built on this machine
carries a bound, and plain computability is the special case in which
`T` is unconstrained.
-/

namespace Lax808846.RamComputes

open Lax808846.Ram

/-- At word length `w`, on every admissible input `x`, the program halts
within `T x` executed instructions with output `f x`. -/
def ComputesInTime (w : ℕ) (p : Program) (D : Set (List ℕ))
    (f : List ℕ → List ℕ) (T : List ℕ → ℕ) : Prop :=
  ∀ x ∈ D, ∃ t ≤ T x, RunsTo w p x (f x) t

end Lax808846.RamComputes

end SourceModule75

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

-- Lax808846Proofs.Transfer
section SourceModule82

/-!
The boundary: from an IMP+ run to a statement about the machine.

This is the one theorem an algorithm proof ends with, and the only
place where the word length appears. Everything below it — the value
bound, the compiler, the layout invariant, the machine — has been
discharged once and for all; what a user brings is a single predicate
about their own program.

`Solves L c D f B K` is that predicate: the command `c` compiles under
the layout `L`, every entry of an admissible input is below the bound,
and on every admissible input the command runs to an environment whose
output tape is the value of `f`, at a cost of at most `K`, every value
it produces staying below the bound. Nothing in it mentions `w`, the
machine, or the compiler.

The bound `B` and the cost `K` are functions of the input, and that is
what makes the word-length hypothesis of the conclusion sayable in the
style of the concept: an algorithm's values are bounded in terms of what
it read — `c * (n + 1)` for a graph on `n` vertices — so the hypothesis
that comes out is `∀ x ∈ D, L.span (B x) ≤ 2 ^ w`, an explicit
inequality against `2 ^ w` with the constant written in. A program whose
values are bounded outright uses a constant function and loses nothing.

The cost is separated from the conclusion's time bound by one
inequality, `L.const * K x + 1 ≤ T x`, so that a statement may be made at a
round constant instead of at whatever the cost model happens to add up
to; `Solves.computesInTime` is the version that takes the product plus the final `halt` as it comes.
-/

namespace Lax808846Proofs.Transfer

open Lax808846.Ram Lax808846.RamComputes Lax808846Proofs.Imp Lax808846Proofs.Compile

open Lax808846Proofs.Simulation Lax808846Proofs.Reasoning

/-- The obligation the pipeline asks of one program: `c` compiles under
`L`, admissible inputs have entries below `B`, and on an admissible
input `c` runs to output `f x` at cost at most `K x` with every value
below `B x`. This is stated entirely in IMP+; the word length, the
machine and the compiler do not occur. -/
structure Solves (L : Layout) (c : Com) (D : Set (List ℕ)) (f : List ℕ → List ℕ)
    (B K : List ℕ → ℕ) : Prop where
  /-- Every name the command mentions is in the layout. -/
  ok : Com.Ok L c
  /-- Admissible inputs fit under the bound. -/
  inp : ∀ x ∈ D, ∀ v ∈ x, v < B x
  /-- On an admissible input the command computes `f`, within the cost
  and under the bound. The declared array lengths are chosen per input:
  an algorithm sizes its arrays by what it reads, and the compiled
  program does not represent them at all. -/
  run : ∀ x ∈ D, ∃ (ext : String → ℕ) (σ' : Env),
    Run (B x) c (initEnv ext x) σ' (K x) ∧ σ'.out = f x

/-- **The transfer theorem.** A program that solves a problem in IMP+
within cost `K` and values below `B` compiles to a machine program that
computes the same function within `T`, at every word length at which the
layout and the bound fit — provided `L.const` machine steps per unit of
IMP+ cost, plus the final `halt`, stay within `T`. -/
theorem computesInTime_of_solves {L : Layout} {c : Com} {D : Set (List ℕ)}
    {f : List ℕ → List ℕ} {B K T : List ℕ → ℕ} {w : ℕ}
    (h : Solves L c D f B K) (hfit : ∀ x ∈ D, L.FitsWords (B x) w)
    (hT : ∀ x ∈ D, L.const * K x + 1 ≤ T x) :
    ComputesInTime w (compileProgram L c) D f T := by
  intro x hx
  obtain ⟨ext, σ', ⟨k, hk, hbs⟩, hout⟩ := h.run x hx
  obtain ⟨t, ht, hrun⟩ := compileProgram_runsTo (hfit x hx) h.ok (h.inp x hx) hbs
  exact ⟨t, ht.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1).trans (hT x hx)), hout ▸ hrun⟩

end Lax808846Proofs.Transfer

end SourceModule82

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

-- Lax808846Proofs.Spec
section SourceModule84

/-!
Specifications: what a phase of a program does, as an object that
composes.

`Run` is a judgment about *one* pair of environments. A phase lemma
written directly in it has to be stated as an existential — "there are
`ρ'` and `K` with `Run B c ρ ρ' K` and `K ≤ 30` and these frame
conditions and this disjunction of cases" — and composing two of them is
`obtain` on the first, `obtain` on the second, and a hand-assembled
`refine` for the result. Every phase lemma in the repo has that shape,
and every use of one pays for it twice: once to take the existential
apart, once to put the successor back together.

`Spec B P c Q K` packages the same content as a *predicate on the
program*: from any state satisfying `P`, the command `c` runs to a state
standing in relation `Q` to it, at a cost of at most `K`. The
existential moves inside the definition, and with it the `obtain`s: two
phases compose by `Spec.seq`, which is a term, not a tactic block.

Three decisions are worth stating, since they are what make the
interface fit this repo rather than a textbook.

* **`Q` is relational.** A phase lemma says `ρ'.vars "ro" = ρ.vars "ro"
  + 1`, not `ρ'.vars "ro" = 7`; a postcondition that could not mention
  the initial environment would force every such statement through an
  auxiliary variable. So `Q : Env → Env → Prop`, initial environment
  first.
* **The cost is one number, an upper bound.** It rides in the `Run`,
  where it is already an upper bound, so `Spec.mono` is slack-taking and
  nothing else. Loops whose cost is amortized state their potential in
  the loop rule and export a constant, which is what the phase lemmas of
  the repo already do.
* **`B` is a parameter of the whole interface**, not an implicit
  argument recovered from the goal. `B` occurs in no hypothesis that
  determines it — a phase lemma with no `< B` side condition left it
  entirely undetermined and the caller had to write `(B := B)` by
  hand. In a `Spec` it is the first explicit argument.

The frame rule of `Frame.lean` enters through `Spec.frame`, which
strengthens any specification with the four frame conditions its command
allows, read off the syntax. A composed phase therefore never
re-establishes a frame condition: it inherits one for the `seq` it is.
-/

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp

variable {B : ℕ} {P P' : Env → Prop} {Q Q' R : Env → Env → Prop} {c d : Com} {K K' : ℕ}

/-- Using a specification: it is a function, so this is definitional,
but naming it keeps `Spec` opaque at the call sites that do not need to
know how it is built. -/
theorem Spec.run (h : Spec B P c Q K) {σ : Env} (hσ : P σ) :
    ∃ σ', Run B c σ σ' K ∧ Q σ σ' := h σ hσ

/-! ### The structural rules -/

/-- Slack in the cost. -/
theorem Spec.mono (h : Spec B P c Q K) (hK : K ≤ K') : Spec B P c Q K' := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ hσ
  exact ⟨σ', hr.mono hK, hq⟩

/-- **The rule of consequence**: strengthen the precondition, weaken the
postcondition, loosen the cost. The postcondition may be weakened using
the precondition, which is what a relational `Q` usually needs. -/
theorem Spec.conseq (h : Spec B P c Q K) (hP : ∀ σ, P' σ → P σ)
    (hQ : ∀ σ σ', P' σ → Q σ σ' → Q' σ σ') (hK : K ≤ K') : Spec B P' c Q' K' := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ (hP σ hσ)
  exact ⟨σ', hr.mono hK, hQ σ σ' hσ hq⟩

/-- Strengthening the precondition alone. -/
theorem Spec.pre (h : Spec B P c Q K) (hP : ∀ σ, P' σ → P σ) : Spec B P' c Q K :=
  h.conseq hP (fun _ _ _ hq => hq) le_rfl

/-- Weakening the postcondition alone. -/
theorem Spec.post (h : Spec B P c Q K) (hQ : ∀ σ σ', P σ → Q σ σ' → Q' σ σ') :
    Spec B P c Q' K :=
  h.conseq (fun _ hσ => hσ) hQ le_rfl

/-- **The frame rule.** Any specification also says that the command
left alone every scalar it cannot assign to, every array it cannot store
into, the input tape if it contains no `read`, and the output tape if it
contains no `write`. Nothing is asked of the caller: the four facts are
read off the syntax of `c` by `Frame.lean`, and a call site discharges
`y ∉ c.wvars` by `decide`.

This is what makes composition cheap. The `seq` of two phases inherits
the frame of the `seq`, so a phase that touches only the marks does not
have to re-establish anything about the stack. -/
theorem Spec.frame (h : Spec B P c Q K) :
    Spec B P c (fun σ σ' => Q σ σ' ∧
      (∀ y, y ∉ c.wvars → σ'.vars y = σ.vars y) ∧
      (∀ a, a ∉ c.warrs → σ'.arrs a = σ.arrs a) ∧
      (¬ c.reads → σ'.inp = σ.inp) ∧
      (c.NoWrite → σ'.out = σ.out)) K := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ hσ
  exact ⟨σ', hr, hq, fun y hy => hr.frame_var y hy, fun a ha => hr.frame_arr a ha,
    fun hc => hr.frame_inp hc, fun hc => hr.out_eq hc⟩

/-! ### The rules of the language -/

/-- An assignment, with the value named as a function of the state the
caller is in. -/
theorem Spec.assign {x : String} {e : Expr} {f : Env → ℕ}
    (h : ∀ σ, P σ → e.evalB B σ = some (f σ)) :
    Spec B P (.assign x e) (fun σ σ' => σ' = σ.setVar x (f σ)) (1 + e.size) :=
  fun σ hσ => ⟨_, Run.assign (h σ hσ), rfl⟩

/-! The two tape operations. Both are stated the way `assign` and
`store` are — the caller names what the operation moves as a function of
the state it is in — and both are relational in the tape they touch,
since a phase says how the tape it was handed *changed*, never what it
is. -/

/-- **Sequencing**, the rule the interface exists for. `hmid` says the
first phase lands in the second's precondition, `hpost` composes the two
relations into the one wanted; neither mentions a `Run`, and the result
is a term. -/
theorem Spec.seq (h : Spec B P c Q K) (h' : Spec B P' d Q' K')
    (hmid : ∀ σ σ', P σ → Q σ σ' → P' σ')
    (hpost : ∀ σ σ' σ'', P σ → Q σ σ' → Q' σ' σ'' → R σ σ'') :
    Spec B P (.seq c d) R (K + K') := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ hσ
  obtain ⟨σ'', hr', hq'⟩ := h' σ' (hmid σ σ' hσ hq)
  exact ⟨σ'', hr.seq hr', hpost σ σ' σ'' hσ hq hq'⟩

/-! ### The loop rules

`Run.while_potential` stays the primitive: its step obligation carries
an existential cost, which is exactly what an amortized loop needs and
what a `Spec`'s fixed `K` cannot express. What the rules here add is the
packaging — the loop's own cost, which depends on the state it starts
in, is discharged against `K` once, by the caller, at the top. -/

/-- **The loop, with a potential.** The step obligation is
`Run.while_potential`'s, unchanged. The conclusion is a `Spec`: the
caller bounds the potential at entry by `K` and never mentions it
again. -/
theorem Spec.while_potential {b : Cond} (I : Env → Prop) (Φ : Env → ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true →
      ∃ σ' K, Run B c σ σ' K ∧ I σ' ∧ 1 + b.size + K + Φ σ' ≤ Φ σ)
    (hPI : ∀ σ, P σ → I σ) (hK : ∀ σ, P σ → Φ σ + 1 + b.size ≤ K) :
    Spec B P (.while b c) (fun _ σ' => I σ' ∧ b.evalB B σ' = some false) K := by
  intro σ hσ
  obtain ⟨σ', K₀, hr, hI, hfalse, hpay⟩ := Run.while_potential I Φ hdef hstep (hPI σ hσ)
  exact ⟨σ', hr.mono (by have := hK σ hσ; omega), hI, hfalse⟩

/-! ### Reading a comparison of two scalars

The loop condition of every scan in the repo is `x < m` on two scalars.
These say what its truth and its falsity mean, which `Spec.forRange`
needs and which every hand-written loop proof was re-deriving. -/

/-- What the truth of `x < y` says. -/
theorem lt_of_condLt_true {B : ℕ} {x y : String} {ρ : Env}
    (h : (Cond.lt (.var x) (.var y)).evalB B ρ = some true) : ρ.vars x < ρ.vars y := by
  simp only [evalB_condLt_iff, evalB_var_iff] at h
  obtain ⟨a, b, ⟨rfl, -⟩, ⟨rfl, -⟩, hr⟩ := h
  simpa using hr.symm

/-- And what its falsity says. -/
theorem le_of_condLt_false {B : ℕ} {x y : String} {ρ : Env}
    (h : (Cond.lt (.var x) (.var y)).evalB B ρ = some false) : ρ.vars y ≤ ρ.vars x := by
  simp only [evalB_condLt_iff, evalB_var_iff] at h
  obtain ⟨a, b, ⟨rfl, -⟩, ⟨rfl, -⟩, hr⟩ := h
  have := hr.symm
  simp only [decide_eq_false_iff_not, not_lt] at this
  exact this

/-- **The counted scan**, `while x < m do c` where the body moves `x` up
by one and `m` holds `N` throughout. This is the shape of every flat
pass in the repo, and here it costs neither a potential nor a variant:
the caller owes a body specification and the two bounds `x ≤ N` and
`x, m < B` that the invariant already carries.

The postcondition is the one the caller wants after a scan — the
invariant, with the counter *at* the bound, rather than a failed
condition to be read again.

The two counter names and the cost are **explicit**, because nothing but
the conclusion determines them: a use whose result is consumed by an
`obtain` has no expected type, so with `x` and `m` implicit the
invariant's own hypotheses — `∀ σ, I σ → σ.vars x < B` — are asked to
elaborate against a metavariable and fail. `B`, `P` and `c` stay
implicit; the body specification determines all three. -/
theorem Spec.forRange (x m : String) (I : Env → Prop) (N Kb K : ℕ)
    (hxB : ∀ σ, I σ → σ.vars x < B) (hmB : ∀ σ, I σ → σ.vars m < B)
    (hm : ∀ σ, I σ → σ.vars m = N) (hxN : ∀ σ, I σ → σ.vars x ≤ N)
    (hbody : Spec B (fun σ => I σ ∧ σ.vars x < N) c
      (fun σ σ' => I σ' ∧ σ'.vars x = σ.vars x + 1) Kb)
    (hPI : ∀ σ, P σ → I σ) (hK : ∀ σ, P σ → (Kb + 4) * (N - σ.vars x) + 4 ≤ K) :
    Spec B P (.while (.lt (.var x) (.var m)) c) (fun _ σ' => I σ' ∧ σ'.vars x = N) K := by
  have hsize : (Cond.lt (Expr.var x) (Expr.var m)).size = 3 := by simp
  refine ((Spec.while_potential (b := .lt (.var x) (.var m)) (c := c) I
    (fun σ => (Kb + 4) * (N - σ.vars x))
    (fun σ hI => evalB_condLt_vars (hxB σ hI) (hmB σ hI)) ?_ hPI ?_).post ?_)
  · intro σ hI hv
    have hlt : σ.vars x < N := by
      have := lt_of_condLt_true hv
      rw [hm σ hI] at this
      exact this
    obtain ⟨σ', hr, hI', hx'⟩ := hbody σ ⟨hI, hlt⟩
    refine ⟨σ', Kb, hr, hI', ?_⟩
    show 1 + 3 + Kb + (Kb + 4) * (N - σ'.vars x) ≤ (Kb + 4) * (N - σ.vars x)
    have hdrop : N - σ'.vars x + 1 = N - σ.vars x := by rw [hx']; omega
    exact le_of_eq (by rw [← hdrop]; ring)
  · intro σ hσ
    show (Kb + 4) * (N - σ.vars x) + 1 + 3 ≤ K
    have h := hK σ hσ
    have hre : (Kb + 4) * (N - σ.vars x) + 1 + 3 = (Kb + 4) * (N - σ.vars x) + 4 := by ring
    rw [hre]
    exact h
  · intro σ σ' _ hq
    refine ⟨hq.1, ?_⟩
    have := le_of_condLt_false hq.2
    have h₁ := hm σ' hq.1
    have h₂ := hxN σ' hq.1
    omega

/-- **The counted scan from zero**, `x := 0; while x < m do c`, which is
what a flat pass over an array is actually written as: `Spec.forRange`
starts wherever the counter happens to stand, and every site in the repo
starts it at zero on the line before.

Nothing is asked about the initial state but that the invariant holds
once the counter has been zeroed — which is where a caller's "the array
is the right length and nothing of it is filled in yet" goes. The two
bounds `Spec.forRange` wants of the counter follow from `N < B` and the
invariant's own `x ≤ N` and `m = N`, so a counter phase owes neither;
and the cost is not a parameter but a *result*, `(Kb + 4) · N + 6`, the
loop's `(Kb + 4) · N + 4` plus the two the initialisation costs.

A caller whose precondition is not literally this one composes with
`Spec.pre`; there is deliberately no `P` and no `K` to be left
undetermined here. -/
theorem Spec.forRangeZero (x m : String) (I : Env → Prop) (N Kb : ℕ) (hNB : N < B)
    (hxN : ∀ σ, I σ → σ.vars x ≤ N) (hm : ∀ σ, I σ → σ.vars m = N)
    (hbody : Spec B (fun σ => I σ ∧ σ.vars x < N) c
      (fun σ σ' => I σ' ∧ σ'.vars x = σ.vars x + 1) Kb) :
    Spec B (fun σ => I (σ.setVar x 0))
      (.seq (.assign x (.lit 0)) (.while (.lt (.var x) (.var m)) c))
      (fun _ σ' => I σ' ∧ σ'.vars x = N) ((Kb + 4) * N + 6) := by
  intro σ hσ
  obtain ⟨σ', hrun, hI', hxN'⟩ :=
    (Spec.forRange x m I N Kb ((Kb + 4) * N + 4)
      (fun _ hτ => lt_of_le_of_lt (hxN _ hτ) hNB) (fun _ hτ => hm _ hτ ▸ hNB) hm hxN hbody
      (fun _ h => h)
      (fun _ _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) 4)).run hσ
  exact ⟨σ', (Run.seq (Run.assign (v := 0) (by simp; omega)) hrun).mono (by simp; omega),
    hI', hxN'⟩

end Lax808846Proofs.Reasoning

end SourceModule84

-- Lax808846Proofs.Tactic
section SourceModule85

/-!
`run_vcg`: symbolic execution of a concrete `Com`, as a tactic.

A straight-line block of IMP+ is proved by hand the same way every time.
Apply `Run.assign` or `Run.store`, exhibit the value of the expression
one subexpression at a time, prove each of those values below `B`, chain
the pieces with `Run.seq`, split on every `ite`, and finish with
`Run.mono` against the cost the statement announces. Done by hand, a
five-line block costs twenty lines of proof and a seven-line block
fifty. None of it is mathematics.

`run_vcg` does the walk. What is left for the reader is exactly the two
things the walk cannot know: what the block *computed* — one goal per
control-flow path, in the environment the path ends in — and, where the
precondition is not literally a hypothesis, why each value stayed below
the bound.

Three implementation decisions are what make it usable.

* **The derivation is a `have` chain, not one term.** Every atomic run
  and every combination is `assert`ed as a named hypothesis and the
  consumed pieces are cleared. A single nested `Run.seq`/`Run.ite`
  application over a chain of `setVar`-bound environments blows the whnf
  heartbeat limit — this was learned the hard way — and the chain also
  keeps the local context of the goals the user sees down to a single
  `Run`.
* **The value bound is discharged where it arises, or deferred.** Each
  `_ < B` obligation is tried with `omega`, then with `simp` followed by
  `omega`, against the precondition as it stands at that point of the
  walk. What neither closes is handed back as a goal, in the branch it
  came from, with that branch's case hypotheses in scope — which is what
  a bound like `ρ.vars "cnted" = 0 → ρ.vars "u" < ρ.vars "w" →
  ρ.vars "ro" + 1 < B` needs.
* **A branch's case hypothesis is inaccessible.** Splitting `ite`s
  generate `ρ.vars "cnted" = 0` and its negation; naming them would
  invent names the user has to guess and that shift when the program
  does. They are in scope for `simp_all`, `omega` and `‹_›`, and that is
  the whole interface.

The two tape operations are walked like the rest. A `write` is an
`assign` whose value lands on the output tape, and asks nothing beyond
the value bound evaluating its expression already owes. A `read` is the
one command that can fail to have a derivation at all — the tape may be
exhausted — so it owes `σ.inp ≠ []`, taken from the precondition the way
an array's range condition is, and names what it read by `headD` and
`tail` the way an array read is named by `getD`.

Loops are deliberately not walked: `Spec.while_potential`,
`Spec.while_count` and `Spec.forRange` want an invariant and a potential,
which is content and not bookkeeping. A loop enters a block the way any
already-proved phase does — `run_vcg [my_loop_spec]` steps over the
command the specification is about, owing its precondition and giving
back its postcondition. Handed nothing, the tactic stops at the loop
with an error naming it, rather than guessing.
-/

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp

/-! ### The rules the walk emits

The kit's own rules take their arguments implicitly, which is right for
a human and wrong for a metaprogram: an implicit that the premises do
not determine — the assigned variable of `Run.assign`, the untaken
branch of `Run.ite_true` — comes back as an unassigned metavariable. So
the walk emits these instead. They are the same rules with every
argument explicit and in a fixed order, plus the two conveniences a
symbolic execution wants: an operator's value in normal form (`m + n`,
not `Bop.add.apply m n`) and a condition's truth already decided. -/

namespace RunStep

/-! #### Evaluating an expression -/

theorem eval_lit (B n : ℕ) (σ : Env) (h : n < B) :
    (Expr.lit n).evalB B σ = some n := evalB_lit h

theorem eval_var (B : ℕ) (σ : Env) (x : String) (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := evalB_var h

/-- An array read, with the value named by `getD` rather than left as an
existential: the walk owes the range condition anyway, and `getD` is the
form every invariant in the repo reads an array in. -/
theorem eval_get (B : ℕ) (σ : Env) (a : String) (i : Expr) (k : ℕ)
    (hi : i.evalB B σ = some k) (hk : k < (σ.arrs a).length)
    (h : (σ.arrs a).getD k 0 < B) :
    (Expr.get a i).evalB B σ = some ((σ.arrs a).getD k 0) := by
  refine evalB_get hi ?_ h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem eval_add (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m + n < B) :
    (Expr.bin .add e f).evalB B σ = some (m + n) := evalB_bin he hf h

theorem eval_sub (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m - n < B) :
    (Expr.bin .sub e f).evalB B σ = some (m - n) := evalB_bin he hf h

theorem eval_mul (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m * n < B) :
    (Expr.bin .mul e f).evalB B σ = some (m * n) := evalB_bin he hf h

theorem eval_shiftl (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m * 2 ^ n < B) :
    (Expr.bin .shiftl e f).evalB B σ = some (m * 2 ^ n) := evalB_bin he hf h

/-! #### Deciding a condition

The walk splits on the *arithmetic* proposition, not on the `Bool` the
semantics returns, so that the hypothesis the user is left with is
`ρ.vars "cnted" = 0` and not `(Cond.eq _ _).evalB B ρ = some true`. -/

theorem cond_eq_true (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m = n) :
    (Cond.eq e f).evalB B σ = some true := by
  rw [evalB_condEq he hf, h]; simp

theorem cond_eq_false (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : ¬ m = n) :
    (Cond.eq e f).evalB B σ = some false := by
  rw [evalB_condEq he hf]; simp [h]

theorem cond_lt_true (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m < n) :
    (Cond.lt e f).evalB B σ = some true := by
  rw [evalB_condLt he hf]; simp [h]

theorem cond_lt_false (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : ¬ m < n) :
    (Cond.lt e f).evalB B σ = some false := by
  rw [evalB_condLt he hf]; simp [h]

/-! #### Running a command -/

theorem skip (B : ℕ) (σ : Env) : Run B .skip σ σ 1 := Run.skip

theorem assign (B : ℕ) (σ : Env) (x : String) (e : Expr) (v : ℕ)
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := Run.assign h

theorem store (B : ℕ) (σ : Env) (a : String) (i e : Expr) (idx v : ℕ)
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) := Run.store hi he hidx

/-- **A read**, with the head of the tape and what is left of it named
by `headD` and `tail` rather than left as an existential — the same
choice `eval_get` makes, and for the same reason: the walk owes the side
condition anyway, and a hypothesis about the tape is then an equation
between two concrete lists. The side condition is that the tape is not
exhausted; a read from an exhausted tape has no derivation at all, so
this is the one command whose *definedness* the precondition has to
carry. -/
theorem read (B : ℕ) (σ : Env) (x : String) (h : σ.inp ≠ []) :
    Run B (.read x) σ { σ.setVar x (σ.inp.headD 0) with inp := σ.inp.tail } 1 := by
  refine Run.read (v := σ.inp.headD 0) (rest := σ.inp.tail) ?_
  cases hl : σ.inp with
  | nil => exact absurd hl h
  | cons v rest => simp

theorem seq (B : ℕ) (c d : Com) (σ σ' σ'' : Env) (K K' : ℕ)
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') :
    Run B (.seq c d) σ σ'' (K + K') := h.seq h'

/-! #### A specification that covers a prefix of a block

Program text is right-nested: `a; (b; (c; d))`. So a specification about
*two* commands is about no node of a three-command block — it is about
`.seq a b`, which the block does not contain — and a walk that can only
match a whole node or a suffix cannot use it. `Csr.loadRow_spec` is
exactly that specification, and the block it was written for opens with
a command of its own.

`SeqSplit p r w` says that the block `w` runs the commands of `p`, in
order, and then `r`; `seq_split` is the `seq` rule for that
decomposition. Inverting a `seq` is what makes it work, and `Run` is not
an inductive — it is a cost bound over `BigStepB` — so the inversion
happens at the level the semantics is defined on. -/

theorem ite_true (B : ℕ) (b : Cond) (c d : Com) (σ σ' : Env) (K : ℕ)
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := Run.ite_true hb h

theorem ite_false (B : ℕ) (b : Cond) (c d : Com) (σ σ' : Env) (K : ℕ)
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := Run.ite_false hb h

theorem mono (B : ℕ) (c : Com) (σ σ' : Env) (K K' : ℕ)
    (h : Run B c σ σ' K) (hK : K ≤ K') : Run B c σ σ' K' := h.mono hK

end RunStep

/-! ### The walk -/

/-! #### Blocks as lists of commands

What a prefix match needs: the commands of a right-nested block in
order, the block back from a nonempty list of them, and the `SeqSplit`
derivation that says a given prefix of the list is followed by the rest.
All three are syntax, so they are `Lean.Expr` surgery and no `MVarId` is
involved beyond reading the local context. -/

/-! ### Recognizing the goal

Two shapes are accepted. `Spec B P c Q K` is the interface of `Spec.lean`
and is what a new phase lemma is stated in; the walk introduces the
initial state and takes the precondition apart, so that its conjuncts are
in scope for the value-bound obligations. `∃ σ' K', Run B c σ σ' K' ∧
K' ≤ K ∧ Q σ σ'` is the shape every phase lemma written before `Spec.lean`
has, and is accepted so that the tactic can be pointed at one without
restating it. -/

/-! ### Worked examples

Small kit-local programs, so that the kit documents its own tactic. Each
is the whole proof: the tactic, and one combinator for what it leaves. -/

/-! A sub-program the walk must not unfold — a loop, or a phase already
proved — enters as one step, by handing `run_vcg` its specification. The
precondition of the specification becomes an obligation and its
postcondition a hypothesis; the walk resumes in the state it leaves. -/

end Lax808846Proofs.Reasoning

end SourceModule85


-- Lax689794Proofs.Fun.VMRamTop
section SourceModule86

/-! ### `Lax689794Proofs.Fun.VMDefs` -/

section

/-!
# the virtual machine for the fragment F — instruction set, pure small-step semantics

A stack machine over a cons-cell heap.  Everything here is *pure* (lists and naturals); the IMP+ interpreter
of V2 implements `Prog.step`, with the following abstraction dictionary (documented for V2):

* `code`/`ft`      : the arrays `OP`/`OA` (op code and operand) and the function-entry table `FT`; `len` = code length;
* `stk`            : the value stack `STK`, **top first** (array bottom = list end; `sp = stk.length`);
* `ret`            : the return stack `RET`, top first, entries `(return pc, saved stack height)`;
* `heap`           : the cons heap, **bottom first**, cell `p` is `(HA[p], HB[p])`, `hp = heap.length`; append-only;
* a machine word is a natural; a *number* `n < B` is represented by the word `n`, a *pair* stored in cell `p`
  by the word `B + p` (`Rep` below).  `B = P.B` is a register of the machine.

Instructions: `lit n` pushes `n`; `var i` pushes a copy of the stack cell at depth `i` (0 = top); the binary
operations pop `b` (top) then `a` and push `op a b`; `cons` allocates; `fst`/`snd`/`isNat` inspect; `jz k`/`jmp k`
are *relative* forward jumps (`pc + 1 + k`); `slide` drops the cell under the top; `call n` pops a function id
`f`, pushes the frame `(pc + 1, stack height without the `n` argument cells)` and jumps to `ft f`; `ret` returns
the top value, discarding the callee's frame down to the saved height.
-/

namespace Lax689794Proofs.Fun.VM

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The instruction set (17 instructions; each carries at most one natural operand). -/
inductive Instr where
  | lit (n : ℕ) | var (i : ℕ)
  | add | sub | mul | lt | eq
  | cons | fst | snd | isNat
  | jz (k : ℕ) | jmp (k : ℕ) | slide
  | call (n : ℕ) | ret | halt
  deriving DecidableEq

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A machine program: code array (default `halt` outside), function-entry table, code length, tag bound `B`. -/
structure Prog where
  code : ℕ → Instr
  ft : ℕ → ℕ
  len : ℕ
  B : ℕ

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Machine state: pc, value stack (top first), return stack (top first), heap (bottom first, append-only). -/
structure St where
  pc : ℕ
  stk : List ℕ
  ret : List (ℕ × ℕ)
  heap : List (ℕ × ℕ)

/-- One step; `none` = halted (`halt`) or stuck. -/
def Prog.step (P : Prog) (s : St) : Option St :=
  match P.code s.pc with
  | .lit n => some { s with pc := s.pc + 1, stk := n :: s.stk }
  | .var i =>
    match s.stk[i]? with
    | some w => some { s with pc := s.pc + 1, stk := w :: s.stk }
    | none => none
  | .add =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (a + b) :: r }
    | _ => none
  | .sub =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (a - b) :: r }
    | _ => none
  | .mul =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (a * b) :: r }
    | _ => none
  | .lt =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (if a < b then 1 else 0) :: r }
    | _ => none
  | .eq =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (if a = b then 1 else 0) :: r }
    | _ => none
  | .cons =>
    match s.stk with
    | b :: a :: r =>
      some { s with pc := s.pc + 1, stk := (P.B + s.heap.length) :: r, heap := s.heap ++ [(a, b)] }
    | _ => none
  | .fst =>
    match s.stk with
    | w :: r =>
      if P.B ≤ w then
        match s.heap[w - P.B]? with
        | some c => some { s with pc := s.pc + 1, stk := c.1 :: r }
        | none => none
      else none
    | _ => none
  | .snd =>
    match s.stk with
    | w :: r =>
      if P.B ≤ w then
        match s.heap[w - P.B]? with
        | some c => some { s with pc := s.pc + 1, stk := c.2 :: r }
        | none => none
      else none
    | _ => none
  | .isNat =>
    match s.stk with
    | w :: r => some { s with pc := s.pc + 1, stk := (if w < P.B then 1 else 0) :: r }
    | _ => none
  | .jz k =>
    match s.stk with
    | w :: r => some { s with pc := if w = 0 then s.pc + 1 + k else s.pc + 1, stk := r }
    | _ => none
  | .jmp k => some { s with pc := s.pc + 1 + k }
  | .slide =>
    match s.stk with
    | v :: _ :: r => some { s with pc := s.pc + 1, stk := v :: r }
    | _ => none
  | .call n =>
    match s.stk with
    | f :: r => some { s with pc := P.ft f, stk := r, ret := (s.pc + 1, r.length - n) :: s.ret }
    | _ => none
  | .ret =>
    match s.stk, s.ret with
    | w :: r, (pc', h) :: rs => some { s with pc := pc', stk := w :: r.drop (r.length - h), ret := rs }
    | _, _ => none
  | .halt => none

/-! ## Word-size accounting -/

/-- Every machine natural of the state (pc, all words on the stacks and in the heap, all lengths) is `≤ W`. -/
structure St.Bd (W : ℕ) (s : St) : Prop where
  pc : s.pc ≤ W
  stkLen : s.stk.length ≤ W
  stk : ∀ w ∈ s.stk, w ≤ W
  retLen : s.ret.length ≤ W
  ret : ∀ p ∈ s.ret, p.1 ≤ W ∧ p.2 ≤ W
  heapLen : s.heap.length ≤ W
  heap : ∀ p ∈ s.heap, p.1 ≤ W ∧ p.2 ≤ W

theorem St.Bd.mono {W W' : ℕ} {s : St} (h : s.Bd W) (hW : W ≤ W') : s.Bd W' :=
  ⟨Nat.le_trans h.pc hW, Nat.le_trans h.stkLen hW, fun w hw => Nat.le_trans (h.stk w hw) hW, Nat.le_trans h.retLen hW,
    fun p hp => ⟨Nat.le_trans (h.ret p hp).1 hW, Nat.le_trans (h.ret p hp).2 hW⟩, Nat.le_trans h.heapLen hW,
    fun p hp => ⟨Nat.le_trans (h.heap p hp).1 hW, Nat.le_trans (h.heap p hp).2 hW⟩⟩

/-- `n` steps of the machine, every state along the run (including both ends) satisfying `Bd W`. -/
inductive StepsB (P : Prog) (W : ℕ) : ℕ → St → St → Prop
  | refl {s : St} : s.Bd W → StepsB P W 0 s s
  | step {s s' s'' : St} {n : ℕ} : s.Bd W → P.step s = some s' → StepsB P W n s' s'' →
      StepsB P W (n + 1) s s''

theorem StepsB.trans {P : Prog} {W : ℕ} {n m : ℕ} {s s' s'' : St} (h₁ : StepsB P W n s s')
    (h₂ : StepsB P W m s' s'') : StepsB P W (n + m) s s'' := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hb hs _ ih =>
    have := StepsB.step hb hs (ih h₂)
    convert this using 1; omega

theorem StepsB.one {P : Prog} {W : ℕ} {s s' : St} (h : s.Bd W) (hs : P.step s = some s') (h' : s'.Bd W) :
    StepsB P W 1 s s' := StepsB.step h hs (StepsB.refl h')

theorem StepsB.bd_start {P : Prog} {W n : ℕ} {s s' : St} (h : StepsB P W n s s') : s.Bd W := by
  cases h <;> assumption

theorem StepsB.bd_end {P : Prog} {W n : ℕ} {s s' : St} (h : StepsB P W n s s') : s'.Bd W := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

/-! ## Heap representation of values (monotone under the append-only heap) -/

/-- Heap extension: `H'` is `H` with cells appended. -/
def HExt (H H' : List (ℕ × ℕ)) : Prop := ∃ t, H' = H ++ t

theorem HExt.refl (H : List (ℕ × ℕ)) : HExt H H := ⟨[], by simp⟩

theorem HExt.trans {H₁ H₂ H₃ : List (ℕ × ℕ)} (h₁ : HExt H₁ H₂) (h₂ : HExt H₂ H₃) : HExt H₁ H₃ := by
  obtain ⟨a, rfl⟩ := h₁; obtain ⟨b, rfl⟩ := h₂; exact ⟨a ++ b, by simp⟩

theorem HExt.getElem? {H H' : List (ℕ × ℕ)} (h : HExt H H') {p : ℕ} {c : ℕ × ℕ} (hp : H[p]? = some c) :
    H'[p]? = some c := by
  obtain ⟨t, rfl⟩ := h
  have : p < H.length := (List.getElem?_eq_some_iff.mp hp).1
  rw [List.getElem?_append_left this]; exact hp

theorem HExt.snoc (H : List (ℕ × ℕ)) (c : ℕ × ℕ) : HExt H (H ++ [c]) := ⟨[c], rfl⟩

/-- The word `w` represents the value `v` in the heap `H` (tree-shaped; sharing is allowed but not assumed):
a number `n < B` is the word `n`, a pair is a pointer `B + p` to the cell `p`. -/
inductive Rep (B : ℕ) (H : List (ℕ × ℕ)) : ℕ → Val → Prop
  | nat {n : ℕ} : n < B → Rep B H n (.nat n)
  | cons {p a b : ℕ} {u v : Val} : H[p]? = some (a, b) → Rep B H a u → Rep B H b v →
      Rep B H (B + p) (.cons u v)

/-- Lists of words representing lists of values. -/
inductive RepL (B : ℕ) (H : List (ℕ × ℕ)) : List ℕ → List Val → Prop
  | nil : RepL B H [] []
  | cons {w : ℕ} {v : Val} {ws vs} : Rep B H w v → RepL B H ws vs → RepL B H (w :: ws) (v :: vs)

theorem Rep.mono {B : ℕ} {H H' : List (ℕ × ℕ)} (hH : HExt H H') {w : ℕ} {v : Val} (h : Rep B H w v) :
    Rep B H' w v := by
  induction h with
  | nat hn => exact .nat hn
  | cons hp _ _ ih₁ ih₂ => exact .cons (hH.getElem? hp) ih₁ ih₂

theorem RepL.mono {B : ℕ} {H H' : List (ℕ × ℕ)} (hH : HExt H H') {ws : List ℕ} {vs : List Val}
    (h : RepL B H ws vs) : RepL B H' ws vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono hH) ih

theorem RepL.length_eq {B : ℕ} {H : List (ℕ × ℕ)} {ws : List ℕ} {vs : List Val} (h : RepL B H ws vs) :
    ws.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem RepL.get {B : ℕ} {H : List (ℕ × ℕ)} {ws : List ℕ} {vs : List Val} (h : RepL B H ws vs) {i : ℕ}
    {x : Val} (hi : vs[i]? = some x) : ∃ w, ws[i]? = some w ∧ Rep B H w x := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hw _ ih =>
    cases i with
    | zero => simp at hi ⊢; subst hi; exact hw
    | succ i => simp at hi ⊢; exact ih hi

theorem Rep.nat_inv {B : ℕ} {H : List (ℕ × ℕ)} {w n : ℕ} (h : Rep B H w (.nat n)) : w = n ∧ n < B := by
  cases h with
  | nat hn => exact ⟨rfl, hn⟩

theorem Rep.cons_inv {B : ℕ} {H : List (ℕ × ℕ)} {w : ℕ} {u v : Val} (h : Rep B H w (.cons u v)) :
    ∃ p a b, w = B + p ∧ H[p]? = some (a, b) ∧ Rep B H a u ∧ Rep B H b v := by
  cases h with
  | cons hp h₁ h₂ => exact ⟨_, _, _, rfl, hp, h₁, h₂⟩

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMRamDefs` -/

section

/-!
# the IMP+ interpreter of the VM — layout, blocks, abstraction relation

The interpreter is one IMP+ command `vmLoop = while run = 1 do (fetch; dispatch)`.  Its data:

*Scalars* `pc sp rp hp B run op oa t1 t2`.
*Arrays* (all of length `W + 1`, where `W` is the word bound of `StepsB`):

| array          | contents                                                                                |
|----------------|-----------------------------------------------------------------------------------------|
| `OP`, `OA`     | opcode (`opc`) and operand (`opa`) of `P.code i`, `i ≤ W`   (`halt` = `(0,0)`: unloaded cells are `halt`) |
| `FT`           | `P.ft f` for `f ≤ W`                                                                    |
| `STK`          | value stack, **bottom first**: `STK[0..sp)` = `s.stk.reverse`, `sp = s.stk.length`         |
| `RETPC`,`RETH` | return stack, bottom first, `rp = s.ret.length`                                          |
| `HA`,`HB`      | heap: `HA[p]`, `HB[p]` are the car/cdr of cell `p`, `hp = s.heap.length`; cells `≥ hp` are garbage |

`B` holds the VM's tag bound `P.B`.  Every operand of the code must be `< Bi` (`Cst.opa_lt`): the fetch reads
`OA[pc]` into a scalar, and every value of an IMP+ run must stay below the bound `Bi ≥ W + 18`.  `Abs P W s σ` is the (garbage-tolerant) representation relation of the
dynamic part; `Cst P W Bi σ` the never-changing part.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## Opcodes -/

/-- Opcode of an instruction; `halt = 0`, so unloaded (all-zero) cells of the code arrays are `halt`. -/
def opc : Instr → ℕ
  | .halt => 0 | .lit _ => 1 | .var _ => 2 | .add => 3 | .sub => 4 | .mul => 5 | .lt => 6 | .eq => 7
  | .cons => 8 | .fst => 9 | .snd => 10 | .isNat => 11 | .jz _ => 12 | .jmp _ => 13 | .slide => 14
  | .call _ => 15 | .ret => 16

/-- Operand of an instruction (`0` if none). -/
def opa : Instr → ℕ
  | .lit n => n | .var i => i | .jz k => k | .jmp k => k | .call n => n | _ => 0

/-! ## Prefix representation of a list by an array -/

/-- The list `l` is stored at the beginning of the array `a` (later cells are unconstrained). -/
def Pfx (l a : List ℕ) : Prop := ∀ j, j < l.length → a[j]? = l[j]?

theorem Pfx.nil (a : List ℕ) : Pfx [] a := fun j hj => by simp at hj

theorem Pfx.left {l m a : List ℕ} (h : Pfx (l ++ m) a) : Pfx l a := by
  intro j hj
  have := h j (by simp; omega)
  rwa [List.getElem?_append_left hj] at this

theorem Pfx.get {l a : List ℕ} (h : Pfx l a) {j x : ℕ} (hj : l[j]? = some x) : a[j]? = some x := by
  have hlt : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [h j hlt]; exact hj

/-- Overwrite position `k = |l|` of an array whose prefix is `l ++ m`: the prefix becomes `l ++ [v]`. -/
theorem Pfx.write {l m a : List ℕ} (h : Pfx (l ++ m) a) {k : ℕ} (hk : k = l.length) (hlt : k < a.length)
    (v : ℕ) : Pfx (l ++ [v]) (a.set k v) := by
  subst hk
  intro j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  rw [List.getElem?_set]
  by_cases hjk : j = l.length
  · subst hjk
    simp [hlt]
  · have hjl : j < l.length := by omega
    rw [if_neg (Ne.symm hjk)]
    have := h j (by simp; omega)
    rw [List.getElem?_append_left hjl] at this
    rw [this, List.getElem?_append_left hjl]

theorem Pfx.push {l a : List ℕ} (h : Pfx l a) {k : ℕ} (hk : k = l.length) (hlt : k < a.length) (v : ℕ) :
    Pfx (l ++ [v]) (a.set k v) :=
  Pfx.write (m := []) (by simpa using h) hk hlt v

/-- A value at depth `i` of the (top-first) stack `l` sits at position `|l| - 1 - i` of the array. -/
theorem Pfx.getTop {l a : List ℕ} (h : Pfx l.reverse a) {i x : ℕ} (hi : l[i]? = some x) :
    a[l.length - 1 - i]? = some x := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  apply h.get
  rw [List.getElem?_reverse (by omega)]
  have : l.length - 1 - (l.length - 1 - i) = i := by omega
  rw [this]; exact hi

/-! ## The abstraction relation -/

/-- The dynamic part: the machine state `s` is represented by the environment `σ`. -/
structure Abs (s : St) (σ : Env) : Prop where
  pc : σ.vars "pc" = s.pc
  sp : σ.vars "sp" = s.stk.length
  rp : σ.vars "rp" = s.ret.length
  hp : σ.vars "hp" = s.heap.length
  stk : Pfx s.stk.reverse (σ.arrs "STK")
  rpc : Pfx (s.ret.reverse.map Prod.fst) (σ.arrs "RETPC")
  rh : Pfx (s.ret.reverse.map Prod.snd) (σ.arrs "RETH")
  ha : Pfx (s.heap.map Prod.fst) (σ.arrs "HA")
  hb : Pfx (s.heap.map Prod.snd) (σ.arrs "HB")

/-- The names of the eight arrays. -/
def arrNames : List String := ["OP", "OA", "FT", "STK", "RETPC", "RETH", "HA", "HB"]

/-- The constant part: program, tag bound, array lengths; `W` is the word bound, `Bi` the IMP+ bound. -/
structure Cst (P : Prog) (W Bi : ℕ) (σ : Env) : Prop where
  tb : σ.vars "B" = P.B
  op : ∀ i, i ≤ W → (σ.arrs "OP")[i]? = some (opc (P.code i))
  oa : ∀ i, i ≤ W → (σ.arrs "OA")[i]? = some (opa (P.code i))
  ft : ∀ f, f ≤ W → (σ.arrs "FT")[f]? = some (P.ft f)
  opa_lt : ∀ i, i ≤ W → opa (P.code i) < Bi
  len : ∀ a ∈ arrNames, (σ.arrs a).length = W + 1
  bW : P.B ≤ W
  bi : W + 18 ≤ Bi

/-- What a fetch leaves for the instruction `i`. -/
structure Fetched (σ : Env) (i : Instr) : Prop where
  oa : σ.vars "oa" = opa i

/-! ## The blocks -/

abbrev V (s : String) : Expr := .var s

abbrev L (n : ℕ) : Expr := .lit n

abbrev G (a : String) (e : Expr) : Expr := .get a e

abbrev pl (e f : Expr) : Expr := .bin .add e f

abbrev mi (e f : Expr) : Expr := .bin .sub e f

abbrev ml (e f : Expr) : Expr := .bin .mul e f

/-- Stack cell `sp - 1` (top) and `sp - 2` (second). -/
abbrev tp : Expr := mi (V "sp") (L 1)

abbrev nx : Expr := mi (V "sp") (L 2)

abbrev incPc : Com := .assign "pc" (pl (V "pc") (L 1))

abbrev decSp : Com := .assign "sp" (mi (V "sp") (L 1))

abbrev incSp : Com := .assign "sp" (pl (V "sp") (L 1))

def bHalt : Com := .assign "run" (L 0)

def bLit : Com := .seq (.store "STK" (V "sp") (V "oa")) (.seq incSp incPc)

def bVar : Com :=
  .seq (.store "STK" (V "sp") (G "STK" (mi tp (V "oa")))) (.seq incSp incPc)

/-- `add`, `sub`, `mul`: `op` applied to the second (left) and top (right) cell. -/
def bBin (o : Bop) : Com :=
  .seq (.store "STK" nx (.bin o (G "STK" nx) (G "STK" tp))) (.seq decSp incPc)

def bLt : Com :=
  .seq (.ite (.lt (G "STK" nx) (G "STK" tp)) (.store "STK" nx (L 1)) (.store "STK" nx (L 0)))
    (.seq decSp incPc)

def bEq : Com :=
  .seq (.ite (.eq (G "STK" nx) (G "STK" tp)) (.store "STK" nx (L 1)) (.store "STK" nx (L 0)))
    (.seq decSp incPc)

def bCons : Com :=
  .seq (.store "HA" (V "hp") (G "STK" nx))
    (.seq (.store "HB" (V "hp") (G "STK" tp))
      (.seq (.store "STK" nx (pl (V "B") (V "hp")))
        (.seq (.assign "hp" (pl (V "hp") (L 1))) (.seq decSp incPc))))

def bFst : Com := .seq (.store "STK" tp (G "HA" (mi (G "STK" tp) (V "B")))) incPc

def bSnd : Com := .seq (.store "STK" tp (G "HB" (mi (G "STK" tp) (V "B")))) incPc

def bIsNat : Com :=
  .seq (.ite (.lt (G "STK" tp) (V "B")) (.store "STK" tp (L 1)) (.store "STK" tp (L 0))) incPc

def bJz : Com :=
  .seq (.ite (.eq (G "STK" tp) (L 0)) (.assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))) incPc) decSp

def bJmp : Com := .assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))

def bSlide : Com := .seq (.store "STK" nx (G "STK" tp)) (.seq decSp incPc)

def bCall : Com :=
  .seq (.assign "t1" (G "STK" tp))
    (.seq decSp
      (.seq (.store "RETPC" (V "rp") (pl (V "pc") (L 1)))
        (.seq (.store "RETH" (V "rp") (mi (V "sp") (V "oa")))
          (.seq (.assign "rp" (pl (V "rp") (L 1))) (.assign "pc" (G "FT" (V "t1")))))))

def bRet : Com :=
  .seq (.assign "t1" (G "STK" tp))
    (.seq (.assign "t2" (G "RETH" (mi (V "rp") (L 1))))
      (.seq (.assign "pc" (G "RETPC" (mi (V "rp") (L 1))))
        (.seq (.assign "rp" (mi (V "rp") (L 1)))
          (.seq (.ite (.lt (V "t2") tp) .skip (.assign "t2" tp))
            (.seq (.store "STK" (V "t2") (V "t1")) (.assign "sp" (pl (V "t2") (L 1))))))))

/-- Fetch the opcode and the operand of the instruction at `pc`. -/
def bFetch : Com := .seq (.assign "op" (G "OP" (V "pc"))) (.assign "oa" (G "OA" (V "pc")))

/-- The block of the opcode `j` (`16`, `ret`, is the default). -/
def blkOp : ℕ → Com
  | 0 => bHalt | 1 => bLit | 2 => bVar | 3 => bBin .add | 4 => bBin .sub | 5 => bBin .mul
  | 6 => bLt | 7 => bEq | 8 => bCons | 9 => bFst | 10 => bSnd | 11 => bIsNat | 12 => bJz
  | 13 => bJmp | 14 => bSlide | 15 => bCall | _ => bRet

/-- The dispatch chain `if op = k then blk k else if op = k+1 then … else blk (k+f)`. -/
def dispatchFrom : ℕ → ℕ → Com
  | k, 0 => blkOp k
  | k, f + 1 => .ite (.eq (V "op") (L k)) (blkOp k) (dispatchFrom (k + 1) f)

/-- The dispatcher over the opcodes `0 … 16`. -/
def bDispatch : Com := dispatchFrom 0 16

/-- One turn of the interpreter. -/
def bBody : Com := .seq bFetch bDispatch

/-- The interpreter: run while the machine runs. -/
def vmLoop : Com := .while (.eq (V "run") (L 1)) bBody

/-! ## The layout -/

/-- The layout of the interpreter: 10 scalars, 8 arrays, 8 temporaries (all expressions are shallow). -/
def Lvm : Layout where
  scalars := ["pc", "sp", "rp", "hp", "B", "run", "op", "oa", "t1", "t2"]
  arrays := arrNames
  temps := 8

/-! ## Frame facts -/

theorem bigStepB_len_arr {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    ∀ a, (σ'.arrs a).length = (σ.arrs a).length := by
  induction h with
  | skip => intro a; rfl
  | assign _ => intro a; rfl
  | store _ _ _ => intro a; exact length_arrs_setArr _ _ _ _ _
  | seq _ _ ih ih' => intro a; rw [ih', ih]
  | ite_true _ _ ih => exact ih
  | ite_false _ _ ih => exact ih
  | while_true _ _ _ ih ih' => intro a; rw [ih', ih]
  | while_false _ => intro a; rfl
  | read _ => intro a; rfl
  | write _ => intro a; rfl

theorem run_len_arr {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K) (a : String) :
    (σ'.arrs a).length = (σ.arrs a).length := by
  obtain ⟨k, _, hb⟩ := h
  exact bigStepB_len_arr hb a

/-- The constants survive a run of a command that does not write `B`, `OP`, `OA`, `FT`. -/
theorem Cst.of_run {P : Prog} {W Bi : ℕ} {σ σ' : Env} {c : Com} {K : ℕ} (hC : Cst P W Bi σ)
    (hr : Run Bi c σ σ' K) (h1 : "B" ∉ c.wvars) (h2 : "OP" ∉ c.warrs) (h3 : "OA" ∉ c.warrs)
    (h4 : "FT" ∉ c.warrs) : Cst P W Bi σ' where
  tb := by rw [hr.frame_var _ h1]; exact hC.tb
  op := fun i hi => by rw [hr.frame_arr _ h2]; exact hC.op i hi
  oa := fun i hi => by rw [hr.frame_arr _ h3]; exact hC.oa i hi
  ft := fun f hf => by rw [hr.frame_arr _ h4]; exact hC.ft f hf
  opa_lt := hC.opa_lt
  len := fun a ha => by rw [run_len_arr hr]; exact hC.len a ha
  bW := hC.bW
  bi := hC.bi

/-- The blocks never write these. -/
abbrev Frames (c : Com) : Prop :=
  "B" ∉ c.wvars ∧ "run" ∉ c.wvars ∧ "OP" ∉ c.warrs ∧ "OA" ∉ c.warrs ∧ "FT" ∉ c.warrs

/-- `blk` refines the instruction `i`: on a represented state whose one step (with all words `≤ W`)
is `s → s'`, it runs at cost `≤ K`, represents `s'`, and keeps the constants and the flag `run`. -/
def Refines (blk : Com) (K : ℕ) (i : Instr) : Prop :=
  ∀ (P : Prog) (W Bi : ℕ) (s s' : St) (σ : Env), Abs s σ → Cst P W Bi σ → s.Bd W → s'.Bd W →
    P.code s.pc = i → P.step s = some s' → Fetched σ i →
    ∃ σ', Run Bi blk σ σ' K ∧ Abs s' σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = σ.vars "run"

/-- The same without the frame conclusions, which are obtained from the syntax of the block. -/
def Core (blk : Com) (K : ℕ) (i : Instr) : Prop :=
  ∀ (P : Prog) (W Bi : ℕ) (s s' : St) (σ : Env), Abs s σ → Cst P W Bi σ → s.Bd W → s'.Bd W →
    P.code s.pc = i → P.step s = some s' → Fetched σ i →
    ∃ σ', Run Bi blk σ σ' K ∧ Abs s' σ'

theorem Core.refines {blk : Com} {K : ℕ} {i : Instr} (h : Core blk K i) (hF : Frames blk) :
    Refines blk K i := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨σ', hr, hA'⟩ := h P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  exact ⟨σ', hr, hA', hC.of_run hr h1 h3 h4 h5, hr.frame_var _ h2⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamOps1` -/

section

/-!
# one-step lemmas, part 1 — inversion of `Prog.step` and the stack instructions

`lit`, `var`, `add`, `sub`, `mul`, `lt`, `eq`, `slide`.  Every lemma has the shape `Core blk 40 i`
(`Run` at cost `≤ 40`, `Abs` of the successor); the frame conclusions of `Refines` come from `Frames`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## Inversion of `Prog.step` -/

theorem inv_lit {P : Prog} {s s' : St} {n : ℕ} (hc : P.code s.pc = .lit n) (h : P.step s = some s') :
    s' = { s with pc := s.pc + 1, stk := n :: s.stk } := by
  simp only [Prog.step, hc] at h
  exact (Option.some.inj h).symm

theorem inv_var {P : Prog} {s s' : St} {i : ℕ} (hc : P.code s.pc = .var i) (h : P.step s = some s') :
    ∃ w, s.stk[i]? = some w ∧ s' = { s with pc := s.pc + 1, stk := w :: s.stk } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w hw; exact ⟨w, hw, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_add {P : Prog} {s s' : St} (hc : P.code s.pc = .add) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧ s' = { s with pc := s.pc + 1, stk := (a + b) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_sub {P : Prog} {s s' : St} (hc : P.code s.pc = .sub) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧ s' = { s with pc := s.pc + 1, stk := (a - b) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_mul {P : Prog} {s s' : St} (hc : P.code s.pc = .mul) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧ s' = { s with pc := s.pc + 1, stk := (a * b) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_lt {P : Prog} {s s' : St} (hc : P.code s.pc = .lt) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧
      s' = { s with pc := s.pc + 1, stk := (if a < b then 1 else 0) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_eq {P : Prog} {s s' : St} (hc : P.code s.pc = .eq) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧
      s' = { s with pc := s.pc + 1, stk := (if a = b then 1 else 0) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_slide {P : Prog} {s s' : St} (hc : P.code s.pc = .slide) (h : P.step s = some s') :
    ∃ v u r, s.stk = v :: u :: r ∧ s' = { s with pc := s.pc + 1, stk := v :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i v u r hst; exact ⟨v, u, r, hst, (Option.some.inj h).symm⟩
  · simp at h

/-! ## Reading the stack -/

theorem stk_get {s : St} {σ : Env} (hA : Abs s σ) {i x : ℕ} (hi : s.stk[i]? = some x) :
    (σ.arrs "STK").getD (σ.vars "sp" - 1 - i) 0 = x := by
  rw [hA.sp, List.getD_eq_getElem?_getD, hA.stk.getTop hi]; rfl

theorem stk_top {s : St} {σ : Env} (hA : Abs s σ) {b : ℕ} {r : List ℕ} (hst : s.stk = b :: r) :
    (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = b := by
  have := stk_get hA (i := 0) (x := b) (by simp [hst])
  simpa using this

theorem stk_nx {s : St} {σ : Env} (hA : Abs s σ) {b a : ℕ} {r : List ℕ} (hst : s.stk = b :: a :: r) :
    (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 = a := by
  have := stk_get hA (i := 1) (x := a) (by simp [hst])
  simpa [Nat.sub_sub] using this

/-- The tower produced by the `add`/`sub`/`mul`/`lt`/`eq`/`slide` blocks (value `v` written at `sp - 2`). -/
def twBin (σ : Env) (v : ℕ) : Env :=
  ((σ.setArr "STK" (σ.vars "sp" - 2) v).setVar "sp" ((σ.setArr "STK" (σ.vars "sp" - 2) v).vars "sp" - 1)).setVar
    "pc" (((σ.setArr "STK" (σ.vars "sp" - 2) v).setVar "sp" ((σ.setArr "STK" (σ.vars "sp" - 2) v).vars "sp" - 1)).vars
      "pc" + 1)

theorem abs_bin {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hlen : s.stk.length ≤ W) {b a : ℕ} {r : List ℕ} (hst : s.stk = b :: a :: r) (v : ℕ) :
    Abs ⟨s.pc + 1, v :: r, s.ret, s.heap⟩ (twBin σ v) := by
  have hsp : σ.vars "sp" = r.length + 2 := by rw [hA.sp, hst]; simp
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hstk : Pfx (r.reverse ++ [a, b]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hlen' : r.length + 2 ≤ W := by rw [hst] at hlen; simp at hlen; omega
  unfold twBin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hA.pc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hstk.write (k := σ.vars "sp" - 2) (by rw [hsp]; simp) (by omega) v
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## The instructions -/

theorem core_lit (n : ℕ) : Core bLit 40 (.lit n) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  have hs' := inv_lit hc hs
  subst hs'
  have hn : n ≤ W := hB'.stk n (by simp)
  have hspW : s.stk.length + 1 ≤ W := by have := hB'.stkLen; simpa using this
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hoa : σ.vars "oa" = n := hf.oa
  have hsp := hA.sp
  have hpc := hA.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  unfold bLit
  have run1 := (RunStep.store Bi σ ("STK") (V "sp") (V "oa") (σ.vars "sp") (σ.vars "oa") (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp") (σ.vars "oa")
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (pl (V "sp") (L 1)) ((stateAfter1).vars "sp" + 1) (RunStep.eval_add Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" + 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.stk.push (k := σ.vars "sp") (by rw [hsp]; simp) (by omega) n
    rw [hoa]; simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

theorem core_var (i : ℕ) : Core bVar 40 (.var i) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, hw, rfl⟩ := inv_var hc hs
  have hwW : w ≤ W := hB.stk w (List.mem_of_getElem? hw)
  have hspW : s.stk.length + 1 ≤ W := by have := hB'.stkLen; simpa using this
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hoa : σ.vars "oa" = i := hf.oa
  have hsp := hA.sp
  have hpc := hA.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hilt : i < s.stk.length := (List.getElem?_eq_some_iff.mp hw).1
  have g := stk_get hA hw
  rw [← hoa] at g
  unfold bVar
  have run1 := (RunStep.store Bi σ ("STK") (V "sp") (G "STK" (mi tp (V "oa"))) (σ.vars "sp") ((σ.arrs "STK").getD (σ.vars "sp" - 1 - σ.vars "oa") 0) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (mi tp (V "oa")) (σ.vars "sp" - 1 - σ.vars "oa") (RunStep.eval_sub Bi σ (tp) (V "oa") (σ.vars "sp" - 1) (σ.vars "oa") (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp") ((σ.arrs "STK").getD (σ.vars "sp" - 1 - σ.vars "oa") 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (pl (V "sp") (L 1)) ((stateAfter1).vars "sp" + 1) (RunStep.eval_add Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" + 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.stk.push (k := σ.vars "sp") (by rw [hsp]; simp) (by omega) w
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-- Facts shared by the binary instructions. -/
theorem bin_facts {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) {b a : ℕ} {r : List ℕ} (hst : s.stk = b :: a :: r) :
    b ≤ W ∧ a ≤ W ∧ σ.vars "sp" = r.length + 2 ∧ r.length + 2 ≤ W ∧
    (σ.arrs "STK").length = W + 1 ∧
    (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = b ∧ (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 = a := by
  refine ⟨hB.stk b (by simp [hst]), hB.stk a (by simp [hst]), by rw [hA.sp, hst]; simp, ?_,
    hC.len "STK" (by simp [arrNames]), stk_top hA hst, stk_nx hA hst⟩
  have := hB.stkLen; rw [hst] at this; simp at this; omega

theorem core_add : Core (bBin .add) 40 .add := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_add hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : a + b ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bBin
  have run1 := (RunStep.store Bi σ ("STK") (nx) (Expr.bin Bop.add (G "STK" nx) (G "STK" tp)) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 + (σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 + (σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1, g2]
  exact abs_bin hA hC hB.stkLen hst _

theorem core_sub : Core (bBin .sub) 40 .sub := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_sub hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : a - b ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bBin
  have run1 := (RunStep.store Bi σ ("STK") (nx) (Expr.bin Bop.sub (G "STK" nx) (G "STK" tp)) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 - (σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_sub Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 - (σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1, g2]
  exact abs_bin hA hC hB.stkLen hst _

theorem core_mul : Core (bBin .mul) 40 .mul := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_mul hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : a * b ≤ W := hB'.stk _ (by simp)
  have hprod : (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 * (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 ≤ W := by
    rw [g1, g2]; exact hvW
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bBin
  have run1 := (RunStep.store Bi σ ("STK") (nx) (Expr.bin Bop.mul (G "STK" nx) (G "STK" tp)) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 * (σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_mul Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 * (σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1, g2]
  exact abs_bin hA hC hB.stkLen hst _

theorem core_lt : Core bLt 40 .lt := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_lt hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bLt
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 < (σ.arrs "STK").getD (σ.vars "sp" - 1) 0
  case' pos =>
    have run1 := (RunStep.store Bi σ ("STK") (nx) (L 1) (σ.vars "sp" - 2) (1) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 1
    have run2 := (RunStep.ite_true Bi (Cond.lt (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter1) (1 + nx.size + (L 1).size) (RunStep.cond_lt_true Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
    have run4 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
    have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run4)
    have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run5)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run6 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  case' neg =>
    have run7 := (RunStep.store Bi σ ("STK") (nx) (L 0) (σ.vars "sp" - 2) (0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter4 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 0
    have run8 := (RunStep.ite_false Bi (Cond.lt (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter4) (1 + nx.size + (L 0).size) (RunStep.cond_lt_false Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run7)
    have run9 := (RunStep.assign Bi (stateAfter4) ("sp") (mi (V "sp") (L 1)) ((stateAfter4).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter4) (V "sp") (L 1) ((stateAfter4).vars "sp") (1) (RunStep.eval_var Bi (stateAfter4) ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter4) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter5 : Lax808846Proofs.Imp.Env := (stateAfter4).setVar "sp" ((stateAfter4).vars "sp" - 1)
    have run10 := (RunStep.assign Bi (stateAfter5) ("pc") (pl (V "pc") (L 1)) ((stateAfter5).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter5) (V "pc") (L 1) ((stateAfter5).vars "pc") (1) (RunStep.eval_var Bi (stateAfter5) ("pc") (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter5) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter6 : Lax808846Proofs.Imp.Env := (stateAfter5).setVar "pc" ((stateAfter5).vars "pc" + 1)
    have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run9 run10)
    have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run8 run11)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run12 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter6, stateAfter5, stateAfter4] at *
  rotate_left
  · have h : a < b := by omega
    rw [if_pos h]; exact abs_bin hA hC hB.stkLen hst 1
  · have h : ¬ a < b := by omega
    rw [if_neg h]; exact abs_bin hA hC hB.stkLen hst 0

theorem core_eq : Core bEq 40 .eq := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_eq hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bEq
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 = (σ.arrs "STK").getD (σ.vars "sp" - 1) 0
  case' pos =>
    have run1 := (RunStep.store Bi σ ("STK") (nx) (L 1) (σ.vars "sp" - 2) (1) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 1
    have run2 := (RunStep.ite_true Bi (Cond.eq (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter1) (1 + nx.size + (L 1).size) (RunStep.cond_eq_true Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
    have run4 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
    have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run4)
    have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run5)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run6 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  case' neg =>
    have run7 := (RunStep.store Bi σ ("STK") (nx) (L 0) (σ.vars "sp" - 2) (0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter4 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 0
    have run8 := (RunStep.ite_false Bi (Cond.eq (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter4) (1 + nx.size + (L 0).size) (RunStep.cond_eq_false Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run7)
    have run9 := (RunStep.assign Bi (stateAfter4) ("sp") (mi (V "sp") (L 1)) ((stateAfter4).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter4) (V "sp") (L 1) ((stateAfter4).vars "sp") (1) (RunStep.eval_var Bi (stateAfter4) ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter4) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter5 : Lax808846Proofs.Imp.Env := (stateAfter4).setVar "sp" ((stateAfter4).vars "sp" - 1)
    have run10 := (RunStep.assign Bi (stateAfter5) ("pc") (pl (V "pc") (L 1)) ((stateAfter5).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter5) (V "pc") (L 1) ((stateAfter5).vars "pc") (1) (RunStep.eval_var Bi (stateAfter5) ("pc") (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter5) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter6 : Lax808846Proofs.Imp.Env := (stateAfter5).setVar "pc" ((stateAfter5).vars "pc" + 1)
    have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run9 run10)
    have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run8 run11)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run12 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter6, stateAfter5, stateAfter4] at *
  rotate_left
  · have h : a = b := by omega
    rw [if_pos h]; exact abs_bin hA hC hB.stkLen hst 1
  · have h : ¬ a = b := by omega
    rw [if_neg h]; exact abs_bin hA hC hB.stkLen hst 0

theorem core_slide : Core bSlide 40 .slide := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨v, u, r, hst, rfl⟩ := inv_slide hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bSlide
  have run1 := (RunStep.store Bi σ ("STK") (nx) (G "STK" tp) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1]
  exact abs_bin hA hC hB.stkLen hst _

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamOps2` -/

section

/-!
# one-step lemmas, part 2 — heap, tests, jumps, calls, `halt`

`cons`, `fst`, `snd`, `isNat`, `jz`, `jmp`, `call`, `ret`, `halt`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## Inversion of `Prog.step` -/

theorem inv_cons {P : Prog} {s s' : St} (hc : P.code s.pc = .cons) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧
      s' = { s with pc := s.pc + 1, stk := (P.B + s.heap.length) :: r, heap := s.heap ++ [(a, b)] } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_fst {P : Prog} {s s' : St} (hc : P.code s.pc = .fst) (h : P.step s = some s') :
    ∃ w r c, s.stk = w :: r ∧ P.B ≤ w ∧ s.heap[w - P.B]? = some c ∧
      s' = { s with pc := s.pc + 1, stk := c.1 :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst
    split at h
    · rename_i hle
      split at h
      · rename_i c hc'; exact ⟨w, r, c, hst, hle, hc', (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem inv_snd {P : Prog} {s s' : St} (hc : P.code s.pc = .snd) (h : P.step s = some s') :
    ∃ w r c, s.stk = w :: r ∧ P.B ≤ w ∧ s.heap[w - P.B]? = some c ∧
      s' = { s with pc := s.pc + 1, stk := c.2 :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst
    split at h
    · rename_i hle
      split at h
      · rename_i c hc'; exact ⟨w, r, c, hst, hle, hc', (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem inv_isNat {P : Prog} {s s' : St} (hc : P.code s.pc = .isNat) (h : P.step s = some s') :
    ∃ w r, s.stk = w :: r ∧
      s' = { s with pc := s.pc + 1, stk := (if w < P.B then 1 else 0) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst; exact ⟨w, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_jz {P : Prog} {s s' : St} {k : ℕ} (hc : P.code s.pc = .jz k) (h : P.step s = some s') :
    ∃ w r, s.stk = w :: r ∧
      s' = { s with pc := if w = 0 then s.pc + 1 + k else s.pc + 1, stk := r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst; exact ⟨w, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_jmp {P : Prog} {s s' : St} {k : ℕ} (hc : P.code s.pc = .jmp k) (h : P.step s = some s') :
    s' = { s with pc := s.pc + 1 + k } := by
  simp only [Prog.step, hc] at h
  exact (Option.some.inj h).symm

theorem inv_call {P : Prog} {s s' : St} {n : ℕ} (hc : P.code s.pc = .call n) (h : P.step s = some s') :
    ∃ f r, s.stk = f :: r ∧
      s' = { s with pc := P.ft f, stk := r, ret := (s.pc + 1, r.length - n) :: s.ret } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i f r hst; exact ⟨f, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_ret {P : Prog} {s s' : St} (hc : P.code s.pc = .ret) (h : P.step s = some s') :
    ∃ w r pc' h' rs, s.stk = w :: r ∧ s.ret = (pc', h') :: rs ∧
      s' = { s with pc := pc', stk := w :: r.drop (r.length - h'), ret := rs } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r pc' h' rs hst hret; exact ⟨w, r, pc', h', rs, hst, hret, (Option.some.inj h).symm⟩
  · simp at h

/-! ## `cons` -/

theorem core_cons : Core bCons 40 .cons := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_cons hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : P.B + s.heap.length ≤ W := hB'.stk _ (by simp)
  have hhW : s.heap.length + 1 ≤ W := by have := hB'.heapLen; simpa using this
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hhp := hA.hp
  have htb := hC.tb
  have hlA : (σ.arrs "HA").length = W + 1 := hC.len "HA" (by simp [arrNames])
  have hlB : (σ.arrs "HB").length = W + 1 := hC.len "HB" (by simp [arrNames])
  have hsum : σ.vars "B" + σ.vars "hp" ≤ W := by rw [htb, hhp]; exact hvW
  unfold bCons
  have run1 := (RunStep.store Bi σ ("HA") (V "hp") (G "STK" nx) (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) (RunStep.eval_var Bi σ ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  refine (fun (bound1 : ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0 < Bi) => ?_) ?_
  have run2 := (RunStep.store Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("HB") (V "hp") (G "STK" tp) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0) (RunStep.eval_var Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("STK") (tp) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) (RunStep.eval_sub Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) (V "sp") (L 1) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp") (1) (RunStep.eval_var Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound1) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run3 := (RunStep.store Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("STK") (nx) (pl (V "B") (V "hp")) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp") (RunStep.eval_sub Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) (V "sp") (L 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp") (2) (RunStep.eval_var Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) (V "B") (V "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp") (RunStep.eval_var Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("B") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run4 := (RunStep.assign Bi (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) ("hp") (pl (V "hp") (L 1)) ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1) (RunStep.eval_add Bi (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) (V "hp") (L 1) ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp") (1) (RunStep.eval_var Bi (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run5 := (RunStep.assign Bi ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) ("sp") (mi (V "sp") (L 1)) (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1) (RunStep.eval_sub Bi ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) (V "sp") (L 1) (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run6 := (RunStep.assign Bi (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) ("pc") (pl (V "pc") (L 1)) ((((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)).vars "pc" + 1) (RunStep.eval_add Bi (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) (V "pc") (L 1) ((((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)).vars "pc") (1) (RunStep.eval_var Bi (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run5 run6)
  have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run7)
  have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run8)
  have run10 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run9)
  have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run10)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run11 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega)
  (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  rw [g1, g2]
  have hstk : Pfx (r.reverse ++ [a, b]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hhp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hstk.write (k := σ.vars "sp" - 2) (by rw [hsp]; simp) (by omega) (σ.vars "B" + σ.vars "hp")
    rw [htb, hhp] at this ⊢
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.ha.push (k := σ.vars "hp") (by rw [hhp]; simp) (by omega) a
    rw [hhp] at this ⊢
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.hb.push (k := σ.vars "hp") (by rw [hhp]; simp) (by omega) b
    rw [hhp] at this ⊢
    simpa using this

/-! ## `fst`, `snd`, `isNat` -/

/-- The tower of the blocks that overwrite the top of the stack and advance `pc`. -/
def twTop (σ : Env) (v : ℕ) : Env :=
  (σ.setArr "STK" (σ.vars "sp" - 1) v).setVar "pc" ((σ.setArr "STK" (σ.vars "sp" - 1) v).vars "pc" + 1)

theorem abs_top {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hlen : s.stk.length ≤ W) {w : ℕ} {r : List ℕ} (hst : s.stk = w :: r) (v : ℕ) :
    Abs ⟨s.pc + 1, v :: r, s.ret, s.heap⟩ (twTop σ v) := by
  have hsp : σ.vars "sp" = r.length + 1 := by rw [hA.sp, hst]; simp
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hlen' : r.length + 1 ≤ W := by rw [hst] at hlen; simpa using hlen
  unfold twTop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hA.pc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hstk.write (k := σ.vars "sp" - 1) (by rw [hsp]; simp) (by omega) v
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

theorem top_facts {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) {w : ℕ} {r : List ℕ} (hst : s.stk = w :: r) :
    w ≤ W ∧ σ.vars "sp" = r.length + 1 ∧ r.length + 1 ≤ W ∧
    (σ.arrs "STK").length = W + 1 ∧ (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = w := by
  refine ⟨hB.stk w (by simp [hst]), by rw [hA.sp, hst]; simp, ?_, hC.len "STK" (by simp [arrNames]),
    stk_top hA hst⟩
  have := hB.stkLen; rw [hst] at this; simp at this; omega

theorem core_fst : Core bFst 40 .fst := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, c, hst, hle, hheap, rfl⟩ := inv_fst hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hvW : c.1 ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have htb := hC.tb
  have hlA : (σ.arrs "HA").length = W + 1 := hC.len "HA" (by simp [arrNames])
  have hidx : w - P.B < s.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have hhW : s.heap.length ≤ W := hB.heapLen
  have hHA : (σ.arrs "HA").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0 = c.1 := by
    rw [g1, htb, List.getD_eq_getElem?_getD]
    have : (σ.arrs "HA")[w - P.B]? = some c.1 := by
      apply hA.ha.get; simp [hheap]
    rw [this]; rfl
  unfold bFst
  have run1 := (RunStep.store Bi σ ("STK") (tp) (G "HA" (mi (G "STK" tp) (V "B"))) (σ.vars "sp" - 1) ((σ.arrs "HA").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("HA") (mi (G "STK" tp) (V "B")) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") (RunStep.eval_sub Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) ((σ.arrs "HA").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("pc") (pl (V "pc") (L 1)) ((stateAfter1).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter1) (V "pc") (L 1) ((stateAfter1).vars "pc") (1) (RunStep.eval_var Bi (stateAfter1) ("pc") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "pc" ((stateAfter1).vars "pc" + 1)
  have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter2, stateAfter1] at *
  rw [hHA]
  exact abs_top hA hC hB.stkLen hst _

theorem core_snd : Core bSnd 40 .snd := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, c, hst, hle, hheap, rfl⟩ := inv_snd hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hvW : c.2 ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have htb := hC.tb
  have hlA : (σ.arrs "HB").length = W + 1 := hC.len "HB" (by simp [arrNames])
  have hidx : w - P.B < s.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have hhW : s.heap.length ≤ W := hB.heapLen
  have hHB : (σ.arrs "HB").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0 = c.2 := by
    rw [g1, htb, List.getD_eq_getElem?_getD]
    have : (σ.arrs "HB")[w - P.B]? = some c.2 := by
      apply hA.hb.get; simp [hheap]
    rw [this]; rfl
  unfold bSnd
  have run1 := (RunStep.store Bi σ ("STK") (tp) (G "HB" (mi (G "STK" tp) (V "B"))) (σ.vars "sp" - 1) ((σ.arrs "HB").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("HB") (mi (G "STK" tp) (V "B")) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") (RunStep.eval_sub Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) ((σ.arrs "HB").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("pc") (pl (V "pc") (L 1)) ((stateAfter1).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter1) (V "pc") (L 1) ((stateAfter1).vars "pc") (1) (RunStep.eval_var Bi (stateAfter1) ("pc") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "pc" ((stateAfter1).vars "pc" + 1)
  have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter2, stateAfter1] at *
  rw [hHB]
  exact abs_top hA hC hB.stkLen hst _

theorem core_isNat : Core bIsNat 40 .isNat := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, hst, rfl⟩ := inv_isNat hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have htb := hC.tb
  have hPB := hC.bW
  unfold bIsNat
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 < σ.vars "B"
  case' pos =>
    have run1 := (RunStep.store Bi σ ("STK") (tp) (L 1) (σ.vars "sp" - 1) (1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) 1
    have run2 := (RunStep.ite_true Bi (Cond.lt (G "STK" tp) (V "B")) (Com.store "STK" tp (L 1)) (Com.store "STK" tp (L 0)) σ (stateAfter1) (1 + tp.size + (L 1).size) (RunStep.cond_lt_true Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("pc") (pl (V "pc") (L 1)) ((stateAfter1).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter1) (V "pc") (L 1) ((stateAfter1).vars "pc") (1) (RunStep.eval_var Bi (stateAfter1) ("pc") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "pc" ((stateAfter1).vars "pc" + 1)
    have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run4 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter2, stateAfter1] at *
  case' neg =>
    have run5 := (RunStep.store Bi σ ("STK") (tp) (L 0) (σ.vars "sp" - 1) (0) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter3 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) 0
    have run6 := (RunStep.ite_false Bi (Cond.lt (G "STK" tp) (V "B")) (Com.store "STK" tp (L 1)) (Com.store "STK" tp (L 0)) σ (stateAfter3) (1 + tp.size + (L 0).size) (RunStep.cond_lt_false Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run5)
    have run7 := (RunStep.assign Bi (stateAfter3) ("pc") (pl (V "pc") (L 1)) ((stateAfter3).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter3) (V "pc") (L 1) ((stateAfter3).vars "pc") (1) (RunStep.eval_var Bi (stateAfter3) ("pc") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter3) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter4 : Lax808846Proofs.Imp.Env := (stateAfter3).setVar "pc" ((stateAfter3).vars "pc" + 1)
    have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run6 run7)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run8 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter4, stateAfter3] at *
  rotate_left
  · have h : w < P.B := by omega
    rw [if_pos h]; exact abs_top hA hC hB.stkLen hst 1
  · have h : ¬ w < P.B := by omega
    rw [if_neg h]; exact abs_top hA hC hB.stkLen hst 0

/-! ## `jz`, `jmp` -/

/-- The tower of `jz`: `pc := v`, `sp := sp - 1`. -/
def twJz (σ : Env) (v : ℕ) : Env :=
  (σ.setVar "pc" v).setVar "sp" ((σ.setVar "pc" v).vars "sp" - 1)

theorem abs_jz {s : St} {σ : Env} (hA : Abs s σ) {w : ℕ} {r : List ℕ}
    (hst : s.stk = w :: r) (v : ℕ) :
    Abs ⟨v, r, s.ret, s.heap⟩ (twJz σ v) := by
  have hsp : σ.vars "sp" = r.length + 1 := by rw [hA.sp, hst]; simp
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  unfold twJz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hstk.left
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

theorem core_jz (k : ℕ) : Core bJz 40 (.jz k) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, hst, rfl⟩ := inv_jz hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hpcW : (if w = 0 then s.pc + 1 + k else s.pc + 1) ≤ W := hB'.pc
  have hpcW1 : s.pc + 1 ≤ W := by split_ifs at hpcW <;> omega
  have hpcW2 : w = 0 → s.pc + 1 + k ≤ W := fun h => by simpa [h] using hpcW
  have hB18 := hC.bi
  have hpc := hA.pc
  have hoa : σ.vars "oa" = k := hf.oa
  unfold bJz
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = 0
  case' pos =>
    have run1 := (RunStep.assign Bi σ ("pc") (pl (pl (V "pc") (L 1)) (V "oa")) (σ.vars "pc" + 1 + σ.vars "oa") (RunStep.eval_add Bi σ (pl (V "pc") (L 1)) (V "oa") (σ.vars "pc" + 1) (σ.vars "oa") (RunStep.eval_add Bi σ (V "pc") (L 1) (σ.vars "pc") (1) (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setVar "pc" (σ.vars "pc" + 1 + σ.vars "oa")
    have run2 := (RunStep.ite_true Bi (Cond.eq (G "STK" tp) (L 0)) (Com.assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))) (incPc) σ (stateAfter1) (1 + (pl (pl (V "pc") (L 1)) (V "oa")).size) (RunStep.cond_eq_true Bi σ (G "STK" tp) (L 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
    have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run4 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter2, stateAfter1] at *
  case' neg =>
    have run5 := (RunStep.assign Bi σ ("pc") (pl (V "pc") (L 1)) (σ.vars "pc" + 1) (RunStep.eval_add Bi σ (V "pc") (L 1) (σ.vars "pc") (1) (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter3 : Lax808846Proofs.Imp.Env := σ.setVar "pc" (σ.vars "pc" + 1)
    have run6 := (RunStep.ite_false Bi (Cond.eq (G "STK" tp) (L 0)) (Com.assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))) (incPc) σ (stateAfter3) (1 + (pl (V "pc") (L 1)).size) (RunStep.cond_eq_false Bi σ (G "STK" tp) (L 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run5)
    have run7 := (RunStep.assign Bi (stateAfter3) ("sp") (mi (V "sp") (L 1)) ((stateAfter3).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter3) (V "sp") (L 1) ((stateAfter3).vars "sp") (1) (RunStep.eval_var Bi (stateAfter3) ("sp") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter3) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter4 : Lax808846Proofs.Imp.Env := (stateAfter3).setVar "sp" ((stateAfter3).vars "sp" - 1)
    have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run6 run7)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run8 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter4, stateAfter3] at *
  rotate_left
  · have h : w = 0 := by omega
    rw [if_pos h]
    rw [hpc, hoa]
    exact abs_jz hA hst _
  · have h : ¬ w = 0 := by omega
    rw [if_neg h]
    rw [hpc]
    exact abs_jz hA hst _

theorem core_jmp (k : ℕ) : Core bJmp 40 (.jmp k) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  have hs' := inv_jmp hc hs
  subst hs'
  have hpcW : s.pc + 1 + k ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hoa : σ.vars "oa" = k := hf.oa
  unfold bJmp
  have run1 := (RunStep.assign Bi σ ("pc") (pl (pl (V "pc") (L 1)) (V "oa")) (σ.vars "pc" + 1 + σ.vars "oa") (RunStep.eval_add Bi σ (pl (V "pc") (L 1)) (V "oa") (σ.vars "pc" + 1) (σ.vars "oa") (RunStep.eval_add Bi σ (V "pc") (L 1) (σ.vars "pc") (1) (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setVar "pc" (σ.vars "pc" + 1 + σ.vars "oa")
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run1 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter1] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc, hoa]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.sp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.stk
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## `halt` -/

theorem halt_run {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ) :
    ∃ σ', Run Bi bHalt σ σ' 4 ∧ Abs s σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 0 := by
  have hB18 := hC.bi
  obtain ⟨σ', hr, rfl⟩ : ∃ σ', Run Bi bHalt σ σ' 4 ∧ σ' = σ.setVar "run" 0 := by
    unfold bHalt
    have run1 := (RunStep.assign Bi σ ("run") (L 0) (0) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)))
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run1 (by first | (simp <;> omega) | omega), ?_⟩
    rfl
  refine ⟨_, hr, ?_, hC.of_run hr (by decide) (by decide) (by decide) (by decide), by simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.pc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.sp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.stk
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamOps3` -/

section

/-!
# one-step lemmas, part 3 — `call` and `ret`
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## `call` -/

theorem core_call (n : ℕ) : Core bCall 40 (.call n) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨f, r, hst, rfl⟩ := inv_call hc hs
  obtain ⟨hfW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hp1 : s.pc + 1 ≤ W := (hB'.ret (s.pc + 1, r.length - n) (by simp)).1
  have hp2 : r.length - n ≤ W := (hB'.ret (s.pc + 1, r.length - n) (by simp)).2
  have hrpW : s.ret.length + 1 ≤ W := by have := hB'.retLen; simpa using this
  have hftW : P.ft f ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hrp := hA.rp
  have hoa : σ.vars "oa" = n := hf.oa
  have hnB : n < Bi := by
    have := hC.opa_lt s.pc hB.pc
    rwa [hc] at this
  have hlP : (σ.arrs "RETPC").length = W + 1 := hC.len "RETPC" (by simp [arrNames])
  have hlH : (σ.arrs "RETH").length = W + 1 := hC.len "RETH" (by simp [arrNames])
  have hlF : (σ.arrs "FT").length = W + 1 := hC.len "FT" (by simp [arrNames])
  have hFT : (σ.arrs "FT").getD f 0 = P.ft f := by
    rw [List.getD_eq_getElem?_getD, hC.ft f hfW]; rfl
  have hstk : Pfx (r.reverse ++ [f]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  unfold bCall
  have run1 := (RunStep.assign Bi σ ("t1") (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run2 := (RunStep.assign Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("sp") (mi (V "sp") (L 1)) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1) (RunStep.eval_sub Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (V "sp") (L 1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp") (1) (RunStep.eval_var Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run3 := (RunStep.store Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) ("RETPC") (V "rp") (pl (V "pc") (L 1)) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1) (RunStep.eval_var Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) (V "pc") (L 1) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc") (1) (RunStep.eval_var Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run4 := (RunStep.store Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("RETH") (V "rp") (mi (V "sp") (V "oa")) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa") (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_sub Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) (V "sp") (V "oa") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa") (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run5 := (RunStep.assign Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) ("rp") (pl (V "rp") (L 1)) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1) (RunStep.eval_add Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) (V "rp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound1 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1" < Bi) => ?_) ?_
  refine (fun (bound2 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1" < ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).arrs "FT").length) => ?_) ?_
  refine (fun (bound3 : ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).arrs "FT").getD ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1") 0 < Bi) => ?_) ?_
  have run6 := (RunStep.assign Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)) ("pc") (G "FT" (V "t1")) (((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).arrs "FT").getD ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1") 0) (RunStep.eval_get Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)) ("FT") (V "t1") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1") (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)) ("t1") bound1) bound2 bound3))
  have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run5 run6)
  have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run7)
  have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run8)
  have run10 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run9)
  have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run10)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run11 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try (first | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega) | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [g1]; omega))
  (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  rw [g1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hFT]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hrp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hstk.left
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.rpc.push (k := σ.vars "rp") (by rw [hrp]; simp) (by omega) (σ.vars "pc" + 1)
    rw [hpc] at this ⊢
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.rh.push (k := σ.vars "rp") (by rw [hrp]; simp) (by omega) (r.length - n)
    have e : σ.vars "sp" - 1 - σ.vars "oa" = r.length - n := by omega
    rw [e]
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## `ret` -/

theorem pfx_ret {r arr : List ℕ} {w h k : ℕ} (hs : Pfx (r.reverse ++ [w]) arr) (hk : k = min h r.length)
    (hlt : k < arr.length) : Pfx (w :: r.drop (r.length - h)).reverse (arr.set k w) := by
  have e1 : (w :: r.drop (r.length - h)).reverse = r.reverse.take h ++ [w] := by
    rw [List.reverse_cons, ← List.take_reverse]
  rw [e1]
  have hs' : Pfx (r.reverse.take h ++ (r.reverse.drop h ++ [w])) arr := by
    rw [← List.append_assoc, List.take_append_drop]; exact hs
  exact hs'.write (by simp [hk]) hlt w

theorem abs_ret {P : Prog} {W Bi : ℕ} {s : St} {σ σ' : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    {w : ℕ} {r : List ℕ} {pc' h : ℕ} {rs : List (ℕ × ℕ)} (hst : s.stk = w :: r)
    (hret : s.ret = (pc', h) :: rs) (hlt : min h r.length < W + 1)
    (e1 : σ'.vars "pc" = pc') (e2 : σ'.vars "sp" = min h r.length + 1) (e3 : σ'.vars "rp" = rs.length)
    (e4 : σ'.vars "hp" = s.heap.length)
    (e5 : σ'.arrs "STK" = (σ.arrs "STK").set (min h r.length) w)
    (e6 : σ'.arrs "RETPC" = σ.arrs "RETPC") (e7 : σ'.arrs "RETH" = σ.arrs "RETH")
    (e8 : σ'.arrs "HA" = σ.arrs "HA") (e9 : σ'.arrs "HB" = σ.arrs "HB") :
    Abs ⟨pc', w :: r.drop (r.length - h), rs, s.heap⟩ σ' := by
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hrpc : Pfx ((s.ret.reverse.map Prod.fst)) (σ.arrs "RETPC") := hA.rpc
  have hrh : Pfx ((s.ret.reverse.map Prod.snd)) (σ.arrs "RETH") := hA.rh
  rw [hret] at hrpc hrh
  simp only [List.reverse_cons, List.map_append] at hrpc hrh
  refine ⟨e1, ?_, e3, e4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e2]; simp; omega
  · rw [e5]; exact pfx_ret hstk rfl (by omega)
  · rw [e6]; have := hrpc.left; simpa using this
  · rw [e7]; have := hrh.left; simpa using this
  · rw [e8]; exact hA.ha
  · rw [e9]; exact hA.hb

theorem core_ret : Core bRet 40 .ret := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, pc', h, rs, hst, hret, rfl⟩ := inv_ret hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hpW : pc' ≤ W := (hB.ret (pc', h) (by simp [hret])).1
  have hhW : h ≤ W := (hB.ret (pc', h) (by simp [hret])).2
  have hrpW : rs.length + 1 ≤ W := by have := hB.retLen; rw [hret] at this; simpa using this
  have hrp : σ.vars "rp" = rs.length + 1 := by rw [hA.rp, hret]; simp
  have hB18 := hC.bi
  have hpc := hA.pc
  have hlP : (σ.arrs "RETPC").length = W + 1 := hC.len "RETPC" (by simp [arrNames])
  have hlH : (σ.arrs "RETH").length = W + 1 := hC.len "RETH" (by simp [arrNames])
  have hRH : (σ.arrs "RETH").getD (σ.vars "rp" - 1) 0 = h := by
    rw [List.getD_eq_getElem?_getD]
    have : (σ.arrs "RETH")[σ.vars "rp" - 1]? = some h := by
      apply hA.rh.get
      rw [hret, show σ.vars "rp" - 1 = rs.length by omega]; simp
    rw [this]; rfl
  have hRPC : (σ.arrs "RETPC").getD (σ.vars "rp" - 1) 0 = pc' := by
    rw [List.getD_eq_getElem?_getD]
    have : (σ.arrs "RETPC")[σ.vars "rp" - 1]? = some pc' := by
      apply hA.rpc.get
      rw [hret, show σ.vars "rp" - 1 = rs.length by omega]; simp
    rw [this]; rfl
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hdrop : (r.drop (r.length - h)).length ≤ r.length := by simp
  have hNL : (w :: r.drop (r.length - h)).length ≤ W := by simpa using hB'.stkLen
  unfold bRet
  have run1 := (RunStep.assign Bi σ ("t1") (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound1 : ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0 < Bi) => ?_) ?_
  have run2 := (RunStep.assign Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("t2") (G "RETH" (mi (V "rp") (L 1))) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0) (RunStep.eval_get Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("RETH") (mi (V "rp") (L 1)) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) (RunStep.eval_sub Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (V "rp") (L 1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp") (1) (RunStep.eval_var Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound1))
  refine (fun (bound2 : (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0 < Bi) => ?_) ?_
  have run3 := (RunStep.assign Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) ("pc") (G "RETPC" (mi (V "rp") (L 1))) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0) (RunStep.eval_get Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) ("RETPC") (mi (V "rp") (L 1)) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) (RunStep.eval_sub Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) (V "rp") (L 1) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp") (1) (RunStep.eval_var Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound2))
  have run4 := (RunStep.assign Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) ("rp") (mi (V "rp") (L 1)) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) (RunStep.eval_sub Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) (V "rp") (L 1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp") (1) (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound3 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < Bi) => ?_) ?_
  by_cases branch1 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1
  case' pos =>
    have run5 := (RunStep.skip Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)))
    have run6 := (RunStep.ite_true Bi (Cond.lt (V "t2") tp) (Com.skip) (Com.assign "t2" tp) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (1) (RunStep.cond_lt_true Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "t2") (tp) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") bound3) (RunStep.eval_sub Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "sp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run5)
    refine (fun (bound4 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < Bi) => ?_) ?_
    refine (fun (bound5 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1" < Bi) => ?_) ?_
    refine (fun (bound6 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).arrs "STK").length) => ?_) ?_
    have run7 := (RunStep.store Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("STK") (V "t2") (V "t1") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1") (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") bound4) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t1") bound5) bound6)
    refine (fun (bound7 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2" < Bi) => ?_) ?_
    refine (fun (bound8 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2" + 1 < Bi) => ?_) ?_
    have run8 := (RunStep.assign Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) ("sp") (pl (V "t2") (L 1)) ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2" + 1) (RunStep.eval_add Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) (V "t2") (L 1) ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2") (1) (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) ("t2") bound7) (RunStep.eval_lit Bi (1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) (by first | assumption | omega | (simp <;> omega) | simp_all)) bound8))
    have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run7 run8)
    have run10 := (RunStep.seq _ _ _ _ _ _ _ _ run6 run9)
    have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run10)
    have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run11)
    have run13 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run12)
    have run14 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run13)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run14 (by first | (simp <;> omega) | omega), ?_⟩
  case' neg =>
    have run15 := (RunStep.assign Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") (tp) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1) (RunStep.eval_sub Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "sp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    have run16 := (RunStep.ite_false Bi (Cond.lt (V "t2") tp) (Com.skip) (Com.assign "t2" tp) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) (1 + tp.size) (RunStep.cond_lt_false Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "t2") (tp) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") bound3) (RunStep.eval_sub Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "sp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run15)
    refine (fun (bound9 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1" < Bi) => ?_) ?_
    have run17 := (RunStep.store Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) ("STK") (V "t2") (V "t1") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1") (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) ("t2") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) ("t1") bound9) (by first | assumption | omega | (simp <;> omega) | simp_all))
    have run18 := (RunStep.assign Bi ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) ("sp") (pl (V "t2") (L 1)) (((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")).vars "t2" + 1) (RunStep.eval_add Bi ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) (V "t2") (L 1) (((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")).vars "t2") (1) (RunStep.eval_var Bi ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) ("t2") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    have run19 := (RunStep.seq _ _ _ _ _ _ _ _ run17 run18)
    have run20 := (RunStep.seq _ _ _ _ _ _ _ _ run16 run19)
    have run21 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run20)
    have run22 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run21)
    have run23 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run22)
    have run24 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run23)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run24 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try (first | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega) | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [g1]; omega))
  all_goals refine abs_ret hA hC hst hret (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  all_goals (try simp only [vars_setVar, arrs_setVar, ↓reduceIte, String.reduceEq, eq_self] at *)
  all_goals first
    | exact hRPC
    | exact hA.hp
    | omega
    | (rw [g1, hRH]; congr 1; omega)
    | (rw [g1]; congr 1; omega)

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamLoop` -/

section

/-!
# the dispatch loop

`refines_blkOp` collects the sixteen instruction lemmas; `turn_step` is one turn of `vmLoop` (fetch,
dispatch, execute) and `loop_run` runs the loop along a `StepsB` run, at cost `≤ 120 (n + 1) + 4`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

theorem opc_le (i : Instr) : opc i ≤ 16 := by cases i <;> simp [opc]

/-- Every instruction is refined by the block of its opcode (`halt` vacuously: it never steps). -/
theorem refines_blkOp (i : Instr) : Refines (blkOp (opc i)) 40 i := by
  cases i with
  | halt =>
    intro P W Bi s s' σ hA hC hB hB' hc hs hf
    simp [Prog.step, hc] at hs
  | lit n => exact (core_lit n).refines (by decide)
  | var i => exact (core_var i).refines (by decide)
  | add => exact core_add.refines (by decide)
  | sub => exact core_sub.refines (by decide)
  | mul => exact core_mul.refines (by decide)
  | lt => exact core_lt.refines (by decide)
  | eq => exact core_eq.refines (by decide)
  | cons => exact core_cons.refines (by decide)
  | fst => exact core_fst.refines (by decide)
  | snd => exact core_snd.refines (by decide)
  | isNat => exact core_isNat.refines (by decide)
  | jz k => exact (core_jz k).refines (by decide)
  | jmp k => exact (core_jmp k).refines (by decide)
  | slide => exact core_slide.refines (by decide)
  | call n => exact (core_call n).refines (by decide)
  | ret => exact core_ret.refines (by decide)

/-! ## The dispatch chain -/

theorem dispatchFrom_run {Bi K : ℕ} :
    ∀ (f k : ℕ) (σ σ' : Env), k ≤ σ.vars "op" → σ.vars "op" ≤ k + f → k + f < Bi →
      Run Bi (blkOp (σ.vars "op")) σ σ' K → Run Bi (dispatchFrom k f) σ σ' (4 * f + K) := by
  intro f
  induction f with
  | zero =>
    intro k σ σ' h1 h2 h3 h
    have e : σ.vars "op" = k := by omega
    rw [e] at h
    simpa [dispatchFrom] using h
  | succ f ih =>
    intro k σ σ' h1 h2 h3 h
    have hop : σ.vars "op" < Bi := by omega
    have hk : k < Bi := by omega
    have hev : (Expr.var "op").evalB Bi σ = some (σ.vars "op") := RunStep.eval_var Bi σ "op" hop
    have hel : (Expr.lit k).evalB Bi σ = some k := RunStep.eval_lit Bi k σ hk
    by_cases hc : σ.vars "op" = k
    · have hb := RunStep.cond_eq_true Bi σ (V "op") (L k) _ _ hev hel hc
      rw [hc] at h
      have := Run.ite_true (d := dispatchFrom (k + 1) f) hb h
      simp only [dispatchFrom]
      exact this.mono (by (try simp) <;> omega)
    · have hb := RunStep.cond_eq_false Bi σ (V "op") (L k) _ _ hev hel hc
      have := Run.ite_false (c := blkOp k) hb (ih (k + 1) σ σ' (by omega) (by omega) (by omega) h)
      simp only [dispatchFrom]
      exact this.mono (by (try simp) <;> omega)

theorem dispatch_run {Bi K : ℕ} (hBi : 17 < Bi) {σ σ' : Env} (hop : σ.vars "op" ≤ 16)
    (h : Run Bi (blkOp (σ.vars "op")) σ σ' K) : Run Bi bDispatch σ σ' (4 * 16 + K) :=
  dispatchFrom_run 16 0 σ σ' (by omega) (by omega) (by omega) h

/-! ## Fetch -/

theorem fetch_run {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) :
    ∃ σ', Run Bi bFetch σ σ' 6 ∧
      σ' = (σ.setVar "op" (opc (P.code s.pc))).setVar "oa" (opa (P.code s.pc)) := by
  have hpc : σ.vars "pc" = s.pc := hA.pc
  have hpcW : s.pc ≤ W := hB.pc
  have g1 : (σ.arrs "OP").getD (σ.vars "pc") 0 = opc (P.code s.pc) := by
    rw [hpc, List.getD_eq_getElem?_getD, hC.op _ hpcW]; rfl
  have g2 : (σ.arrs "OA").getD (σ.vars "pc") 0 = opa (P.code s.pc) := by
    rw [hpc, List.getD_eq_getElem?_getD, hC.oa _ hpcW]; rfl
  have hl1 : (σ.arrs "OP").length = W + 1 := hC.len "OP" (by simp [arrNames])
  have hl2 : (σ.arrs "OA").length = W + 1 := hC.len "OA" (by simp [arrNames])
  have ho : opc (P.code s.pc) ≤ 16 := opc_le _
  have ha : opa (P.code s.pc) < Bi := hC.opa_lt _ hpcW
  have hB18 := hC.bi
  unfold bFetch
  have run1 := (RunStep.assign Bi σ ("op") (G "OP" (V "pc")) ((σ.arrs "OP").getD (σ.vars "pc") 0) (RunStep.eval_get Bi σ ("OP") (V "pc") (σ.vars "pc") (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound1 : ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).arrs "OA").getD ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).vars "pc") 0 < Bi) => ?_) ?_
  have run2 := (RunStep.assign Bi (σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)) ("oa") (G "OA" (V "pc")) (((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).arrs "OA").getD ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).vars "pc") 0) (RunStep.eval_get Bi (σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)) ("OA") (V "pc") ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).vars "pc") (RunStep.eval_var Bi (σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)) ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound1))
  have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega)
  (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  rw [g1, g2]

theorem abs_op_oa {s : St} {σ : Env} (hA : Abs s σ) (a b : ℕ) :
    Abs s ((σ.setVar "op" a).setVar "oa" b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.pc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.sp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.stk
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## One turn of the loop -/

theorem turn_step {P : Prog} {W Bi : ℕ} {s s' : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) (hB' : s'.Bd W) (hs : P.step s = some s') (hrun : σ.vars "run" = 1) :
    ∃ σ', Run Bi bBody σ σ' 110 ∧ Abs s' σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 1 := by
  obtain ⟨σ1, hr1, e1⟩ := fetch_run hA hC hB
  obtain ⟨i, hi⟩ : ∃ i, P.code s.pc = i := ⟨_, rfl⟩
  rw [hi] at e1
  have hA1 : Abs s σ1 := by rw [e1]; exact abs_op_oa hA _ _
  have hC1 : Cst P W Bi σ1 := hC.of_run hr1 (by decide) (by decide) (by decide) (by decide)
  have hop : σ1.vars "op" = opc i := by rw [e1]; (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  have hF : Fetched σ1 i := ⟨by rw [e1]; (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])⟩
  have hrun1 : σ1.vars "run" = 1 := by rw [hr1.frame_var _ (by decide)]; exact hrun
  obtain ⟨σ2, hr2, hA2, hC2, hrun2⟩ := refines_blkOp i P W Bi s s' σ1 hA1 hC1 hB hB' hi hs hF
  have hd := dispatch_run (Bi := Bi) (K := 40) (by have := hC.bi; omega) (σ := σ1) (σ' := σ2)
    (by rw [hop]; exact opc_le i) (by rw [hop]; exact hr2)
  exact ⟨σ2, (hr1.seq hd).mono (by omega), hA2, hC2, by rw [hrun2, hrun1]⟩

theorem turn_halt {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) (hhalt : P.code s.pc = .halt) :
    ∃ σ', Run Bi bBody σ σ' 110 ∧ Abs s σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 0 := by
  obtain ⟨σ1, hr1, e1⟩ := fetch_run hA hC hB
  rw [hhalt] at e1
  have hA1 : Abs s σ1 := by rw [e1]; exact abs_op_oa hA _ _
  have hC1 : Cst P W Bi σ1 := hC.of_run hr1 (by decide) (by decide) (by decide) (by decide)
  have hop : σ1.vars "op" = 0 := by rw [e1]; simp [opc]
  obtain ⟨σ2, hr2, hA2, hC2, hrun2⟩ := halt_run hA1 hC1
  have hd := dispatch_run (Bi := Bi) (K := 4) (by have := hC.bi; omega) (σ := σ1) (σ' := σ2)
    (by rw [hop]; omega) (by rw [hop]; exact hr2)
  exact ⟨σ2, (hr1.seq hd).mono (by omega), hA2, hC2, hrun2⟩

/-! ## The loop -/

theorem run_while_step {B : ℕ} {b : Cond} {c : Com} {σ σ1 σ2 : Env} {K1 K2 : ℕ}
    (hb : b.evalB B σ = some true) (h1 : Run B c σ σ1 K1) (h2 : Run B (.while b c) σ1 σ2 K2) :
    Run B (.while b c) σ σ2 (1 + b.size + K1 + K2) := by
  obtain ⟨k1, hk1, hbs1⟩ := h1
  obtain ⟨k2, hk2, hbs2⟩ := h2
  exact ⟨1 + b.size + k1 + k2, by omega, .while_true hb hbs1 hbs2⟩

theorem run_cond_true {Bi : ℕ} {σ : Env} (hB : 1 < Bi) (h : σ.vars "run" = 1) (hr : σ.vars "run" < Bi) :
    (Cond.eq (V "run") (L 1)).evalB Bi σ = some true :=
  RunStep.cond_eq_true Bi σ (V "run") (L 1) _ _ (RunStep.eval_var Bi σ "run" hr)
    (RunStep.eval_lit Bi 1 σ hB) h

theorem run_cond_false {Bi : ℕ} {σ : Env} (hB : 1 < Bi) (h : σ.vars "run" = 0) :
    (Cond.eq (V "run") (L 1)).evalB Bi σ = some false :=
  RunStep.cond_eq_false Bi σ (V "run") (L 1) _ _ (RunStep.eval_var Bi σ "run" (by omega))
    (RunStep.eval_lit Bi 1 σ hB) (by omega)

/-- **The loop.**  Along a bounded run `s → … → s'` ending at a `halt`, `vmLoop` started on a representation
of `s` (with `run = 1`) runs to a representation of `s'` with `run = 0`, at cost `≤ 120 (n + 1) + 4`. -/
theorem loop_run {P : Prog} {W Bi n : ℕ} {s s' : St} (h : StepsB P W n s s')
    (hhalt : P.code s'.pc = .halt) :
    ∀ σ, Abs s σ → Cst P W Bi σ → σ.vars "run" = 1 →
      ∃ σ', Run Bi vmLoop σ σ' (120 * (n + 1) + 4) ∧ Abs s' σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 0 := by
  induction h with
  | refl hb =>
    intro σ hA hC hrun
    have hB1 : 1 < Bi := by have := hC.bi; omega
    obtain ⟨σ1, hr, hA1, hC1, hrun1⟩ := turn_halt hA hC hb hhalt
    have hw := run_while_step (run_cond_true hB1 hrun (by omega)) hr
      (Run.while_false (c := bBody) (run_cond_false hB1 hrun1))
    exact ⟨σ1, by simpa [vmLoop] using hw.mono (by simp), hA1, hC1, hrun1⟩
  | @step s0 s1 s2 m hb hs hrest ih =>
    intro σ hA hC hrun
    have hB1 : 1 < Bi := by have := hC.bi; omega
    obtain ⟨σ1, hr, hA1, hC1, hrun1⟩ := turn_step hA hC hb hrest.bd_start hs hrun
    obtain ⟨σ2, hr2, hA2, hC2, hrun2⟩ := ih hhalt σ1 hA1 hC1 hrun1
    have hw := run_while_step (run_cond_true hB1 hrun (by omega)) hr hr2
    exact ⟨σ2, by simpa [vmLoop] using hw.mono (by simp; omega), hA2, hC2, hrun2⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMCompile` -/

section

/-!
# the compiler `Tm → bytecode` and the assembled program

De Bruijn variables are resolved at compile time by a *depth function* `dep : ℕ → ℕ`: variable `i` of the
current environment lives at depth `dep i` of the value stack (0 = top).  A function body starts with
`dep = id` (its `k` arguments are on top of the stack, argument 0 on top); evaluating a sub-term with `j` more
cells on the stack shifts the depths by `j`; `letE` binds the new variable at depth 0.  Arguments of a call are
evaluated *last to first*, so that the argument list ends up on the stack with argument 0 on top.

Code of a function: `compile id body ++ [ret]`.  Program: `[lit main, call k, halt] ++` the functions `0 … N-1`
in order; `ft f` is the address of the code of `f`.
-/

namespace Lax689794Proofs.Fun.VM

def shiftDep (k : ℕ) (dep : ℕ → ℕ) : ℕ → ℕ := fun i => dep i + k

def letDep (dep : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => dep i + 1

mutual
/-- Code of a term under the depth function `dep`; it leaves the value on top of the stack. -/
def compile (dep : ℕ → ℕ) : Tm → List Instr
  | .lit n => [.lit n]
  | .var i => [.var (dep i)]
  | .add a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.add])
  | .sub a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.sub])
  | .mul a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.mul])
  | .lt a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.lt])
  | .eq a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.eq])
  | .cons a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.cons])
  | .fst a => compile dep a ++ [.fst]
  | .snd a => compile dep a ++ [.snd]
  | .isNat a => compile dep a ++ [.isNat]
  | .ite c t e =>
    compile dep c ++ (Instr.jz ((compile dep t).length + 1) :: (compile dep t ++
      (Instr.jmp (compile dep e).length :: compile dep e)))
  | .letE a b => compile dep a ++ (compile (letDep dep) b ++ [.slide])
  | .call f args => compileArgs dep args ++ [.lit f, .call args.length]
  | .callv ft args =>
    compileArgs dep args ++ (compile (shiftDep args.length dep) ft ++ [.call args.length])
/-- Code of an argument list: last argument first, leaving the arguments on the stack, argument 0 on top. -/
def compileArgs (dep : ℕ → ℕ) : List Tm → List Instr
  | [] => []
  | t :: ts => compileArgs dep ts ++ compile (shiftDep ts.length dep) t
end

/-- The code of the table entry `f`: its body followed by `ret`; `halt` if `f` is not in the table. -/
def funCode (Δ : ℕ → Option Tm) (f : ℕ) : List Instr :=
  match Δ f with
  | some b => compile id b ++ [.ret]
  | none => [.halt]

/-- The driver: push the function id of `main`, call it with `k` arguments already on the stack, stop. -/
def stub (main k : ℕ) : List Instr := [.lit main, .call k, .halt]

/-- The program text for the functions `0 … N-1` with entry function `main` of arity `k`. -/
def progCode (Δ : ℕ → Option Tm) (N main k : ℕ) : List Instr :=
  stub main k ++ (List.range N).flatMap (funCode Δ)

/-- Address of the code of function `f` (functions are laid out in order after the 3-instruction stub). -/
def offset (Δ : ℕ → Option Tm) (f : ℕ) : ℕ := 3 + ((List.range f).map (fun g => (funCode Δ g).length)).sum

/-- The machine program of the table `Δ` (functions `< N`), entry `main` of arity `k`, number bound `B`. -/
def mkProg (Δ : ℕ → Option Tm) (N main k B : ℕ) : Prog where
  code := fun i => (progCode Δ N main k).getD i .halt
  ft := offset Δ
  len := (progCode Δ N main k).length
  B := B

/-- The list `l` sits in the code array of `P` at address `pc`. -/
def FitsAt (P : Prog) (pc : ℕ) (l : List Instr) : Prop :=
  pc + l.length ≤ P.len ∧ ∀ (i : ℕ) (h : i < l.length), P.code (pc + i) = l[i]

theorem FitsAt.append_left {P : Prog} {pc : ℕ} {l l' : List Instr} (h : FitsAt P pc (l ++ l')) :
    FitsAt P pc l := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 i (by simp; omega)
  rw [this]; simp [List.getElem_append_left hi]

theorem FitsAt.append_right {P : Prog} {pc : ℕ} {l l' : List Instr} (h : FitsAt P pc (l ++ l')) :
    FitsAt P (pc + l.length) l' := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 (l.length + i) (by simp; omega)
  rw [show pc + l.length + i = pc + (l.length + i) by omega, this]
  simp [List.getElem_append_right]

theorem FitsAt.tail {P : Prog} {pc : ℕ} {i : Instr} {l : List Instr} (h : FitsAt P pc (i :: l)) :
    FitsAt P (pc + 1) l := by
  have := FitsAt.append_right (l := [i]) (l' := l) (by simpa using h)
  simpa using this

theorem FitsAt.head {P : Prog} {pc : ℕ} {i : Instr} {l : List Instr} (h : FitsAt P pc (i :: l)) :
    P.code pc = i := by
  exact h.2 0 (by simp)

/-- The code array is the given list, the last element being followed by `halt`. -/
theorem fitsAt_of_sublist (L pre seg post : List Instr) (hL : L = pre ++ seg ++ post) (B : ℕ)
    (ft : ℕ → ℕ) :
    FitsAt { code := fun i => L.getD i .halt, ft := ft, len := L.length, B := B } pre.length seg := by
  subst hL
  refine ⟨by simp, fun i hi => ?_⟩
  show (pre ++ seg ++ post).getD (pre.length + i) .halt = seg[i]
  rw [List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp [List.getElem?_append_left hi, hi]

/-- Every function of the table lies in the assembled program at its offset. -/
theorem flatMap_split (Δ : ℕ → Option Tm) {N f : ℕ} (hf : f < N) :
    ∃ post, (List.range N).flatMap (funCode Δ) =
      (List.range f).flatMap (funCode Δ) ++ funCode Δ f ++ post := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hlt : f < N
    · obtain ⟨post, h⟩ := ih hlt
      exact ⟨post ++ funCode Δ N, by simp [h]⟩
    · have : f = N := by omega
      subst this
      exact ⟨[], by simp⟩

theorem offset_eq (Δ : ℕ → Option Tm) (f : ℕ) :
    offset Δ f = 3 + ((List.range f).flatMap (funCode Δ)).length := by
  simp [offset, List.length_flatMap]

/-- The program contains the code of every function `f < N` at `ft f`. -/
theorem mkProg_fits (Δ : ℕ → Option Tm) {N f : ℕ} (hf : f < N) (main k B : ℕ) :
    FitsAt (mkProg Δ N main k B) ((mkProg Δ N main k B).ft f) (funCode Δ f) := by
  obtain ⟨post, h⟩ := flatMap_split Δ hf
  have := fitsAt_of_sublist (progCode Δ N main k) (stub main k ++ (List.range f).flatMap (funCode Δ))
    (funCode Δ f) post (by simp [progCode, h]) B (offset Δ)
  have hoff : offset Δ f = (stub main k ++ (List.range f).flatMap (funCode Δ)).length := by
    rw [offset_eq]; simp [stub]; omega
  show FitsAt _ (offset Δ f) _
  rw [hoff]; exact this

/-- The stub at address 0. -/
theorem mkProg_stub (Δ : ℕ → Option Tm) (N main k B : ℕ) :
    FitsAt (mkProg Δ N main k B) 0 (stub main k) := by
  have := fitsAt_of_sublist (progCode Δ N main k) [] (stub main k) ((List.range N).flatMap (funCode Δ))
    (by simp [progCode]) B (offset Δ)
  simpa [mkProg] using this

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMSim` -/

section

/-!
# simulation `Ev ⇒ VM run` — infrastructure and the simple cases

`SimEv P ρ t v c` : whenever the code of `t` sits at the pc of a state `s` whose stack holds (a representation of)
the environment `ρ` according to the depth function `dep`, and `s` is inside the word budget `Cfg`, the machine
runs in at most `3c` steps, all states within the word bound `W`, to the state with the pc after the code, one
more value on the stack (a representation of `v`), the return stack unchanged and the heap extended by at most
`c` cells.
-/

namespace Lax689794Proofs.Fun.VM

/-! ## environments on the stack -/

/-- The environment `ρ` is on the stack `stk` (variable `i` at depth `dep i`), represented in the heap `H`. -/
def Env (B : ℕ) (H : List (ℕ × ℕ)) (dep : ℕ → ℕ) (ρ : List Val) (stk : List ℕ) : Prop :=
  ∀ i x, ρ[i]? = some x → ∃ w, stk[dep i]? = some w ∧ Rep B H w x

theorem Env.mono {B : ℕ} {H H' : List (ℕ × ℕ)} {dep ρ stk} (hH : HExt H H') (h : Env B H dep ρ stk) :
    Env B H' dep ρ stk := by
  intro i x hi
  obtain ⟨w, hw, hr⟩ := h i x hi
  exact ⟨w, hw, hr.mono hH⟩

theorem Env.push {B : ℕ} {H : List (ℕ × ℕ)} {dep ρ stk} (w : ℕ) (h : Env B H dep ρ stk) :
    Env B H (shiftDep 1 dep) ρ (w :: stk) := by
  intro i x hi
  obtain ⟨w', hw, hr⟩ := h i x hi
  exact ⟨w', by simpa [shiftDep] using hw, hr⟩

theorem Env.shift {B : ℕ} {H : List (ℕ × ℕ)} {dep ρ stk} (ws : List ℕ) (h : Env B H dep ρ stk) :
    Env B H (shiftDep ws.length dep) ρ (ws ++ stk) := by
  intro i x hi
  obtain ⟨w', hw, hr⟩ := h i x hi
  refine ⟨w', ?_, hr⟩
  rw [shiftDep, List.getElem?_append_right (by omega)]
  simpa using hw

theorem Env.letE {B : ℕ} {H : List (ℕ × ℕ)} {dep ρ stk} {u : Val} {w : ℕ} (hw : Rep B H w u)
    (h : Env B H dep ρ stk) : Env B H (letDep dep) (u :: ρ) (w :: stk) := by
  intro i x hi
  cases i with
  | zero =>
    simp at hi; subst hi
    exact ⟨w, by simp [letDep], hw⟩
  | succ i =>
    simp at hi
    obtain ⟨w', hw', hr⟩ := h i x hi
    exact ⟨w', by simpa [letDep] using hw', hr⟩

theorem Env.of_repl {B : ℕ} {H : List (ℕ × ℕ)} {ws : List ℕ} {vs : List Val} (h : RepL B H ws vs)
    (stk : List ℕ) : Env B H id vs (ws ++ stk) := by
  intro i x hi
  obtain ⟨w, hw, hr⟩ := h.get hi
  refine ⟨w, ?_, hr⟩
  have := (List.getElem?_eq_some_iff.mp hw).1
  rw [id, List.getElem?_append_left this]; exact hw

/-! ## the word budget and the conclusion -/

/-- Word budget for running a derivation of cost `c` from `s` inside the bound `W`. -/
structure Cfg (P : Prog) (W : ℕ) (s : St) (c : ℕ) : Prop where
  bd : s.Bd W
  len : P.len ≤ W
  heap : P.B + s.heap.length + c ≤ W
  stk : s.stk.length + 3 * c ≤ W
  ret : s.ret.length + 3 * c ≤ W

theorem Cfg.sub {P : Prog} {W : ℕ} {s : St} {c c' : ℕ} (h : Cfg P W s c) (hc : c' ≤ c) : Cfg P W s c' :=
  ⟨h.bd, h.len, by have := h.heap; omega, by have := h.stk; omega, by have := h.ret; omega⟩

/-- Passing from the state before a sub-run of cost `c₁` to the state after it (`s₁`): the budget for the
remaining cost `c₂`. -/
theorem Cfg.next {P : Prog} {W : ℕ} {s s₁ : St} {c c₁ c₂ : ℕ} (h : Cfg P W s c) (hc : c₁ + c₂ + 1 ≤ c)
    (hb : s₁.Bd W) (hheap : s₁.heap.length ≤ s.heap.length + c₁)
    (hstk : s₁.stk.length ≤ s.stk.length + c₁ + 1) (hret : s₁.ret.length ≤ s.ret.length) :
    Cfg P W s₁ c₂ :=
  ⟨hb, h.len, by have := h.heap; omega, by have := h.stk; omega, by have := h.ret; omega⟩

def Post (P : Prog) (W : ℕ) (s : St) (endpc : ℕ) (v : Val) (c : ℕ) : Prop :=
  ∃ n ≤ 3 * c, ∃ (w : ℕ) (H' : List (ℕ × ℕ)),
    StepsB P W n s ⟨endpc, w :: s.stk, s.ret, H'⟩ ∧ HExt s.heap H' ∧ Rep P.B H' w v ∧
      H'.length ≤ s.heap.length + c

def PostL (P : Prog) (W : ℕ) (s : St) (endpc : ℕ) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ n ≤ 3 * c, ∃ (ws : List ℕ) (H' : List (ℕ × ℕ)),
    StepsB P W n s ⟨endpc, ws ++ s.stk, s.ret, H'⟩ ∧ HExt s.heap H' ∧ RepL P.B H' ws vs ∧
      H'.length ≤ s.heap.length + c ∧ ws.length = ts.length

/-- The simulation statement for a term. -/
def SimEv (P : Prog) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∀ (dep : ℕ → ℕ) (W : ℕ) (s : St), FitsAt P s.pc (compile dep t) → Env P.B s.heap dep ρ s.stk →
    Cfg P W s c → Post P W s (s.pc + (compile dep t).length) v c

/-- The simulation statement for an argument list. -/
def SimEvL (P : Prog) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∀ (dep : ℕ → ℕ) (W : ℕ) (s : St), FitsAt P s.pc (compileArgs dep ts) → Env P.B s.heap dep ρ s.stk →
    Cfg P W s c → PostL P W s (s.pc + (compileArgs dep ts).length) ts vs c

/-! ## boundedness of updated states -/

theorem St.Bd.setStk {W : ℕ} {s : St} (h : s.Bd W) {pc : ℕ} {stk : List ℕ} (hpc : pc ≤ W)
    (hs : ∀ w ∈ stk, w ≤ W) (hl : stk.length ≤ W) : St.Bd W { s with pc := pc, stk := stk } :=
  ⟨hpc, hl, hs, h.retLen, h.ret, h.heapLen, h.heap⟩

theorem St.Bd.setPc {W : ℕ} {s : St} (h : s.Bd W) {pc : ℕ} (hpc : pc ≤ W) : St.Bd W { s with pc := pc } :=
  ⟨hpc, h.stkLen, h.stk, h.retLen, h.ret, h.heapLen, h.heap⟩

theorem St.Bd.cons {W : ℕ} {s : St} (h : s.Bd W) {pc w : ℕ} (hpc : pc ≤ W) (hw : w ≤ W)
    (hl : s.stk.length + 1 ≤ W) : St.Bd W { s with pc := pc, stk := w :: s.stk } :=
  h.setStk hpc (by simpa using ⟨hw, h.stk⟩) (by simpa using hl)

/-! ## single-step lemmas -/

theorem step_lit {P : Prog} {s : St} {n : ℕ} (h : P.code s.pc = .lit n) :
    P.step s = some ⟨s.pc + 1, n :: s.stk, s.ret, s.heap⟩ := by simp [Prog.step, h]

theorem step_var {P : Prog} {s : St} {i w : ℕ} (h : P.code s.pc = .var i) (hw : s.stk[i]? = some w) :
    P.step s = some ⟨s.pc + 1, w :: s.stk, s.ret, s.heap⟩ := by simp [Prog.step, h, hw]

theorem step_add {P : Prog} {s : St} (h : P.code s.pc = .add) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) : P.step s = some ⟨s.pc + 1, (x + y) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_sub {P : Prog} {s : St} (h : P.code s.pc = .sub) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) : P.step s = some ⟨s.pc + 1, (x - y) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_mul {P : Prog} {s : St} (h : P.code s.pc = .mul) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) : P.step s = some ⟨s.pc + 1, (x * y) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_lt {P : Prog} {s : St} (h : P.code s.pc = .lt) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) :
    P.step s = some ⟨s.pc + 1, (if x < y then 1 else 0) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_eq {P : Prog} {s : St} (h : P.code s.pc = .eq) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) :
    P.step s = some ⟨s.pc + 1, (if x = y then 1 else 0) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_cons {P : Prog} {s : St} (h : P.code s.pc = .cons) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) :
    P.step s = some ⟨s.pc + 1, (P.B + s.heap.length) :: r, s.ret, s.heap ++ [(x, y)]⟩ := by
  simp [Prog.step, h, hs]

theorem step_fst {P : Prog} {s : St} (h : P.code s.pc = .fst) (p a b : ℕ) (r : List ℕ)
    (hs : s.stk = (P.B + p) :: r) (hp : s.heap[p]? = some (a, b)) :
    P.step s = some ⟨s.pc + 1, a :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs, hp]

theorem step_snd {P : Prog} {s : St} (h : P.code s.pc = .snd) (p a b : ℕ) (r : List ℕ)
    (hs : s.stk = (P.B + p) :: r) (hp : s.heap[p]? = some (a, b)) :
    P.step s = some ⟨s.pc + 1, b :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs, hp]

theorem step_isNat {P : Prog} {s : St} (h : P.code s.pc = .isNat) (w : ℕ) (r : List ℕ)
    (hs : s.stk = w :: r) :
    P.step s = some ⟨s.pc + 1, (if w < P.B then 1 else 0) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_jz {P : Prog} {s : St} {k : ℕ} (h : P.code s.pc = .jz k) (w : ℕ) (r : List ℕ)
    (hs : s.stk = w :: r) :
    P.step s = some ⟨if w = 0 then s.pc + 1 + k else s.pc + 1, r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_jmp {P : Prog} {s : St} {k : ℕ} (h : P.code s.pc = .jmp k) :
    P.step s = some ⟨s.pc + 1 + k, s.stk, s.ret, s.heap⟩ := by
  simp [Prog.step, h]

theorem step_slide {P : Prog} {s : St} (h : P.code s.pc = .slide) (v u : ℕ) (r : List ℕ)
    (hs : s.stk = v :: u :: r) : P.step s = some ⟨s.pc + 1, v :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_call {P : Prog} {s : St} {n : ℕ} (h : P.code s.pc = .call n) (f : ℕ) (r : List ℕ)
    (hs : s.stk = f :: r) :
    P.step s = some ⟨P.ft f, r, (s.pc + 1, r.length - n) :: s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_ret {P : Prog} {s : St} (h : P.code s.pc = .ret) (w : ℕ) (r : List ℕ) (pc' hh : ℕ)
    (rs : List (ℕ × ℕ)) (hs : s.stk = w :: r) (hr : s.ret = (pc', hh) :: rs) :
    P.step s = some ⟨pc', w :: r.drop (r.length - hh), rs, s.heap⟩ := by
  simp [Prog.step, h, hs, hr]

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMSimCases` -/

section

/-!
# simulation, the cases other than calls
-/

namespace Lax689794Proofs.Fun.VM

variable {P : Prog}

theorem sim_lit {ρ : List Val} {n : ℕ} (hn : n < P.B) : SimEv P ρ (.lit n) (.nat n) 1 := by
  intro dep W s hfit henv hcfg
  have e : (compile dep (.lit n)).length = 1 := by simp [compile]
  have hfit' : FitsAt P s.pc [Instr.lit n] := by simpa [compile] using hfit
  have hlen : s.pc + 1 ≤ P.len := by simpa using hfit'.1
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hL := hcfg.len
  rw [e]
  refine ⟨1, by omega, n, s.heap, StepsB.one hcfg.bd (step_lit hfit'.head) ?_, HExt.refl _, .nat hn,
    by omega⟩
  exact hcfg.bd.cons (by omega) (by omega) (by omega)

theorem sim_var {ρ : List Val} {i : ℕ} {v : Val} (h : ρ[i]? = some v) : SimEv P ρ (.var i) v 1 := by
  intro dep W s hfit henv hcfg
  have e : (compile dep (.var i)).length = 1 := by simp [compile]
  have hfit' : FitsAt P s.pc [Instr.var (dep i)] := by simpa [compile] using hfit
  have hlen : s.pc + 1 ≤ P.len := by simpa using hfit'.1
  have hstk := hcfg.stk
  have hL := hcfg.len
  obtain ⟨w, hw, hr⟩ := henv i v h
  have hwW : w ≤ W := hcfg.bd.stk w (List.mem_of_getElem? hw)
  rw [e]
  refine ⟨1, by omega, w, s.heap, StepsB.one hcfg.bd (step_var hfit'.head hw) ?_, HExt.refl _, hr,
    by omega⟩
  exact hcfg.bd.cons (by omega) hwW (by omega)

theorem bin_sim {ρ : List Val} {a b t : Tm} {ins : Instr} {op : ℕ → ℕ → ℕ} {m n c₁ c₂ : ℕ}
    (hcode : ∀ dep, compile dep t = compile dep a ++ (compile (shiftDep 1 dep) b ++ [ins]))
    (hins : ∀ (s : St) (x y : ℕ) (r : List ℕ), P.code s.pc = ins → s.stk = y :: x :: r →
      P.step s = some ⟨s.pc + 1, op x y :: r, s.ret, s.heap⟩)
    (hres : m < P.B → n < P.B → op m n < P.B)
    (ha : SimEv P ρ a (.nat m) c₁) (hb : SimEv P ρ b (.nat n) c₂) :
    SimEv P ρ t (.nat (op m n)) (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  rw [hcode] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hrest := hfit.append_right
  have hfb : FitsAt P (s.pc + (compile dep a).length) (compile (shiftDep 1 dep) b) := hrest.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length) [ins] :=
    hrest.append_right
  have hlen := hfit.1
  have e : s.pc + (compile dep a ++ (compile (shiftDep 1 dep) b ++ [ins])).length =
      s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_singleton] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  have hc₂ : Cfg P W ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ c₂ :=
    hcfg.next (c₁ := c₁) (by omega) hs₁.bd_end hh₁ (by simp) (by simp)
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hb (shiftDep 1 dep) W
    ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ hfb ((henv.mono hx₁).push w₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  obtain ⟨rfl, hm⟩ := hr₁.nat_inv
  obtain ⟨rfl, hn⟩ := hr₂.nat_inv
  have hstep := hins ⟨s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length,
    w₂ :: w₁ :: s.stk, s.ret, H₂⟩ w₁ w₂ s.stk hfi.head rfl
  have hbd := hs₂.bd_end
  have hres' : op w₁ w₂ ≤ W := by have := hres hm hn; omega
  refine ⟨n₁ + (n₂ + 1), by omega, op w₁ w₂, H₂, hs₁.trans (hs₂.trans (StepsB.one hbd hstep ?_)),
    hx₁.trans hx₂, .nat (hres hm hn), by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hres'
  · exact hbd.stk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem sim_cons {ρ : List Val} {a b : Tm} {u v : Val} {c₁ c₂ : ℕ}
    (ha : SimEv P ρ a u c₁) (hb : SimEv P ρ b v c₂) :
    SimEv P ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hrest := hfit.append_right
  have hfb : FitsAt P (s.pc + (compile dep a).length) (compile (shiftDep 1 dep) b) := hrest.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length)
      [Instr.cons] := hrest.append_right
  have hlen := hfit.1
  have e : s.pc + (compile dep a ++ (compile (shiftDep 1 dep) b ++ [Instr.cons])).length =
      s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_singleton] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  have hc₂ : Cfg P W ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ c₂ :=
    hcfg.next (c₁ := c₁) (by omega) hs₁.bd_end hh₁ (by simp) (by simp)
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hb (shiftDep 1 dep) W
    ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ hfb ((henv.mono hx₁).push w₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  have hstep := step_cons (P := P) (s := ⟨s.pc + (compile dep a).length +
    (compile (shiftDep 1 dep) b).length, w₂ :: w₁ :: s.stk, s.ret, H₂⟩) hfi.head w₁ w₂ s.stk rfl
  have hbd := hs₂.bd_end
  have hw₁ : w₁ ≤ W := hbd.stk w₁ (by simp)
  have hw₂ : w₂ ≤ W := hbd.stk w₂ (by simp)
  refine ⟨n₁ + (n₂ + 1), by omega, P.B + H₂.length, H₂ ++ [(w₁, w₂)],
    hs₁.trans (hs₂.trans (StepsB.one hbd hstep ?_)), (hx₁.trans hx₂).trans (HExt.snoc _ _),
    .cons (p := H₂.length) (by simp) ((hr₁.mono hx₂).mono (HExt.snoc _ _)) (hr₂.mono (HExt.snoc _ _)),
    by simp; omega⟩
  refine ⟨by dsimp only; omega, by simp; omega, ?_, hbd.retLen, hbd.ret, by simp; omega, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hbd.stk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hbd.heap p hp
    · simp at hp; subst hp; exact ⟨hw₁, hw₂⟩

theorem sim_fst {ρ : List Val} {a : Tm} {u v : Val} {c : ℕ} (ha : SimEv P ρ a (.cons u v) c) :
    SimEv P ρ (.fst a) u (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.fst] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨p, a', b', rfl, hp, hra, hrb⟩ := hr₁.cons_inv
  have hbd := hs₁.bd_end
  have hstep := step_fst (P := P) (s := ⟨s.pc + (compile dep a).length, (P.B + p) :: s.stk, s.ret, H₁⟩)
    hfi.head p a' b' s.stk rfl hp
  have ha'W : a' ≤ W := (hbd.heap (a', b') (List.mem_of_getElem? hp)).1
  refine ⟨n₁ + 1, by omega, a', H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, hra, by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha'W
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

theorem sim_snd {ρ : List Val} {a : Tm} {u v : Val} {c : ℕ} (ha : SimEv P ρ a (.cons u v) c) :
    SimEv P ρ (.snd a) v (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.snd] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨p, a', b', rfl, hp, hra, hrb⟩ := hr₁.cons_inv
  have hbd := hs₁.bd_end
  have hstep := step_snd (P := P) (s := ⟨s.pc + (compile dep a).length, (P.B + p) :: s.stk, s.ret, H₁⟩)
    hfi.head p a' b' s.stk rfl hp
  have hb'W : b' ≤ W := (hbd.heap (a', b') (List.mem_of_getElem? hp)).2
  refine ⟨n₁ + 1, by omega, b', H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, hrb, by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb'W
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

theorem sim_isNatT (hB : 2 ≤ P.B) {ρ : List Val} {a : Tm} {n c : ℕ} (ha : SimEv P ρ a (.nat n) c) :
    SimEv P ρ (.isNat a) (.nat 1) (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.isNat] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  have hHB := hcfg.heap
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨rfl, hn⟩ := hr₁.nat_inv
  have hbd := hs₁.bd_end
  have hstep := step_isNat (P := P) (s := ⟨s.pc + (compile dep a).length, w :: s.stk, s.ret, H₁⟩)
    hfi.head w s.stk rfl
  simp only [if_pos hn] at hstep
  refine ⟨n₁ + 1, by omega, 1, H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, .nat (by omega), by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

theorem sim_isNatF (hB : 2 ≤ P.B) {ρ : List Val} {a : Tm} {u v : Val} {c : ℕ}
    (ha : SimEv P ρ a (.cons u v) c) : SimEv P ρ (.isNat a) (.nat 0) (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.isNat] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  have hHB := hcfg.heap
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨p, a', b', rfl, hp, hra, hrb⟩ := hr₁.cons_inv
  have hbd := hs₁.bd_end
  have hstep := step_isNat (P := P) (s := ⟨s.pc + (compile dep a).length, (P.B + p) :: s.stk, s.ret, H₁⟩)
    hfi.head (P.B + p) s.stk rfl
  simp only [if_neg (show ¬ (P.B + p < P.B) by omega)] at hstep
  refine ⟨n₁ + 1, by omega, 0, H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, .nat (by omega), by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMSimCall` -/

section

/-!
# simulation of `ite`, `letE`, argument lists, calls; the main theorem `ev_sim`
-/

namespace Lax689794Proofs.Fun.VM

variable {P : Prog}

/-- `P` contains, for every function of the table, its code (followed by `ret`) at the address `ft f`; and
function ids are bounded by the code length (they are pushed as machine words). -/
def Prog.Real (P : Prog) (Δ : ℕ → Option Tm) : Prop :=
  ∀ f body, Δ f = some body → f ≤ P.len ∧ FitsAt P (P.ft f) (compile id body ++ [.ret])

theorem sim_iteT {ρ : List Val} {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hn : n ≠ 0)
    (hc : SimEv P ρ cnd (.nat n) c₁) (ht : SimEv P ρ t v c₂) :
    SimEv P ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfc : FitsAt P s.pc (compile dep cnd) := hfit.append_left
  have hr1 := hfit.append_right
  have hjz := hr1.head
  have hr2 := hr1.tail
  have hft : FitsAt P (s.pc + (compile dep cnd).length + 1) (compile dep t) := hr2.append_left
  have hr3 := hr2.append_right
  have hjmp := hr3.head
  have hlen := hfit.1
  have e : s.pc + (compile dep cnd ++ (Instr.jz ((compile dep t).length + 1) ::
      (compile dep t ++ (Instr.jmp (compile dep e).length :: compile dep e)))).length =
      s.pc + (compile dep cnd).length + 1 + (compile dep t).length + 1 + (compile dep e).length := by
    simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := hc dep W s hfc henv (hcfg.sub (by omega))
  obtain ⟨rfl, hnB⟩ := hr₁.nat_inv
  have hbd := hs₁.bd_end
  have hstep := step_jz (P := P) (s := ⟨s.pc + (compile dep cnd).length, w₁ :: s.stk, s.ret, H₁⟩)
    hjz w₁ s.stk rfl
  simp only [if_neg hn] at hstep
  have hbd₂ : St.Bd W ⟨s.pc + (compile dep cnd).length + 1, s.stk, s.ret, H₁⟩ :=
    hbd.setStk (by omega) (fun x hx => hbd.stk x (List.mem_cons_of_mem _ hx)) (by omega)
  have hc₂ : Cfg P W ⟨s.pc + (compile dep cnd).length + 1, s.stk, s.ret, H₁⟩ c₂ :=
    ⟨hbd₂, hL, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := ht dep W
    ⟨s.pc + (compile dep cnd).length + 1, s.stk, s.ret, H₁⟩ hft (henv.mono hx₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  have hstep2 := step_jmp (P := P) (s := ⟨s.pc + (compile dep cnd).length + 1 + (compile dep t).length,
    w₂ :: s.stk, s.ret, H₂⟩) hjmp
  have hbd₄ := hs₂.bd_end
  refine ⟨n₁ + (n₂ + 1 + 1), by omega, w₂, H₂,
    hs₁.trans (StepsB.step hbd hstep (hs₂.trans (StepsB.one hbd₄ hstep2 ?_))),
    hx₁.trans hx₂, hr₂, by omega⟩
  exact hbd₄.setPc (by omega)

theorem sim_iteF {ρ : List Val} {cnd t e : Tm} {v : Val} {c₁ c₂ : ℕ}
    (hc : SimEv P ρ cnd (.nat 0) c₁) (he : SimEv P ρ e v c₂) :
    SimEv P ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfc : FitsAt P s.pc (compile dep cnd) := hfit.append_left
  have hr1 := hfit.append_right
  have hjz := hr1.head
  have hr2 := hr1.tail
  have hr3 := hr2.append_right
  have hr4 := hr3.tail
  have hfe : FitsAt P (s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1))
      (compile dep e) := by
    have := hr4
    rwa [show s.pc + (compile dep cnd).length + 1 + (compile dep t).length + 1 =
      s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1) by omega] at this
  have hlen := hfit.1
  have e : s.pc + (compile dep cnd ++ (Instr.jz ((compile dep t).length + 1) ::
      (compile dep t ++ (Instr.jmp (compile dep e).length :: compile dep e)))).length =
      s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1) + (compile dep e).length := by
    simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := hc dep W s hfc henv (hcfg.sub (by omega))
  obtain ⟨rfl, hnB⟩ := hr₁.nat_inv
  have hbd := hs₁.bd_end
  have hstep := step_jz (P := P) (s := ⟨s.pc + (compile dep cnd).length, 0 :: s.stk, s.ret, H₁⟩)
    hjz 0 s.stk rfl
  have hbd₂ : St.Bd W ⟨s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1), s.stk, s.ret, H₁⟩ :=
    hbd.setStk (by omega) (fun x hx => hbd.stk x (List.mem_cons_of_mem _ hx)) (by omega)
  have hc₂ : Cfg P W ⟨s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1), s.stk, s.ret, H₁⟩
      c₂ := ⟨hbd₂, hL, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := he dep W
    ⟨s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1), s.stk, s.ret, H₁⟩ hfe
    (henv.mono hx₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  refine ⟨n₁ + (n₂ + 1), by omega, w₂, H₂, hs₁.trans (StepsB.step hbd hstep hs₂), hx₁.trans hx₂, hr₂,
    by omega⟩

theorem sim_let {ρ : List Val} {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : SimEv P ρ a u c₁)
    (hb : SimEv P (u :: ρ) b v c₂) : SimEv P ρ (.letE a b) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hrest := hfit.append_right
  have hfb : FitsAt P (s.pc + (compile dep a).length) (compile (letDep dep) b) := hrest.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length + (compile (letDep dep) b).length) [Instr.slide] :=
    hrest.append_right
  have hlen := hfit.1
  have e : s.pc + (compile dep a ++ (compile (letDep dep) b ++ [Instr.slide])).length =
      s.pc + (compile dep a).length + (compile (letDep dep) b).length + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_singleton] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  have hc₂ : Cfg P W ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ c₂ :=
    hcfg.next (c₁ := c₁) (by omega) hs₁.bd_end hh₁ (by simp) (by simp)
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hb (letDep dep) W
    ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ hfb (Env.letE hr₁ (henv.mono hx₁)) hc₂
  dsimp only at hs₂ hh₂ hx₂
  have hstep := step_slide (P := P) (s := ⟨s.pc + (compile dep a).length + (compile (letDep dep) b).length,
    w₂ :: w₁ :: s.stk, s.ret, H₂⟩) hfi.head w₂ w₁ s.stk rfl
  have hbd := hs₂.bd_end
  refine ⟨n₁ + (n₂ + 1), by omega, w₂, H₂, hs₁.trans (hs₂.trans (StepsB.one hbd hstep ?_)),
    hx₁.trans hx₂, hr₂, by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hbd.stk x (by simp)
  · exact hbd.stk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

/-! ## argument lists -/

theorem sim_evl_nil {ρ : List Val} : SimEvL P ρ [] [] 0 := by
  intro dep W s hfit henv hcfg
  refine ⟨0, by omega, [], s.heap, ?_, HExt.refl _, .nil, by omega, rfl⟩
  simpa [compileArgs] using StepsB.refl hcfg.bd

theorem sim_evl_cons {ρ : List Val} {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ}
    (hlen : ts.length ≤ c₂) (ht : SimEv P ρ t v c₁) (hts : SimEvL P ρ ts vs c₂) :
    SimEvL P ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  intro dep W s hfit henv hcfg
  simp only [compileArgs] at hfit ⊢
  have hfa : FitsAt P s.pc (compileArgs dep ts) := hfit.append_left
  have hfb : FitsAt P (s.pc + (compileArgs dep ts).length) (compile (shiftDep ts.length dep) t) :=
    hfit.append_right
  have hlen' := hfit.1
  have e : s.pc + (compileArgs dep ts ++ compile (shiftDep ts.length dep) t).length =
      s.pc + (compileArgs dep ts).length + (compile (shiftDep ts.length dep) t).length := by
    simp; omega
  rw [e]
  simp only [List.length_append] at hlen'
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, ws, H₁, hs₁, hx₁, hr₁, hh₁, hwl⟩ := hts dep W s hfa henv (hcfg.sub (by omega))
  have hbd := hs₁.bd_end
  have hc₂ : Cfg P W ⟨s.pc + (compileArgs dep ts).length, ws ++ s.stk, s.ret, H₁⟩ c₁ :=
    ⟨hbd, hL, by dsimp only; omega, by simp; omega, by dsimp only; omega⟩
  have henv' : Env P.B H₁ (shiftDep ts.length dep) ρ (ws ++ s.stk) := by
    have := (henv.mono hx₁).shift ws
    rwa [hwl] at this
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := ht (shiftDep ts.length dep) W
    ⟨s.pc + (compileArgs dep ts).length, ws ++ s.stk, s.ret, H₁⟩ hfb henv' hc₂
  dsimp only at hs₂ hh₂ hx₂
  refine ⟨n₁ + n₂, by omega, w :: ws, H₂, hs₁.trans hs₂, hx₁.trans hx₂,
    .cons hr₂ (hr₁.mono hx₂), by omega, by simp [hwl]⟩

/-! ## calls -/

/-- From the state right after the argument words and the function id were pushed, up to the return. -/
theorem callee_run {Δ : ℕ → Option Tm} (hreal : P.Real Δ) {f : ℕ} {body : Tm} {vs : List Val} {v : Val}
    {c₂ W : ℕ} (hΔ : Δ f = some body) (hbody : SimEv P vs body v c₂) {ws stk₀ : List ℕ}
    {ret₀ : List (ℕ × ℕ)} {H : List (ℕ × ℕ)} {pcc : ℕ}
    (hcode : P.code pcc = .call ws.length) (hrep : RepL P.B H ws vs)
    (hbd : St.Bd W ⟨pcc, f :: (ws ++ stk₀), ret₀, H⟩)
    (hL : P.len ≤ W) (hpc : pcc + 1 ≤ P.len) (hheap : P.B + H.length + c₂ ≤ W)
    (hstk : (ws ++ stk₀).length + 3 * c₂ ≤ W) (hret : ret₀.length + 1 + 3 * c₂ ≤ W) :
    ∃ n ≤ 3 * c₂ + 2, ∃ (w : ℕ) (H' : List (ℕ × ℕ)),
      StepsB P W n ⟨pcc, f :: (ws ++ stk₀), ret₀, H⟩ ⟨pcc + 1, w :: stk₀, ret₀, H'⟩ ∧ HExt H H' ∧
        Rep P.B H' w v ∧ H'.length ≤ H.length + c₂ := by
  obtain ⟨hfl, hfit⟩ := hreal f body hΔ
  have hfit' : FitsAt P (P.ft f) (compile id body) := hfit.append_left
  have hfret : FitsAt P (P.ft f + (compile id body).length) [Instr.ret] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen
  have hstep := step_call (P := P) (s := ⟨pcc, f :: (ws ++ stk₀), ret₀, H⟩) hcode f (ws ++ stk₀) rfl
  have hsub : (ws ++ stk₀).length - ws.length = stk₀.length := by simp
  simp only [hsub] at hstep
  have hws : ∀ x ∈ ws ++ stk₀, x ≤ W := fun x hx => hbd.stk x (List.mem_cons_of_mem _ hx)
  have hbd₃ : St.Bd W ⟨P.ft f, ws ++ stk₀, (pcc + 1, stk₀.length) :: ret₀, H⟩ := by
    refine ⟨by show P.ft f ≤ W; omega, by show (ws ++ stk₀).length ≤ W; omega, hws, by simp; omega, ?_, hbd.heapLen, hbd.heap⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by omega, by simp at hstk; omega⟩
    · exact hbd.ret p hp
  have hc₃ : Cfg P W ⟨P.ft f, ws ++ stk₀, (pcc + 1, stk₀.length) :: ret₀, H⟩ c₂ :=
    ⟨hbd₃, hL, by dsimp only; omega, by dsimp only; omega, by simp; omega⟩
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hbody id W
    ⟨P.ft f, ws ++ stk₀, (pcc + 1, stk₀.length) :: ret₀, H⟩ hfit' (Env.of_repl hrep stk₀) hc₃
  dsimp only at hs₂ hh₂ hx₂
  have hbd₄ := hs₂.bd_end
  have hstep2 := step_ret (P := P) (s := ⟨P.ft f + (compile id body).length, w :: (ws ++ stk₀),
    (pcc + 1, stk₀.length) :: ret₀, H₂⟩) hfret.head w (ws ++ stk₀) (pcc + 1) stk₀.length ret₀ rfl rfl
  have hdrop : (ws ++ stk₀).drop ((ws ++ stk₀).length - stk₀.length) = stk₀ := by
    rw [List.length_append, Nat.add_sub_cancel]; exact List.drop_left ..
  simp only [hdrop] at hstep2
  refine ⟨(n₂ + 1) + 1, by omega, w, H₂, StepsB.step hbd hstep (hs₂.trans (StepsB.one hbd₄ hstep2 ?_)),
    hx₂, hr₂, by omega⟩
  refine ⟨by show pcc + 1 ≤ W; omega, ?_, ?_, ?_, ?_, hbd₄.heapLen, hbd₄.heap⟩
  · have := hbd₄.stkLen; simp at this ⊢; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbd₄.stk x (by simp)
    · exact hbd₄.stk x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  · have := hbd₄.retLen; simp at this ⊢; omega
  · intro p hp
    exact hbd₄.ret p (List.mem_cons_of_mem _ hp)

theorem sim_call {Δ : ℕ → Option Tm} (hreal : P.Real Δ) {ρ : List Val} {f : ℕ} {args : List Tm}
    {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ} (hlen : args.length ≤ c₁)
    (hargs : SimEvL P ρ args vs c₁) (hΔ : Δ f = some body) (hbody : SimEv P vs body v c₂) :
    SimEv P ρ (.call f args) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compileArgs dep args) := hfit.append_left
  have hr := hfit.append_right
  have hlit : P.code (s.pc + (compileArgs dep args).length) = .lit f := hr.head
  have hcall : P.code (s.pc + (compileArgs dep args).length + 1) = .call args.length := hr.tail.head
  have hlen' := hfit.1
  have e : s.pc + (compileArgs dep args ++ [Instr.lit f, Instr.call args.length]).length =
      s.pc + (compileArgs dep args).length + 1 + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  have hfW : f ≤ W := Nat.le_trans (hreal f body hΔ).1 hL
  obtain ⟨n₁, hn₁, ws, H₁, hs₁, hx₁, hr₁, hh₁, hwl⟩ := hargs dep W s hfa henv (hcfg.sub (by omega))
  have hbd := hs₁.bd_end
  have hstep := step_lit (P := P) (s := ⟨s.pc + (compileArgs dep args).length, ws ++ s.stk, s.ret, H₁⟩) hlit
  have hbd₂ : St.Bd W ⟨s.pc + (compileArgs dep args).length + 1, f :: (ws ++ s.stk), s.ret, H₁⟩ :=
    hbd.setStk (by omega) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hfW
      · exact hbd.stk x hx) (by simp; omega)
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := callee_run hreal hΔ hbody
    (ws := ws) (stk₀ := s.stk) (ret₀ := s.ret) (H := H₁) (pcc := s.pc + (compileArgs dep args).length + 1)
    (by rw [hwl]; exact hcall) hr₁ hbd₂ hL (by omega) (by omega) (by simp; omega) (by omega)
  refine ⟨n₁ + (n₂ + 1), by omega, w, H₂, hs₁.trans (StepsB.step hbd hstep hs₂), hx₁.trans hx₂, hr₂,
    by omega⟩

theorem sim_callv {Δ : ℕ → Option Tm} (hreal : P.Real Δ) {ρ : List Val} {ft : Tm} {f : ℕ}
    {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ} (hlen : args.length ≤ c₁)
    (hf : SimEv P ρ ft (.nat f) c₀) (hargs : SimEvL P ρ args vs c₁) (hΔ : Δ f = some body)
    (hbody : SimEv P vs body v c₂) : SimEv P ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compileArgs dep args) := hfit.append_left
  have hrest := hfit.append_right
  have hff : FitsAt P (s.pc + (compileArgs dep args).length) (compile (shiftDep args.length dep) ft) :=
    hrest.append_left
  have hcall : P.code (s.pc + (compileArgs dep args).length + (compile (shiftDep args.length dep) ft).length)
      = .call args.length := hrest.append_right.head
  have hlen' := hfit.1
  have e : s.pc + (compileArgs dep args ++ (compile (shiftDep args.length dep) ft ++
      [Instr.call args.length])).length =
      s.pc + (compileArgs dep args).length + (compile (shiftDep args.length dep) ft).length + 1 := by
    simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, ws, H₁, hs₁, hx₁, hr₁, hh₁, hwl⟩ := hargs dep W s hfa henv (hcfg.sub (by omega))
  have hbd := hs₁.bd_end
  have hc₂ : Cfg P W ⟨s.pc + (compileArgs dep args).length, ws ++ s.stk, s.ret, H₁⟩ c₀ :=
    ⟨hbd, hL, by dsimp only; omega, by simp; omega, by dsimp only; omega⟩
  have henv' : Env P.B H₁ (shiftDep args.length dep) ρ (ws ++ s.stk) := by
    have := (henv.mono hx₁).shift ws
    rwa [hwl] at this
  obtain ⟨n₃, hn₃, wf, H₃, hs₃, hx₃, hr₃, hh₃⟩ := hf (shiftDep args.length dep) W
    ⟨s.pc + (compileArgs dep args).length, ws ++ s.stk, s.ret, H₁⟩ hff henv' hc₂
  dsimp only at hs₃ hh₃ hx₃
  obtain ⟨rfl, hfB⟩ := hr₃.nat_inv
  have hbd₃ := hs₃.bd_end
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := callee_run hreal hΔ hbody
    (ws := ws) (stk₀ := s.stk) (ret₀ := s.ret) (H := H₃)
    (pcc := s.pc + (compileArgs dep args).length + (compile (shiftDep args.length dep) ft).length)
    (by rw [hwl]; exact hcall) (hr₁.mono hx₃) hbd₃ hL (by omega) (by omega) (by simp; omega)
    (by omega)
  refine ⟨n₁ + (n₃ + n₂), by omega, w, H₂, hs₁.trans (hs₃.trans hs₂), (hx₁.trans hx₃).trans hx₂, hr₂,
    by omega⟩

/-! ## the main theorem -/

theorem _root_.Lax689794Proofs.Fun.Ev.pos {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ}
    (h : Ev Δ B ρ t v c) : 1 ≤ c := by
  cases h <;> omega

theorem _root_.Lax689794Proofs.Fun.EvL.len_eq_le {Δ : ℕ → Option Tm} {B : ℕ} :
    ∀ (ts : List Tm) {ρ : List Val} {vs : List Val} {c : ℕ}, EvL Δ B ρ ts vs c →
      vs.length = ts.length ∧ ts.length ≤ c
  | [], _, _, _, h => by cases h; simp
  | t :: ts, _, _, _, h => by
    cases h with
    | cons h₁ h₂ =>
      have := h₁.pos
      have := EvL.len_eq_le ts h₂
      simp; omega

/-- **The simulation theorem**: every big-step derivation of the fragment is simulated by the machine. -/
theorem ev_sim {Δ : ℕ → Option Tm} (hB : 2 ≤ P.B) (hreal : P.Real Δ) {ρ : List Val} {t : Tm} {v : Val}
    {c : ℕ} (h : Ev Δ P.B ρ t v c) : SimEv P ρ t v c :=
  Ev.rec (motive_1 := fun ρ t v c _ => SimEv P ρ t v c)
    (motive_2 := fun ρ ts vs c _ => SimEvL P ρ ts vs c)
    (fun hn => sim_lit hn)
    (fun hi => sim_var hi)
    (fun _ _ hm iha ihb => bin_sim (op := (· + ·)) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_add hc x y r hs) (fun _ _ => hm) iha ihb)
    (fun _ _ iha ihb => bin_sim (op := (· - ·)) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_sub hc x y r hs) (fun h _ => by omega) iha ihb)
    (fun _ _ hm iha ihb => bin_sim (op := (· * ·)) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_mul hc x y r hs) (fun _ _ => hm) iha ihb)
    (fun _ _ iha ihb => bin_sim (op := fun x y => if x < y then 1 else 0) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_lt hc x y r hs) (fun _ _ => by split <;> omega) iha ihb)
    (fun _ _ iha ihb => bin_sim (op := fun x y => if x = y then 1 else 0) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_eq hc x y r hs) (fun _ _ => by split <;> omega) iha ihb)
    (fun _ _ iha ihb => sim_cons iha ihb)
    (fun _ iha => sim_fst iha)
    (fun _ iha => sim_snd iha)
    (fun _ iha => sim_isNatT hB iha)
    (fun _ iha => sim_isNatF hB iha)
    (fun _ hn _ ihc iht => sim_iteT hn ihc iht)
    (fun _ _ ihc ihe => sim_iteF ihc ihe)
    (fun _ _ iha ihb => sim_let iha ihb)
    (fun hargs hΔ _ ihargs ihbody => sim_call hreal (hargs.len_eq_le).2 ihargs hΔ ihbody)
    (fun _ hargs hΔ _ ihf ihargs ihbody => sim_callv hreal (hargs.len_eq_le).2 ihf ihargs hΔ ihbody)
    sim_evl_nil
    (fun _ hts iht ihts => sim_evl_cons (hts.len_eq_le).2 iht ihts)
    h

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMTop` -/

section

/-!
# the top-level theorem — `Runs Δ B f xs y c` ⇒ the machine halts with a representation of `y`

The program `mkProg Δ N main k B` (stub + all functions `< N` of the table) started with `k` argument words on
the stack (representing `xs`, argument 0 on top), stops at pc `2` (the `halt` of the stub) with one word on the
stack representing `y`, after at most `3c + 3` steps; the heap only grew (by at most `c` cells); and all machine
naturals stay `≤ W₀ + len + B + 3c + 3`, where `W₀` bounds the naturals of the initial state.
-/

namespace Lax689794Proofs.Fun.VM

theorem funCode_length_pos (Δ : ℕ → Option Tm) (f : ℕ) : 1 ≤ (funCode Δ f).length := by
  unfold funCode; cases Δ f <;> simp

theorem le_offset (Δ : ℕ → Option Tm) (f : ℕ) : f ≤ offset Δ f := by
  rw [offset_eq]
  induction f with
  | zero => omega
  | succ f ih =>
    rw [List.range_succ, List.flatMap_append]
    have := funCode_length_pos Δ f
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-- Words are bounded by the heap: a representation of a value uses only words `< B + |H|`. -/
theorem Rep.lt {B : ℕ} {H : List (ℕ × ℕ)} {w : ℕ} {v : Val} (h : Rep B H w v) : w < B + H.length := by
  cases h with
  | nat hn => omega
  | cons hp _ _ =>
    have := (List.getElem?_eq_some_iff.mp hp).1
    omega

/-! ## building representations (for the loader of V3) -/

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMRamTop` -/

section

/-!
# compilability, initial states, and `vm_ram_correct`
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## `Com.Ok` for the layout, block by block -/

theorem ok_bHalt : Com.Ok Lvm bHalt := by unfold bHalt; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bLit : Com.Ok Lvm bLit := by unfold bLit; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bVar : Com.Ok Lvm bVar := by unfold bVar; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bBin (o : Bop) : Com.Ok Lvm (bBin o) := by unfold bBin; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bLt : Com.Ok Lvm bLt := by unfold bLt; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bEq : Com.Ok Lvm bEq := by unfold bEq; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bCons : Com.Ok Lvm bCons := by unfold bCons; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bFst : Com.Ok Lvm bFst := by unfold bFst; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bSnd : Com.Ok Lvm bSnd := by unfold bSnd; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bIsNat : Com.Ok Lvm bIsNat := by unfold bIsNat; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bJz : Com.Ok Lvm bJz := by unfold bJz; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bJmp : Com.Ok Lvm bJmp := by unfold bJmp; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bSlide : Com.Ok Lvm bSlide := by unfold bSlide; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bCall : Com.Ok Lvm bCall := by unfold bCall; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bRet : Com.Ok Lvm bRet := by unfold bRet; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bFetch : Com.Ok Lvm bFetch := by unfold bFetch; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_blkOp (j : ℕ) : Com.Ok Lvm (blkOp j) := by
  unfold blkOp
  split
  all_goals first
    | exact ok_bHalt
    | exact ok_bLit
    | exact ok_bVar
    | exact ok_bBin _
    | exact ok_bLt
    | exact ok_bEq
    | exact ok_bCons
    | exact ok_bFst
    | exact ok_bSnd
    | exact ok_bIsNat
    | exact ok_bJz
    | exact ok_bJmp
    | exact ok_bSlide
    | exact ok_bCall
    | exact ok_bRet

theorem ok_dispatchFrom : ∀ (f k : ℕ), Com.Ok Lvm (dispatchFrom k f) := by
  intro f
  induction f with
  | zero => intro k; simpa [dispatchFrom] using ok_blkOp k
  | succ f ih =>
    intro k
    simp only [dispatchFrom, Com.Ok]
    refine ⟨?_, ok_blkOp k, ih (k + 1)⟩
    simp [Cond.Ok, Expr.Ok, condExpr, Lvm]

/-- **The interpreter compiles under the layout `Lvm`.** -/
theorem ok_vmLoop : Com.Ok Lvm vmLoop := by
  unfold vmLoop
  simp only [Com.Ok]
  refine ⟨by simp [Cond.Ok, Expr.Ok, condExpr, Lvm], ?_⟩
  unfold bBody
  exact ⟨ok_bFetch, ok_dispatchFrom 16 0⟩

/-! ## Compilability is monotone in the layout (V3 extends `Lvm` by its reader/writer names) -/

theorem expr_ok_mono {L L' : Layout} (hs : ∀ x ∈ L.scalars, x ∈ L'.scalars)
    (ha : ∀ a ∈ L.arrays, a ∈ L'.arrays) (ht : L.temps ≤ L'.temps) :
    ∀ (e : Expr) (d : ℕ), Expr.Ok L e d → Expr.Ok L' e d := by
  intro e
  induction e with
  | lit n => intro d _; exact Expr.ok_lit _ _ _
  | var x => intro d h; exact hs x h
  | get a i ih => intro d h; exact ⟨ha a h.1, ih d h.2.1, by have := h.2.2; omega⟩
  | bin o e f ihe ihf => intro d h; exact ⟨ihf d h.1, ihe (d + 1) h.2.1, by have := h.2.2; omega⟩

theorem com_ok_mono {L L' : Layout} (hs : ∀ x ∈ L.scalars, x ∈ L'.scalars)
    (ha : ∀ a ∈ L.arrays, a ∈ L'.arrays) (ht : L.temps ≤ L'.temps) :
    ∀ c : Com, Com.Ok L c → Com.Ok L' c := by
  have hE := expr_ok_mono hs ha ht
  have hC : ∀ (b : Cond) (d : ℕ), Cond.Ok L b d → Cond.Ok L' b d := by
    intro b d h; exact hE _ _ h
  intro c
  induction c with
  | skip => intro _; exact Com.ok_skip _
  | assign x e => intro h; exact ⟨hs x h.1, hE _ _ h.2⟩
  | store a i e => intro h; exact ⟨ha a h.1, hE _ _ h.2.1, hE _ _ h.2.2.1, by have := h.2.2.2; omega⟩
  | seq c d ihc ihd => intro h; exact ⟨ihc h.1, ihd h.2⟩
  | ite b c d ihc ihd => intro h; exact ⟨hC b 0 h.1, ihc h.2.1, ihd h.2.2⟩
  | «while» b c ih => intro h; exact ⟨hC b 0 h.1, ih h.2⟩
  | read x => intro h; exact hs x h
  | write e => intro h; exact ⟨hE _ _ h.1, by have := h.2; omega⟩

/-! ## Initial and final states -/

/-- **What the loader (V3) must establish, part 1.**  An initial configuration `⟨0, stk, [], H⟩` is represented as
soon as the scalars are right and the stack and the heap sit in their arrays. -/
theorem Abs.init {σ : Lax808846Proofs.Imp.Env} {stk : List ℕ} {H : List (ℕ × ℕ)} (hpc : σ.vars "pc" = 0)
    (hsp : σ.vars "sp" = stk.length) (hrp : σ.vars "rp" = 0) (hhp : σ.vars "hp" = H.length)
    (hstk : Pfx stk.reverse (σ.arrs "STK")) (hha : Pfx (H.map Prod.fst) (σ.arrs "HA"))
    (hhb : Pfx (H.map Prod.snd) (σ.arrs "HB")) : Abs ⟨0, stk, [], H⟩ σ :=
  ⟨hpc, hsp, by simpa using hrp, hhp, hstk, Pfx.nil _, Pfx.nil _, hha, hhb⟩

/-- **What the loader (V3) must establish, part 2.**  The constants: the code, operand and function-table
arrays are the `W + 1` first cells of the program; the other five arrays have length `W + 1`; `B` holds `P.B`;
every operand of the program is `< Bi`. -/
theorem Cst.of_arrays {P : Prog} {W Bi : ℕ} {σ : Lax808846Proofs.Imp.Env} (htb : σ.vars "B" = P.B)
    (hOP : σ.arrs "OP" = arrOf (W + 1) (fun i => opc (P.code i)))
    (hOA : σ.arrs "OA" = arrOf (W + 1) (fun i => opa (P.code i)))
    (hFT : σ.arrs "FT" = arrOf (W + 1) P.ft)
    (hlen : ∀ a ∈ ["STK", "RETPC", "RETH", "HA", "HB"], (σ.arrs a).length = W + 1)
    (hopa : ∀ i, i ≤ W → opa (P.code i) < Bi) (hbW : P.B ≤ W) (hbi : W + 18 ≤ Bi) : Cst P W Bi σ where
  tb := htb
  op := fun i hi => by rw [hOP, getElem?_arrOf _ (by omega)]
  oa := fun i hi => by rw [hOA, getElem?_arrOf _ (by omega)]
  ft := fun i hi => by rw [hFT, getElem?_arrOf _ (by omega)]
  opa_lt := hopa
  len := fun a ha => by
    simp only [arrNames, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hOP]; simp
    · rw [hOA]; simp
    · rw [hFT]; simp
    all_goals exact hlen _ (by simp)
  bW := hbW
  bi := hbi

/-- The result of a finished run: the stack has the result on top, above the untouched `stk₀`. -/
theorem Abs.result {σ : Lax808846Proofs.Imp.Env} {w : ℕ} {stk₀ : List ℕ} {H' : List (ℕ × ℕ)}
    (hA : Abs ⟨2, w :: stk₀, [], H'⟩ σ) :
    σ.vars "sp" = stk₀.length + 1 ∧ (σ.arrs "STK")[stk₀.length]? = some w := by
  refine ⟨by simpa using hA.sp, ?_⟩
  have := hA.stk (stk₀.length) (by simp)
  simpa using this

/-! ## The combined theorem -/

end Lax689794Proofs.Fun.VM.Ram

end

end SourceModule86


-- Lax689794Proofs.Fun.VMSolveGuard
section SourceModule87

/-! ### `Lax689794Proofs.Fun.VMLoadCode` -/

section

/-!
# the loaded program — a function-entry table cut off at `N`, and `vm_ram_correct` for it

`vm_ram_correct` (V2) is stated for `mkProg Δ N main k B`, whose entry table `ft f = offset Δ f` is defined for *all*
`f`.  Its `Cst` therefore asks the array `FT` to be correct on the whole range `0 … W`, and `W` is (a multiple of) the
run-time word bound, which is *not* affordable to fill.  The function ids that a run ever calls are all `< N`
(`Δ f = some _`), so nothing is lost by cutting the table: `mkProgF` is `mkProg` with `ft f = 0` for `f ≥ N`, and the
V1/V2 proofs go through verbatim (they only use `Prog.Real` and the stub).  Here the two theorems are re-stated for it.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- The IMP+ environment (`Env` alone means the VM's `Env`, in this namespace). -/
abbrev IEnv : Type := Lax808846Proofs.Imp.Env

/-- `mkProg` with the entry table cut off at `N` (`ft f = 0` for `f ≥ N`, where `Δ f = none`). -/
def mkProgF (Δ : ℕ → Option Tm) (N main k B : ℕ) : Prog :=
  { mkProg Δ N main k B with ft := fun f => if f < N then offset Δ f else 0 }

theorem mkProgF_ft (Δ : ℕ → Option Tm) (N main k B f : ℕ) :
    (mkProgF Δ N main k B).ft f = if f < N then offset Δ f else 0 := rfl

theorem mkProgF_real (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) (main k B : ℕ) :
    (mkProgF Δ N main k B).Real Δ := by
  intro f body hf
  have hfN : f < N := by
    by_contra h
    have := hN f (by omega); rw [this] at hf; simp at hf
  have hfit := mkProg_fits Δ hfN main k B
  have hcode : funCode Δ f = compile id body ++ [.ret] := by simp [funCode, hf]
  rw [hcode] at hfit
  have hft : (mkProgF Δ N main k B).ft f = offset Δ f := by rw [mkProgF_ft, if_pos hfN]
  have h1 := hfit.1
  have h2 := le_offset Δ f
  have hft' : (mkProg Δ N main k B).ft f = offset Δ f := rfl
  refine ⟨?_, ?_⟩
  · show f ≤ (mkProg Δ N main k B).len
    omega
  · rw [hft]
    rw [hft'] at hfit
    exact hfit

theorem mkProgF_stub (Δ : ℕ → Option Tm) (N main k B : ℕ) :
    FitsAt (mkProgF Δ N main k B) 0 (stub main k) := mkProg_stub Δ N main k B

/-- V1 (`vm_runs`) for any program that realizes the table and starts with the stub. -/
theorem vm_runs_gen {P : Prog} (Δ : ℕ → Option Tm) (hreal : P.Real Δ) {main : ℕ} {xs : List Val}
    (hstub : FitsAt P 0 (stub main xs.length)) (hB : 2 ≤ P.B) {y : Val} {c : ℕ}
    (h : Runs Δ P.B main xs y c) {ws stk₀ : List ℕ}
    {H : List (ℕ × ℕ)} (hrep : RepL P.B H ws xs) {W : ℕ}
    (hbd : St.Bd W ⟨0, ws ++ stk₀, [], H⟩) (hL : P.len ≤ W)
    (hheap : P.B + H.length + c ≤ W) (hstk : (ws ++ stk₀).length + 3 * c ≤ W) (hret : 3 * c + 1 ≤ W) :
    ∃ n ≤ 3 * c + 3, ∃ (w : ℕ) (H' : List (ℕ × ℕ)),
      StepsB P W n ⟨0, ws ++ stk₀, [], H⟩ ⟨2, w :: stk₀, [], H'⟩ ∧
        HExt H H' ∧ Rep P.B H' w y ∧ H'.length ≤ H.length + c := by
  obtain ⟨body, hΔ, c', hc', hev⟩ := h
  have hsim := ev_sim hB hreal hev
  have hpos := hev.pos
  have hlen3 : 3 ≤ P.len := by simpa [stub] using hstub.1
  have hcode0 : P.code 0 = .lit main := by simpa [stub] using hstub.head
  have hcode1 : P.code 1 = .call ws.length := by
    have := (hstub.tail).head
    simpa [stub, hrep.length_eq] using this
  have hmain : main ≤ W := Nat.le_trans (hreal main body hΔ).1 hL
  have hstep := step_lit (P := P) (s := ⟨0, ws ++ stk₀, [], H⟩) hcode0
  have hbd₁ : St.Bd W ⟨0 + 1, main :: (ws ++ stk₀), [], H⟩ :=
    hbd.setStk (by omega) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hmain
      · exact hbd.stk x hx) (by simp only [List.length_cons]; omega)
  obtain ⟨n, hn, w, H', hs, hx, hr, hh⟩ := callee_run hreal hΔ hsim (ws := ws) (stk₀ := stk₀) (ret₀ := [])
    (H := H) (pcc := 1) hcode1 hrep hbd₁ hL (by omega) (by omega) (by omega) (by show 0 + 1 + 3 * c' ≤ W; omega)
  exact ⟨n + 1, by omega, w, H', StepsB.step hbd hstep hs, hx, hr, by omega⟩

/-- **`vm_ram_correct` for the cut table** (statement of V2 with `mkProgF`). -/
theorem vm_ram_correctF (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) {B : ℕ} (hB : 2 ≤ B)
    {main : ℕ} {xs : List Val} {y : Val} {c : ℕ} (h : Runs Δ B main xs y c) {ws stk₀ : List ℕ}
    {H : List (ℕ × ℕ)} (hrep : RepL B H ws xs) {W₀ : ℕ} (hbd : St.Bd W₀ ⟨0, ws ++ stk₀, [], H⟩)
    {Bi : ℕ} {σ : Lax808846Proofs.Imp.Env}
    (hA : Abs ⟨0, ws ++ stk₀, [], H⟩ σ)
    (hC : Cst (mkProgF Δ N main xs.length B)
      (W₀ + (mkProgF Δ N main xs.length B).len + B + 3 * c + 3) Bi σ)
    (hrun : σ.vars "run" = 1) :
    ∃ (w : ℕ) (H' : List (ℕ × ℕ)) (σ' : Lax808846Proofs.Imp.Env),
      Run Bi vmLoop σ σ' (124 * (3 * c + 4)) ∧ Abs ⟨2, w :: stk₀, [], H'⟩ σ' ∧
      Cst (mkProgF Δ N main xs.length B) (W₀ + (mkProgF Δ N main xs.length B).len + B + 3 * c + 3) Bi σ' ∧
      σ'.vars "run" = 0 ∧ HExt H H' ∧ Rep B H' w y ∧ H'.length ≤ H.length + c := by
  have hreal := mkProgF_real Δ hN main xs.length B
  have hstub := mkProgF_stub Δ N main xs.length B
  have hPB : (mkProgF Δ N main xs.length B).B = B := rfl
  generalize mkProgF Δ N main xs.length B = P at hreal hstub hPB hC ⊢
  subst hPB
  have h1 : H.length ≤ W₀ := hbd.heapLen
  have h2 : (ws ++ stk₀).length ≤ W₀ := hbd.stkLen
  obtain ⟨n, hn, w, H', hs, hx, hr, hh⟩ := vm_runs_gen Δ hreal hstub hB h hrep
    (W := W₀ + P.len + P.B + 3 * c + 3) (hbd.mono (by omega)) (by omega)
    (by omega) (by omega) (by omega)
  have hhalt : P.code 2 = .halt := by
    have := hstub.2 2 (by simp [stub])
    simpa [stub] using this
  obtain ⟨σ', hrunσ, hA', hC', hrun'⟩ := loop_run hs (by simpa using hhalt) σ hA hC hrun
  exact ⟨w, H', σ', hrunσ.mono (by omega), hA', hC', hrun', hx, hr, hh⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadStore` -/

section

/-!
# straight-line stores — the loader of a *fixed* list of constants

`storeSeq a i l` is the command `a[i] := l₀; a[i+1] := l₁; …` (one `store` of two literals per element, a
right-nested `seq`; **never** simplified as a whole: every statement below is proved by induction on the list).
It loads the code arrays `OP`, `OA` and the function table `FT`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- `a[i] := l₀; a[i+1] := l₁; …`. -/
def storeSeq (a : String) : ℕ → List ℕ → Com
  | _, [] => .skip
  | i, v :: vs => .seq (.store a (.lit i) (.lit v)) (storeSeq a (i + 1) vs)

theorem storeSeq_ok {L : Layout} {a : String} (ha : a ∈ L.arrays) (h0 : 0 < L.temps) :
    ∀ (l : List ℕ) (i : ℕ), Com.Ok L (storeSeq a i l) := by
  intro l
  induction l with
  | nil => intro i; exact Com.ok_skip _
  | cons v vs ih =>
    intro i
    exact ⟨⟨ha, trivial, trivial, h0⟩, ih (i + 1)⟩

/-- The function an array becomes after `storeSeq`. -/
def stored (i : ℕ) (l : List ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if i ≤ k ∧ k < i + l.length then l.getD (k - i) 0 else f k

theorem stored_cons (i v : ℕ) (vs : List ℕ) (f : ℕ → ℕ) :
    stored (i + 1) vs (fun k => if k = i then v else f k) = stored i (v :: vs) f := by
  funext k
  unfold stored
  beta_reduce
  by_cases hk : k = i
  · subst hk
    rw [if_neg (by omega), if_pos rfl, if_pos (by simp)]
    simp
  · by_cases h1 : i + 1 ≤ k
    · by_cases h2 : k < i + 1 + vs.length
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨by omega, by simp; omega⟩]
        have e : k - i = (k - (i + 1)) + 1 := by omega
        rw [e, List.getD_cons_succ]
      · rw [if_neg (by omega), if_neg hk, if_neg (by simp; omega)]
    · have : k < i := by omega
      rw [if_neg (by omega), if_neg hk, if_neg (by omega)]

/-- **Running `storeSeq`.**  From an array `arrOf n f`, `l.length` cells (from `i`) are overwritten. -/
theorem storeSeq_run {Bi : ℕ} (a : String) :
    ∀ (l : List ℕ) (i : ℕ) (σ : IEnv) (n : ℕ) (f : ℕ → ℕ), σ.arrs a = arrOf n f → i + l.length ≤ n →
      (∀ v ∈ l, v < Bi) → i + l.length < Bi →
      ∃ σ', Run Bi (storeSeq a i l) σ σ' (3 * l.length + 1) ∧ σ'.arrs a = arrOf n (stored i l f) ∧
        σ'.vars = σ.vars ∧ σ'.inp = σ.inp ∧ σ'.out = σ.out ∧ ∀ b, b ≠ a → σ'.arrs b = σ.arrs b := by
  intro l
  induction l with
  | nil =>
    intro i σ n f h _ _ _
    refine ⟨σ, Run.skip.mono (by simp), ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
    rw [h]; congr 1
    funext k; simp [stored]
  | cons v vs ih =>
    intro i σ n f h hn hv hb
    have hvB : v < Bi := hv v (by simp)
    have hlen : i < (σ.arrs a).length := by rw [h]; simp; simp at hn; omega
    have hr1 : Run Bi (.store a (.lit i) (.lit v)) σ (σ.setArr a i v) 3 :=
      (Run.store (i := .lit i) (e := .lit v) (idx := i) (v := v) (evalB_lit (by simp at hb; omega))
        (evalB_lit hvB) hlen).mono (by simp)
    have h1 : (σ.setArr a i v).arrs a = arrOf n (fun k => if k = i then v else f k) := by
      simp only [arrs_setArr, if_true]; rw [h, set_arrOf]
    obtain ⟨σ', hr, ha', hv', hi', ho', hb'⟩ := ih (i + 1) (σ.setArr a i v) n _ h1
      (by simp at hn; omega) (fun w hw => hv w (List.mem_cons_of_mem _ hw)) (by simp at hb; omega)
    refine ⟨σ', (hr1.seq hr).mono (by simp; omega), ?_, hv', hi', ho', ?_⟩
    · rw [ha', stored_cons]
    · intro b hb2
      rw [hb' b hb2]; simp [arrs_setArr, hb2]

/-- The cells of the array that are loaded read back: if the array was zero, `stored` is the list. -/
theorem storeSeq_run0 {Bi : ℕ} (a : String) (l : List ℕ) (σ : IEnv) (n : ℕ)
    (h : σ.arrs a = List.replicate n 0) (hn : l.length ≤ n) (hv : ∀ v ∈ l, v < Bi) (hb : l.length < Bi) :
    ∃ σ', Run Bi (storeSeq a 0 l) σ σ' (3 * l.length + 1) ∧ σ'.arrs a = arrOf n (fun k => l.getD k 0) ∧
        σ'.vars = σ.vars ∧ σ'.inp = σ.inp ∧ σ'.out = σ.out ∧ ∀ b, b ≠ a → σ'.arrs b = σ.arrs b := by
  obtain ⟨σ', hr, ha, h1, h2, h3, h4⟩ := storeSeq_run (Bi := Bi) a l 0 σ n (fun _ => 0)
    (by rw [h, replicate_eq_arrOf]) (by omega) hv (by omega)
  refine ⟨σ', hr, ?_, h1, h2, h3, h4⟩
  rw [ha]
  congr 1
  funext k
  unfold stored
  by_cases hk : k < l.length
  · simp [hk]
  · have : l.getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    simp [hk, this]

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadRead` -/

section

/-!
# reading the input word into the heap array `HA`

The tape is the raw word `x` (no length prefix; IMP+ has no end-of-input test).  `rdOne` reads one entry `v`, stores it
at `HA[i]`, keeps the running maximum `M`, and bumps `i`; `rdLoop` repeats it while `i < tot`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- The largest entry of a word (`0` for the empty word). -/
def wordMax (l : List ℕ) : ℕ := l.foldr max 0

theorem wordMax_append_single (l : List ℕ) (a : ℕ) : wordMax (l ++ [a]) = max (wordMax l) a := by
  induction l with
  | nil => simp [wordMax]
  | cons b l ih => simp only [List.cons_append, wordMax, List.foldr_cons] at ih ⊢; rw [ih]; omega

theorem wordMax_take_succ (x : List ℕ) (i : ℕ) (h : i < x.length) :
    wordMax (x.take (i + 1)) = max (wordMax (x.take i)) (x.getD i 0) := by
  have : x.take (i + 1) = x.take i ++ [x[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [this, wordMax_append_single]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem wordMax_lt {l : List ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ v ∈ l, v < B) : wordMax l < B := by
  induction l with
  | nil => simpa [wordMax] using hB
  | cons a l ih =>
    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have := h a (by simp)
    simp only [wordMax, List.foldr_cons] at *
    omega

theorem wordMax_getD_le (x : List ℕ) (j : ℕ) : x.getD j 0 ≤ wordMax x := by
  induction x generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp [wordMax]
    | succ j =>
      have := ih j
      simp only [wordMax, List.foldr_cons, List.getD_cons_succ] at *
      omega

theorem getD_lt {x : List ℕ} {B : ℕ} (hB : 0 < B) (hxB : ∀ v ∈ x, v < B) (j : ℕ) : x.getD j 0 < B :=
  lt_of_le_of_lt (wordMax_getD_le x j) (wordMax_lt hB hxB)

abbrev bump (s : String) : Com := .assign s (pl (V s) (L 1))

/-- read one entry, store it at `HA[i]`, update the maximum, bump `i` -/
def rdOne : Com :=
  .seq (.read "v") (.seq (.store "HA" (V "i") (V "v"))
    (.seq (.ite (.lt (V "M") (V "v")) (.assign "M" (V "v")) .skip) (bump "i")))

def rdLoop : Com := .while (.lt (V "i") (V "tot")) rdOne

/-- The reader's invariant: the first `i` entries of the word have been read into `HA`. -/
structure RCore (x : List ℕ) (A : ℕ) (σ : IEnv) : Prop where
  hi : σ.vars "i" ≤ x.length
  inp : σ.inp = x.drop (σ.vars "i")
  ha : σ.arrs "HA" = arrOf A (fun j => if j < σ.vars "i" then x.getD j 0 else 0)
  hM : σ.vars "M" = wordMax (x.take (σ.vars "i"))

theorem headD_drop_eq (x : List ℕ) (i : ℕ) : (x.drop i).headD 0 = x.getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < x.length
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]; rfl
  · rw [List.drop_of_length_le (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem rdOne_spec {x : List ℕ} {A Bi : ℕ} (hA : x.length ≤ A) (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) :
    Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" < x.length) rdOne
      (fun σ σ' => RCore x A σ' ∧ σ'.vars "i" = σ.vars "i" + 1 ∧ σ'.vars "tot" = σ.vars "tot" ∧
        σ'.vars "v" = x.getD (σ.vars "i") 0) 22 := by
  refine Spec.pre (P := fun σ => RCore x A σ ∧ σ.vars "i" < x.length ∧ σ.inp ≠ [] ∧ σ.inp.headD 0 < Bi ∧
    σ.vars "i" < (σ.arrs "HA").length ∧ σ.vars "M" < Bi ∧ σ.vars "i" + 1 < Bi) ?_ ?_
  · unfold rdOne bump
    intro σ widthPrecondition
    rcases widthPrecondition with ⟨widthCondition1,⟨widthCondition2,⟨widthCondition3,⟨widthCondition4,⟨widthCondition5,⟨widthCondition6,widthCondition7⟩⟩⟩⟩⟩⟩
    have run1 := (RunStep.read Bi σ ("v") (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound1 : (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v" < Bi) => ?_) ?_
    have run2 := (RunStep.store Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("HA") (V "i") (V "v") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v") (RunStep.eval_var Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("v") bound1) (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound2 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v" < Bi) => ?_) ?_
    by_cases branch1 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "M" < ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v"
    case' pos =>
      refine (fun (bound3 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v" < Bi) => ?_) ?_
      have run3 := (RunStep.assign Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound3))
      have run4 := (RunStep.ite_true Bi (Cond.lt (V "M") (V "v")) (Com.assign "M" (V "v")) (Com.skip) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (1 + (V "v").size) (RunStep.cond_lt_true Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (V "M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "M") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound2) branch1) run3)
      have run5 := (RunStep.assign Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) ("i") (pl (V "i") (L 1)) ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).vars "i" + 1) (RunStep.eval_add Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (V "i") (L 1) ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).vars "i") (1) (RunStep.eval_var Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
      have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run5)
      have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run6)
      have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run7)
      refine ⟨_, RunStep.mono _ _ _ _ _ _ run8 (by first | (simp <;> omega) | omega), ?_⟩
    case' neg =>
      have run9 := (RunStep.skip Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")))
      have run10 := (RunStep.ite_false Bi (Cond.lt (V "M") (V "v")) (Com.assign "M" (V "v")) (Com.skip) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (1) (RunStep.cond_lt_false Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (V "M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "M") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound2) branch1) run9)
      have run11 := (RunStep.assign Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("i") (pl (V "i") (L 1)) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "i" + 1) (RunStep.eval_add Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (V "i") (L 1) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "i") (1) (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
      have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run10 run11)
      have run13 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run12)
      have run14 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run13)
      refine ⟨_, RunStep.mono _ _ _ _ _ _ run14 (by first | (simp <;> omega) | omega), ?_⟩
    all_goals dsimp only at *
    all_goals (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals try assumption
    all_goals have hI : RCore x A σ := ‹_›
    all_goals have hlt : σ.vars "i" < x.length := ‹_›
    all_goals have hhd : σ.inp.headD 0 = x.getD (σ.vars "i") 0 := by rw [hI.inp, headD_drop_eq]
    all_goals have hMt := wordMax_take_succ x (σ.vars "i") hlt
    all_goals refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals first
      | omega
      | exact hhd
      | trivial
      | rfl
      | (rw [hI.inp, List.tail_drop]; done)
      | (rw [hI.ha, set_arrOf]; congr 1; funext k; simp only [hhd]
         split_ifs with h1 h2 <;>
           first | rfl | (exfalso; omega) | (have : k = σ.vars "i" := by omega
                                             subst this; rfl))
      | (rw [hMt, ← hI.hM]; omega)
  · intro σ ⟨hI, hlt⟩
    have hMB : σ.vars "M" < Bi := by
      rw [hI.hM]; exact wordMax_lt (by omega) (fun v hv => hxB v (List.mem_of_mem_take hv))
    have hxi : x.getD (σ.vars "i") 0 < Bi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hxB _ (List.getElem_mem _)
    have hhd : σ.inp.headD 0 = x.getD (σ.vars "i") 0 := by rw [hI.inp, headD_drop_eq]
    have hne : σ.inp ≠ [] := by
      rw [hI.inp]; intro h
      have := congrArg List.length h
      simp at this; omega
    have hHA : (σ.arrs "HA").length = A := by rw [hI.ha]; simp
    exact ⟨hI, hlt, hne, by rw [hhd]; exact hxi, by omega, hMB, by omega⟩

/-- The counted reading loop's invariant. -/
def RInv (x : List ℕ) (A N : ℕ) (σ : IEnv) : Prop :=
  RCore x A σ ∧ σ.vars "tot" = N ∧ N ≤ x.length ∧ σ.vars "i" ≤ N

theorem rdLoop_spec {x : List ℕ} {A Bi : ℕ} (N : ℕ) (hA : x.length ≤ A) (hxB : ∀ v ∈ x, v < Bi)
    (hL : x.length + 1 < Bi) :
    Spec Bi (fun σ => RInv x A N σ) rdLoop (fun _ σ' => RInv x A N σ' ∧ σ'.vars "i" = N) (26 * N + 4) := by
  refine Spec.forRange "i" "tot" (RInv x A N) N 22 (26 * N + 4) ?_ ?_ ?_ ?_ ?_ (fun _ h => h) ?_
  · intro σ h; have := h.2.2.1; have := h.2.2.2; omega
  · intro σ h; have := h.2.2.1; have := h.2.1; omega
  · intro σ h; exact h.2.1
  · intro σ h; exact h.2.2.2
  · intro σ ⟨h, hlt⟩
    obtain ⟨hc, ht, hN, hi⟩ := h
    obtain ⟨σ', hr, hq⟩ := (rdOne_spec (A := A) hA hxB hL).run (σ := σ) ⟨hc, by omega⟩
    refine ⟨σ', hr, ⟨hq.1, by rw [hq.2.2.1]; exact ht, hN, by rw [hq.2.1]; omega⟩, hq.2.1⟩
  · intro σ h
    have : (22 + 4) * (N - σ.vars "i") ≤ 26 * N := by
      have := Nat.mul_le_mul_left 26 (Nat.sub_le N (σ.vars "i")); omega
    omega

/-! ## The header: `n` is the first entry; the reader then knows how many entries the graph part has -/

/-- Read `n` (entry 0), store it, start the maximum, `i := 1`, `tot := n * n + t0`. -/
def hdrCom (t0 : ℕ) : Com :=
  .seq (.read "v") (.seq (.store "HA" (L 0) (V "v")) (.seq (.assign "M" (V "v"))
    (.seq (.assign "i" (L 1)) (.assign "tot" (pl (ml (V "v") (V "v")) (L t0))))))

theorem hdrCom_spec {x : List ℕ} {A Bi t0 : ℕ} (ht : 1 ≤ t0) (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) (hN : x.getD 0 0 * x.getD 0 0 + t0 ≤ x.length) :
    Spec Bi (fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0)) (hdrCom t0)
      (fun _ σ' => RInv x A (x.getD 0 0 * x.getD 0 0 + t0) σ' ∧ σ'.vars "i" = 1) 20 := by
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  have h0B : x.getD 0 0 < Bi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; exact hxB _ (List.getElem_mem _)
  have hM1 : wordMax (x.take 1) = x.getD 0 0 := by
    have := wordMax_take_succ x 0 hpos
    simp only [Nat.zero_add, List.take_zero] at this
    rw [this]; simp [wordMax]
  refine Spec.pre (P := fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0) ∧ σ.inp ≠ [] ∧
    σ.inp.headD 0 < Bi ∧ σ.inp.headD 0 * σ.inp.headD 0 + t0 < Bi ∧ 0 < (σ.arrs "HA").length) ?_ ?_
  · unfold hdrCom
    intro σ widthPrecondition
    rcases widthPrecondition with ⟨widthCondition1,⟨widthCondition2,⟨widthCondition3,⟨widthCondition4,⟨widthCondition5,widthCondition6⟩⟩⟩⟩⟩
    have run1 := (RunStep.read Bi σ ("v") (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound1 : (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v" < Bi) => ?_) ?_
    have run2 := (RunStep.store Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("HA") (L 0) (V "v") (0) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v") (RunStep.eval_lit Bi (0) (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("v") bound1) (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound2 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v" < Bi) => ?_) ?_
    have run3 := (RunStep.assign Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound2))
    have run4 := (RunStep.assign Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) ("i") (L 1) (1) (RunStep.eval_lit Bi (1) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    refine (fun (bound3 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" < Bi) => ?_) ?_
    refine (fun (bound4 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" < Bi) => ?_) ?_
    refine (fun (bound5 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" < Bi) => ?_) ?_
    refine (fun (bound6 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" + t0 < Bi) => ?_) ?_
    have run5 := (RunStep.assign Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) ("tot") (pl (ml (V "v") (V "v")) (L t0)) (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" + t0) (RunStep.eval_add Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) (ml (V "v") (V "v")) (L t0) (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v") t0 (RunStep.eval_mul Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) (V "v") (V "v") (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v") (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v") (RunStep.eval_var Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) ("v") bound3) (RunStep.eval_var Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) ("v") bound4) bound5) (RunStep.eval_lit Bi t0 ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) (by first | assumption | omega | (simp <;> omega) | simp_all)) bound6))
    have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run5)
    have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run6)
    have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run7)
    have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run8)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run9 (by first | (simp <;> omega) | omega), ?_⟩
    all_goals dsimp only at *
    all_goals (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals try (first | assumption | omega)
    all_goals have hinp : σ.inp = x := ‹_›
    all_goals have hha : σ.arrs "HA" = arrOf A (fun _ => 0) := ‹_›
    all_goals have hhd : σ.inp.headD 0 = x.getD 0 0 := by rw [hinp]; cases x <;> simp_all
    all_goals refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals first
      | omega
      | trivial
      | rfl
      | (rw [hinp]; cases x <;> simp_all; done)
      | (rw [hha, set_arrOf]; congr 1; funext k; simp only [hhd]
         split_ifs with h1 h2 <;>
           first | rfl | (exfalso; omega) | (have : k = 0 := by omega
                                             subst this; rfl))
      | (rw [hM1, hhd])
      | (rw [hhd])
  · intro σ ⟨hinp, hha⟩
    have hhd : σ.inp.headD 0 = x.getD 0 0 := by rw [hinp]; cases x <;> simp_all
    refine ⟨hinp, hha, by rw [hinp]; exact hx, by rw [hhd]; exact h0B, by rw [hhd]; omega, by rw [hha]; simp; omega⟩

/-! ## The two input formats -/

/-- `Fmt.graphK`: `n :: n² entries ++ [k]`, of length `n² + 2`. -/
def loadK : Com := .seq (hdrCom 2) rdLoop

/-- `Fmt.graphKLD`: `n :: n² entries ++ [k, l] ++ D`, `D = d :: 3d entries`, of length `n² + 4 + 3d`. -/
def loadKLD : Com :=
  .seq (hdrCom 3) (.seq rdLoop (.seq rdOne (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop)))

/-- The whole word has been read. -/
def Read (x : List ℕ) (A : ℕ) (σ : IEnv) : Prop :=
  RInv x A x.length σ ∧ σ.vars "i" = x.length

theorem loadK_spec {x : List ℕ} {A Bi : ℕ} (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) (hlen : x.getD 0 0 * x.getD 0 0 + 2 = x.length) :
    Spec Bi (fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0)) loadK
      (fun _ σ' => Read x A σ') (26 * x.length + 24) := by
  have h1 := hdrCom_spec (t0 := 2) (by omega) hx hA hxB hL (by omega)
  rw [hlen] at h1
  have h2 := rdLoop_spec (A := A) (Bi := Bi) x.length hA hxB hL
  refine Spec.mono (Spec.seq h1 h2 ?_ ?_) (by omega)
  · intro σ σ' _ hq; exact hq.1
  · intro σ σ' σ'' _ _ hq; exact hq

theorem loadKLD_spec {x : List ℕ} {A Bi : ℕ} (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi)
    (hlen : x.getD 0 0 * x.getD 0 0 + 4 + 3 * x.getD (x.getD 0 0 * x.getD 0 0 + 3) 0 = x.length) :
    Spec Bi (fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0)) loadKLD
      (fun _ σ' => Read x A σ') (52 * x.length + 60) := by
  set n2 := x.getD 0 0 * x.getD 0 0 with hn2
  set d := x.getD (n2 + 3) 0 with hd
  have hlt3 : n2 + 3 < x.length := by omega
  have hdB : d < Bi := getD_lt (by omega) hxB _
  have h1 := hdrCom_spec (t0 := 3) (by omega) hx hA hxB hL (by omega)
  have h2 := rdLoop_spec (A := A) (Bi := Bi) (n2 + 3) hA hxB hL
  have h3 := rdOne_spec (A := A) (Bi := Bi) hA hxB hL
  have h5 := rdLoop_spec (A := A) (Bi := Bi) x.length hA hxB hL
  have h4 : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 4 ∧ σ.vars "v" = d)
      (.assign "tot" (pl (V "i") (ml (L 3) (V "v"))))
      (fun σ σ' => σ' = σ.setVar "tot" (σ.vars "i" + 3 * σ.vars "v")) 6 := by
    have := Spec.assign (B := Bi) (P := fun σ : IEnv => RCore x A σ ∧ σ.vars "i" = n2 + 4 ∧ σ.vars "v" = d)
      (x := "tot") (e := pl (V "i") (ml (L 3) (V "v"))) (f := fun σ => σ.vars "i" + 3 * σ.vars "v") (by
        intro σ ⟨_, hi, hv⟩
        have e1 : σ.vars "i" + 3 * σ.vars "v" = x.length := by rw [hi, hv]; omega
        exact RunStep.eval_add Bi σ _ _ _ _ (RunStep.eval_var Bi σ "i" (by omega))
          (RunStep.eval_mul Bi σ _ _ 3 (σ.vars "v") (RunStep.eval_lit Bi 3 σ (by omega))
            (RunStep.eval_var Bi σ "v" (by rw [hv]; exact hdB)) (by omega)) (by omega))
    simpa using this
  have h3' : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 3) rdOne
      (fun σ σ' => RCore x A σ' ∧ σ'.vars "i" = n2 + 4 ∧ σ'.vars "v" = d) 22 :=
    (h3.pre (fun σ h => ⟨h.1, by rw [h.2]; exact hlt3⟩)).post (fun σ σ' h hq => ⟨hq.1, by rw [hq.2.1, h.2], by
      rw [hq.2.2.2, h.2]⟩)
  have h45 : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 4 ∧ σ.vars "v" = d)
      (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop) (fun _ σ' => Read x A σ')
      (6 + (26 * x.length + 4)) := by
    refine Spec.seq h4 h5 ?_ (fun _ _ _ _ _ hq => hq)
    intro σ σ' ⟨hc, hi, hv⟩ hq
    subst hq
    have e1 : σ.vars "i" + 3 * σ.vars "v" = x.length := by rw [hi, hv]; omega
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, le_rfl, ?_⟩
    · simpa using hc.hi
    · simpa using hc.inp
    · simpa using hc.ha
    · simpa using hc.hM
    · simpa using e1
    · simpa using hc.hi
  have h345 : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 3)
      (.seq rdOne (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop)) (fun _ σ' => Read x A σ')
      (22 + (6 + (26 * x.length + 4))) :=
    Spec.seq h3' h45 (fun σ σ' _ hq => hq) (fun _ _ _ _ _ hq => hq)
  have h2345 : Spec Bi (fun σ => RInv x A (n2 + 3) σ)
      (.seq rdLoop (.seq rdOne (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop)))
      (fun _ σ' => Read x A σ') ((26 * (n2 + 3) + 4) + (22 + (6 + (26 * x.length + 4)))) :=
    Spec.seq h2 h345 (fun σ σ' _ hq => ⟨hq.1.1, hq.2⟩) (fun _ _ _ _ _ hq => hq)
  refine Spec.mono (Spec.seq h1 h2345 (fun σ σ' _ hq => hq.1) (fun _ _ _ _ _ hq => hq)) (by omega)

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadK` -/

section

/-!
# the cost bound `K` and the tag bound `B` as IMP+ expressions

The loader cannot receive `Bv` or `K` from outside: the program is fixed before them.  What it *can* do is compute them
from the input, when they are given by a closed formula.  The interface of `compile_solves` therefore fixes

    `K x = c₀ · 2^(c₁ · kw³) · (|x| + c₂)^c₃`     (`KP.k`),     `B x = (maxEntry x + K x + 2)² + 1`     (`bexp`)

with `kw` the parameter entry of the word (`k` or `l`), and the loader evaluates both by a straight-line command:
`kw³` and the exponent by multiplications, `2^e` by one `shiftl`, the power `(|x|+c₂)^c₃` by `c₃` multiplications.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- `e^n` by `n` multiplications. -/
def pwE (e : Expr) : ℕ → Expr
  | 0 => L 1
  | n + 1 => ml e (pwE e n)

/-- The expression of `KP.k`, over the scalars `len` and `kw`. -/
def kE (p : KP) : Expr :=
  ml (ml (L p.c0) (.bin .shiftl (L 1) (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw"))))))
    (pwE (pl (V "len") (L p.c2)) p.c3)

/-- The expression of `bexp`, over the scalars `M` and `K`. -/
def bE : Expr :=
  pl (ml (pl (pl (V "M") (V "K")) (L 2)) (pl (pl (V "M") (V "K")) (L 2))) (L 1)

theorem pwE_eval {Bi : ℕ} {σ : IEnv} {e : Expr} {v : ℕ} (he : e.evalB Bi σ = some v) (hv : 1 ≤ v) (h1 : 1 < Bi) :
    ∀ n : ℕ, v ^ n < Bi → (pwE e n).evalB Bi σ = some (v ^ n) := by
  intro n
  induction n with
  | zero => intro _; simpa [pwE] using RunStep.eval_lit Bi 1 σ h1
  | succ n ih =>
    intro h
    have hle : v ^ n ≤ v ^ (n + 1) := Nat.pow_le_pow_right hv (by omega)
    have := RunStep.eval_mul Bi σ e (pwE e n) v (v ^ n) he (ih (by omega)) (by rw [← pow_succ']; exact h)
    rw [← pow_succ'] at this
    exact this

/-- The evaluation of `kE`: every subterm value stays below `K`. -/
theorem kE_eval {Bi : ℕ} {σ : IEnv} (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2)
    {len kw : ℕ} (hlen : σ.vars "len" = len) (hkw : σ.vars "kw" = kw)
    (hc1 : p.c1 < Bi) (hlB : len + p.c2 < Bi) (hkwB : kw < Bi) (hK : p.k len kw < Bi) :
    (kE p).evalB Bi σ = some (p.k len kw) := by
  have hBi : 1 < Bi := by
    unfold KP.k at hK
    have a1 : 1 ≤ 2 ^ (p.c1 * kw ^ 3) := Nat.one_le_two_pow
    have a2 : 1 ≤ (len + p.c2) ^ p.c3 := Nat.one_le_pow p.c3 (len + p.c2) (by omega)
    have a3 := Nat.mul_le_mul h0 (Nat.mul_le_mul a1 a2)
    have a4 : p.c0 * (2 ^ (p.c1 * kw ^ 3) * (len + p.c2) ^ p.c3) = p.c0 * 2 ^ (p.c1 * kw ^ 3) * (len + p.c2) ^ p.c3 := by ring
    omega
  -- the quantities
  set s2 := kw * kw with hs2
  set s3 := kw * s2 with hs3
  set e := p.c1 * s3 with he
  have hs3e : s3 = kw ^ 3 := by rw [hs3, hs2]; ring
  have he' : e = p.c1 * kw ^ 3 := by rw [he, hs3e]
  have hP1 : 1 ≤ (len + p.c2) ^ p.c3 := Nat.one_le_pow _ _ (by omega)
  have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hU : 2 ^ e ≤ p.c0 * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hK' : p.k len kw = p.c0 * 2 ^ e * (len + p.c2) ^ p.c3 := by rw [KP.k, he']
  have hKU : p.c0 * 2 ^ e ≤ p.k len kw := by rw [hK']; exact Nat.le_mul_of_pos_right _ (by omega)
  have h1U : 1 ≤ p.c0 * 2 ^ e := by omega
  have hKP : (len + p.c2) ^ p.c3 ≤ p.k len kw := by
    rw [hK']; exact Nat.le_mul_of_pos_left _ (by omega)
  have hes : e < 2 ^ e := Nat.lt_two_pow_self
  have hs3e' : s3 ≤ e := by rw [he]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hs2s3 : s2 ≤ s3 := by
    rcases Nat.eq_zero_or_pos kw with h | h
    · rw [hs2, h]; simp
    · rw [hs3]; exact Nat.le_mul_of_pos_left _ h
  have hbig : e < Bi := by omega
  have hsh : 1 * 2 ^ e < Bi := by rw [one_mul]; omega
  have hmid : p.c0 * (1 * 2 ^ e) < Bi := by rw [one_mul]; omega
  have hfin : p.c0 * (1 * 2 ^ e) * (len + p.c2) ^ p.c3 < Bi := by rw [one_mul, ← hK']; exact hK
  have hc0le : p.c0 ≤ p.c0 * 2 ^ e := Nat.le_mul_of_pos_right _ (by omega)
  have hc0B : p.c0 < Bi := by omega
  have hvkw : (Expr.var "kw").evalB Bi σ = some kw := by rw [← hkw]; exact RunStep.eval_var Bi σ "kw" (by omega)
  have hvlen : (Expr.var "len").evalB Bi σ = some len := by
    rw [← hlen]; exact RunStep.eval_var Bi σ "len" (by omega)
  have e2 : (ml (V "kw") (V "kw")).evalB Bi σ = some s2 :=
    RunStep.eval_mul Bi σ _ _ kw kw hvkw hvkw (by omega)
  have e3 : (ml (V "kw") (ml (V "kw") (V "kw"))).evalB Bi σ = some s3 :=
    RunStep.eval_mul Bi σ _ _ kw s2 hvkw e2 (by omega)
  have ee : (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw")))).evalB Bi σ = some e :=
    RunStep.eval_mul Bi σ _ _ p.c1 s3 (RunStep.eval_lit Bi _ σ hc1) e3 (by omega)
  have esh : (Expr.bin .shiftl (L 1) (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw"))))).evalB Bi σ
      = some (1 * 2 ^ e) :=
    RunStep.eval_shiftl Bi σ _ _ 1 e (RunStep.eval_lit Bi 1 σ hBi) ee hsh
  have eu : (ml (L p.c0) (.bin .shiftl (L 1) (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw")))))).evalB Bi σ
      = some (p.c0 * (1 * 2 ^ e)) :=
    RunStep.eval_mul Bi σ _ _ p.c0 (1 * 2 ^ e) (RunStep.eval_lit Bi _ σ hc0B) esh hmid
  have ebase : (pl (V "len") (L p.c2)).evalB Bi σ = some (len + p.c2) :=
    RunStep.eval_add Bi σ _ _ len p.c2 hvlen (RunStep.eval_lit Bi _ σ (by omega)) hlB
  have ep := pwE_eval ebase (by omega) hBi p.c3 (by omega)
  have := RunStep.eval_mul Bi σ _ _ _ _ eu ep hfin
  have h' : p.k len kw = p.c0 * (1 * 2 ^ e) * (len + p.c2) ^ p.c3 := by rw [one_mul]; exact hK'
  unfold kE
  rw [h']
  exact this

end Lax689794Proofs.Fun.VM.Ram

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- `len := i`; `kw := HA[HA[0]² + off]`; `K := kE`; `B := bE`. -/
def setKB (off : ℕ) (p : KP) : Com :=
  .seq (.assign "len" (V "i"))
    (.seq (.assign "kw" (G "HA" (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off))))
      (.seq (.assign "K" (kE p)) (.assign "B" bE)))

/-- The scalars set by `setKB`, as one environment. -/
def afterKB (x : List ℕ) (off : ℕ) (p : KP) (σ : IEnv) : IEnv :=
  (((σ.setVar "len" x.length).setVar "kw" (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0)).setVar "K"
    (p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0))).setVar "B"
    (bexp (wordMax x) (p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0)))

theorem bE_size : bE.size = 13 := by simp [bE]

theorem setKB_run {x : List ℕ} {A Bi off : ℕ} (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2)
    (hA : x.length ≤ A) (hxB : ∀ v ∈ x, v < Bi) (hidx : x.getD 0 0 * x.getD 0 0 + off < x.length)
    (hc1 : p.c1 < Bi) (hlB : x.length + p.c2 < Bi)
    (hK : p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0) < Bi)
    (hB : bexp (wordMax x) (p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0)) < Bi)
    {σ : IEnv} (hi : σ.vars "i" = x.length) (hha : σ.arrs "HA" = arrOf A (fun j => x.getD j 0))
    (hM : σ.vars "M" = wordMax x) :
    Run Bi (setKB off p) σ (afterKB x off p σ) ((kE p).size + 40) := by
  set n := x.getD 0 0 with hn
  set kwv := x.getD (n * n + off) 0 with hkwv
  set Kv := p.k x.length kwv with hKv
  have hBi : 0 < Bi := by omega
  have hlenA : (σ.arrs "HA").length = A := by rw [hha]; simp
  have hnB : n < Bi := getD_lt hBi hxB 0
  have hkwB : kwv < Bi := getD_lt hBi hxB _
  -- step 1
  have r1 : Run Bi (.assign "len" (V "i")) σ (σ.setVar "len" x.length) 2 := by
    have := Run.assign (B := Bi) (x := "len") (e := V "i") (v := x.length)
      (by rw [← hi]; exact RunStep.eval_var Bi σ "i" (by omega))
    simpa using this.mono (by simp)
  set σ1 := σ.setVar "len" x.length with hσ1
  -- step 2
  have hσ1i : σ1.vars "i" = x.length := by simp [hσ1, hi]
  have hσ1a : σ1.arrs "HA" = arrOf A (fun j => x.getD j 0) := by simp [hσ1, hha]
  have hg0 : (G "HA" (L 0)).evalB Bi σ1 = some n := by
    have := RunStep.eval_get Bi σ1 "HA" (L 0) 0 (RunStep.eval_lit Bi 0 σ1 (by omega))
      (by rw [hσ1a]; simp; omega) (by rw [hσ1a, getD_arrOf _ (by omega)]; exact hnB)
    rw [hσ1a, getD_arrOf _ (by omega)] at this
    exact this
  have hsq : (ml (G "HA" (L 0)) (G "HA" (L 0))).evalB Bi σ1 = some (n * n) :=
    RunStep.eval_mul Bi σ1 _ _ n n hg0 hg0 (by omega)
  have hpl : (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off)).evalB Bi σ1 = some (n * n + off) :=
    RunStep.eval_add Bi σ1 _ _ (n * n) off hsq (RunStep.eval_lit Bi off σ1 (by omega)) (by omega)
  have hgk : (G "HA" (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off))).evalB Bi σ1 = some kwv := by
    have := RunStep.eval_get Bi σ1 "HA" _ (n * n + off) hpl
      (by rw [hσ1a]; simp; omega) (by rw [hσ1a, getD_arrOf _ (by omega)]; exact hkwB)
    rw [hσ1a, getD_arrOf _ (by omega)] at this
    exact this
  have r2 : Run Bi (.assign "kw" (G "HA" (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off)))) σ1
      (σ1.setVar "kw" kwv) 9 := by
    have := Run.assign (B := Bi) (x := "kw") hgk
    exact this.mono (by simp)
  set σ2 := σ1.setVar "kw" kwv with hσ2
  -- step 3
  have hσ2l : σ2.vars "len" = x.length := by simp [hσ2, hσ1]
  have hσ2k : σ2.vars "kw" = kwv := by simp [hσ2]
  have r3 : Run Bi (.assign "K" (kE p)) σ2 (σ2.setVar "K" Kv) ((kE p).size + 1) := by
    have := Run.assign (B := Bi) (x := "K") (kE_eval (σ := σ2) p h0 h1 h2 hσ2l hσ2k hc1 hlB hkwB hK)
    exact this.mono (by omega)
  set σ3 := σ2.setVar "K" Kv with hσ3
  -- step 4
  have hσ3M : σ3.vars "M" = wordMax x := by simp [hσ3, hσ2, hσ1, hM]
  have hσ3K : σ3.vars "K" = Kv := by simp [hσ3]
  have hMB : wordMax x < Bi := wordMax_lt hBi hxB
  have hKb : Kv < bexp (wordMax x) Kv := by
    unfold bexp; nlinarith [Nat.zero_le (wordMax x)]
  have hMK : wordMax x + Kv + 2 ≤ (wordMax x + Kv + 2) ^ 2 := by nlinarith [Nat.zero_le (wordMax x + Kv)]
  have hb1 : (pl (V "M") (V "K")).evalB Bi σ3 = some (wordMax x + Kv) :=
    RunStep.eval_add Bi σ3 _ _ _ _ (by rw [← hσ3M]; exact RunStep.eval_var Bi σ3 "M" (by omega))
      (by rw [← hσ3K]; exact RunStep.eval_var Bi σ3 "K" (by omega)) (by unfold bexp at hB; omega)
  have hb2 : (pl (pl (V "M") (V "K")) (L 2)).evalB Bi σ3 = some (wordMax x + Kv + 2) :=
    RunStep.eval_add Bi σ3 _ _ _ 2 hb1 (RunStep.eval_lit Bi 2 σ3 (by unfold bexp at hB; omega))
      (by unfold bexp at hB; omega)
  have hb3 : (ml (pl (pl (V "M") (V "K")) (L 2)) (pl (pl (V "M") (V "K")) (L 2))).evalB Bi σ3
      = some ((wordMax x + Kv + 2) * (wordMax x + Kv + 2)) :=
    RunStep.eval_mul Bi σ3 _ _ _ _ hb2 hb2 (by unfold bexp at hB; rw [← pow_two]; omega)
  have hb4 : bE.evalB Bi σ3 = some (bexp (wordMax x) Kv) := by
    have := RunStep.eval_add Bi σ3 _ _ _ 1 hb3 (RunStep.eval_lit Bi 1 σ3 (by unfold bexp at hB; omega)) (by
      unfold bexp at hB; rw [← pow_two]; omega)
    unfold bE bexp
    rw [← pow_two] at this
    exact this
  have r4 : Run Bi (.assign "B" bE) σ3 (σ3.setVar "B" (bexp (wordMax x) Kv)) 14 := by
    have := Run.assign (B := Bi) (x := "B") hb4
    exact this.mono (by rw [bE_size])
  unfold setKB afterKB
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega)

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadSetup` -/

section

/-!
# the second heap array `HB` and the initial scalars

After reading, `HA[j] = x_j`.  The heap of the input list `x₀ :: x₁ :: … :: xₙ₋₁ :: nil` is laid out *forwards*: cell `j` is
`(x_j, B + j + 1)` for `j + 1 < n` and `(x_{n-1}, 0)` for the last one, root `B` (cell `0`).  `hbLoop` fills `HB[j] := B + j + 1`
for `j < n - 1` (the last cell keeps `HB = 0`, the empty list), and `setupCom` sets `sp hp run` and `STK[0] := B`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning ToVal

def hbBody : Com := .seq (.store "HB" (V "i") (pl (pl (V "B") (V "i")) (L 1))) (bump "i")

/-- `i := 0; while i < tot do HB[i] := B + i + 1; i++`. -/
def hbLoop : Com := .seq (.assign "i" (L 0)) (.while (.lt (V "i") (V "tot")) hbBody)

def hbCom : Com := .seq (.assign "tot" (mi (V "len") (L 1))) hbLoop

/-- The invariant of the `HB` fill. -/
def HbInv (A Bv N : ℕ) (σ : IEnv) : Prop :=
  σ.vars "tot" = N ∧ σ.vars "i" ≤ N ∧ σ.vars "B" = Bv ∧
    σ.arrs "HB" = arrOf A (fun j => if j < σ.vars "i" then Bv + j + 1 else 0)

theorem hbBody_spec {A Bv N Bi : ℕ} (hNA : N ≤ A) (hb : Bv + N + 1 < Bi) :
    Spec Bi (fun σ => HbInv A Bv N σ ∧ σ.vars "i" < N) hbBody
      (fun σ σ' => HbInv A Bv N σ' ∧ σ'.vars "i" = σ.vars "i" + 1) 12 := by
  refine Spec.pre (P := fun σ => HbInv A Bv N σ ∧ σ.vars "i" < N ∧ σ.vars "i" < (σ.arrs "HB").length ∧
    Bv + σ.vars "i" + 1 < Bi ∧ σ.vars "i" + 1 < Bi) ?_ ?_
  · unfold hbBody bump
    intro σ widthPrecondition
    rcases widthPrecondition with ⟨widthCondition1,⟨widthCondition2,⟨widthCondition3,⟨widthCondition4,widthCondition5⟩⟩⟩⟩
    refine (fun (bound1 : σ.vars "B" < Bi) => ?_) ?_
    refine (fun (bound2 : σ.vars "B" + σ.vars "i" < Bi) => ?_) ?_
    refine (fun (bound3 : σ.vars "B" + σ.vars "i" + 1 < Bi) => ?_) ?_
    have run1 := (RunStep.store Bi σ ("HB") (V "i") (pl (pl (V "B") (V "i")) (L 1)) (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1) (RunStep.eval_var Bi σ ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi σ (pl (V "B") (V "i")) (L 1) (σ.vars "B" + σ.vars "i") (1) (RunStep.eval_add Bi σ (V "B") (V "i") (σ.vars "B") (σ.vars "i") (RunStep.eval_var Bi σ ("B") bound1) (RunStep.eval_var Bi σ ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) bound2) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) bound3) (by first | assumption | omega | (simp <;> omega) | simp_all))
    have run2 := (RunStep.assign Bi (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) ("i") (pl (V "i") (L 1)) ((σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)).vars "i" + 1) (RunStep.eval_add Bi (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) (V "i") (L 1) ((σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)).vars "i") (1) (RunStep.eval_var Bi (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
    all_goals try dsimp only at *
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals have hI : HbInv A Bv N σ := ‹_›
    all_goals have hBv : σ.vars "B" = Bv := hI.2.2.1
    all_goals have hlt : σ.vars "i" < N := ‹_›
    all_goals try (first | assumption | omega)
    all_goals refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals first
      | exact hI.1
      | omega
      | trivial
      | (rw [hI.2.2.2, set_arrOf]; congr 1; funext k
         rw [hBv]
         split_ifs with h1 h2 <;>
           first | rfl | (exfalso; omega) | (have : k = σ.vars "i" := by omega
                                             subst this; rfl))
  · intro σ ⟨hI, hlt⟩
    obtain ⟨_, _, hBv, hHB⟩ := hI
    have hl : (σ.arrs "HB").length = A := by rw [hHB]; simp
    exact ⟨⟨‹_›, ‹_›, hBv, hHB⟩, hlt, by omega, by omega, by omega⟩

theorem hbLoop_spec {A Bv N Bi : ℕ} (hNA : N ≤ A) (hb : Bv + N + 1 < Bi) (hNB : N < Bi) :
    Spec Bi (fun σ => HbInv A Bv N (σ.setVar "i" 0)) hbLoop
      (fun _ σ' => HbInv A Bv N σ' ∧ σ'.vars "i" = N) ((12 + 4) * N + 6) :=
  Spec.forRangeZero "i" "tot" (HbInv A Bv N) N 12 hNB (fun _ h => h.2.1) (fun _ h => h.1)
    (hbBody_spec hNA hb)

/-- The whole `HB` phase: from `len = |x|`, `B = Bv` and `HB` all zero. -/
theorem hbCom_spec {A Bv n Bi : ℕ} (hnA : n ≤ A) (hn : 1 ≤ n) (hb : Bv + n + 1 < Bi) (hnB : n < Bi) :
    Spec Bi (fun σ => σ.vars "len" = n ∧ σ.vars "B" = Bv ∧ σ.arrs "HB" = arrOf A (fun _ => 0)) hbCom
      (fun _ σ' => HbInv A Bv (n - 1) σ' ∧ σ'.vars "i" = n - 1 ∧ σ'.vars "len" = n) (12 + (16 * n + 6)) := by
  have h1 : Spec Bi (fun σ : IEnv => σ.vars "len" = n ∧ σ.vars "B" = Bv ∧ σ.arrs "HB" = arrOf A (fun _ => 0))
      (.assign "tot" (mi (V "len") (L 1))) (fun σ σ' => σ' = σ.setVar "tot" (σ.vars "len" - 1)) 4 := by
    have := Spec.assign (B := Bi) (P := fun σ : IEnv => σ.vars "len" = n ∧ σ.vars "B" = Bv ∧
        σ.arrs "HB" = arrOf A (fun _ => 0)) (x := "tot") (e := mi (V "len") (L 1))
      (f := fun σ => σ.vars "len" - 1) (by
        intro σ ⟨hl, _, _⟩
        exact RunStep.eval_sub Bi σ _ _ _ 1 (RunStep.eval_var Bi σ "len" (by omega))
          (RunStep.eval_lit Bi 1 σ (by omega)) (by omega))
    exact this.mono (by simp)
  have h2 := (hbLoop_spec (A := A) (Bv := Bv) (N := n - 1) (Bi := Bi) (by omega) (by omega) (by omega)).frame
  refine Spec.mono (Spec.seq h1 h2 ?_ ?_) (by omega)
  · intro σ σ' ⟨hl, hB, hHB⟩ hq
    subst hq
    refine ⟨by simp; omega, by simp, by simpa using hB, ?_⟩
    simpa using hHB
  · intro σ σ' σ'' ⟨hl, _, _⟩ hq hq'
    subst hq
    refine ⟨hq'.1.1, hq'.1.2, ?_⟩
    rw [hq'.2.1 "len" (by decide)]
    simpa using hl

/-! ## The initial scalars -/

/-- `sp := 1; hp := len; run := 1; STK[0] := B`. -/
def setupCom : Com :=
  .seq (.assign "sp" (L 1)) (.seq (.assign "hp" (V "len"))
    (.seq (.assign "run" (L 1)) (.store "STK" (L 0) (V "B"))))

def afterSetup (n Bv : ℕ) (σ : IEnv) : IEnv :=
  (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1).setArr "STK" 0 Bv

theorem setup_run {Bi n Bv : ℕ} (h1 : 1 < Bi) {σ : IEnv} (hlen : σ.vars "len" = n) (hB : σ.vars "B" = Bv) (hn : n < Bi)
    (hBv : Bv < Bi) (hSTK : 0 < (σ.arrs "STK").length) :
    Run Bi setupCom σ (afterSetup n Bv σ) 12 := by
  have r1 : Run Bi (.assign "sp" (L 1)) σ (σ.setVar "sp" 1) 2 :=
    (Run.assign (B := Bi) (x := "sp") (RunStep.eval_lit Bi 1 σ h1)).mono (by simp)
  have r2 : Run Bi (.assign "hp" (V "len")) (σ.setVar "sp" 1) ((σ.setVar "sp" 1).setVar "hp" n) 2 := by
    have := Run.assign (B := Bi) (x := "hp") (e := V "len") (σ := σ.setVar "sp" 1) (v := n)
      (by have := RunStep.eval_var Bi (σ.setVar "sp" 1) "len" (by simp; omega); simpa [hlen] using this)
    exact this.mono (by simp)
  have r3 : Run Bi (.assign "run" (L 1)) ((σ.setVar "sp" 1).setVar "hp" n)
      (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1) 2 :=
    (Run.assign (B := Bi) (x := "run") (RunStep.eval_lit Bi 1 _ h1)).mono (by simp)
  have r4 : Run Bi (.store "STK" (L 0) (V "B")) (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1)
      ((((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1).setArr "STK" 0 Bv) 3 := by
    have := Run.store (B := Bi) (a := "STK") (i := L 0) (e := V "B") (idx := 0) (v := Bv)
      (σ := ((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1) (RunStep.eval_lit Bi 0 _ (by omega))
      (by have := RunStep.eval_var Bi (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1) "B" (by simp; omega)
          simpa [hB] using this) (by simpa using hSTK)
    exact this.mono (by simp)
  unfold setupCom afterSetup
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega)

/-! ## The heap of the input list -/

/-- The tail pointer of cell `j` of the forward layout of a list of length `n`. -/
def hbF (Bv n j : ℕ) : ℕ := if j + 1 < n then Bv + j + 1 else 0

/-- The heap of the input word: cell `j = (x_j, hbF)`. -/
def heapOf (x : List ℕ) (Bv : ℕ) : List (ℕ × ℕ) :=
  (List.range x.length).map (fun j => (x.getD j 0, hbF Bv x.length j))

theorem heapOf_length (x : List ℕ) (Bv : ℕ) : (heapOf x Bv).length = x.length := by simp [heapOf]

theorem heapOf_get {x : List ℕ} {Bv j : ℕ} (hj : j < x.length) :
    (heapOf x Bv)[j]? = some (x.getD j 0, hbF Bv x.length j) := by
  simp [heapOf, hj]

/-- Every suffix of the input list is represented in the forward layout. -/
theorem rep_suffix {x : List ℕ} {Bv : ℕ} (hB : 0 < Bv) (hxB : ∀ v ∈ x, v < Bv) :
    ∀ m j, x.length - j = m → j ≤ x.length →
      Rep Bv (heapOf x Bv) (if j < x.length then Bv + j else 0) (listVal (x.drop j)) := by
  intro m
  induction m with
  | zero =>
    intro j hm hj
    have : x.length ≤ j := by omega
    rw [if_neg (by omega), List.drop_of_length_le this]
    exact Rep.nat hB
  | succ m ih =>
    intro j hm hj
    have hlt : j < x.length := by omega
    rw [if_pos hlt, List.drop_eq_getElem_cons hlt]
    have hxj : x[j] = x.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have hxjB : x[j] < Bv := hxB _ (List.getElem_mem _)
    have := ih (j + 1) (by omega) (by omega)
    have hcell := heapOf_get (x := x) (Bv := Bv) hlt
    show Rep Bv (heapOf x Bv) (Bv + j) (Val.cons (Val.nat x[j]) (listVal (x.drop (j + 1))))
    refine Rep.cons hcell (a := x.getD j 0) (b := hbF Bv x.length j) ?_ ?_
    · rw [← hxj]; exact Rep.nat hxjB
    · unfold hbF
      by_cases h : j + 1 < x.length
      · rw [if_pos h]
        have e : Bv + j + 1 = Bv + (j + 1) := by ring
        rw [e]
        simpa [if_pos h] using this
      · rw [if_neg h]
        simpa [if_neg h] using this

theorem rep_input {x : List ℕ} {Bv : ℕ} (hB : 0 < Bv) (hxB : ∀ v ∈ x, v < Bv) (hx : x ≠ []) :
    Rep Bv (heapOf x Bv) Bv (toVal x) := by
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  have := rep_suffix (x := x) hB hxB x.length 0 (by omega) (by omega)
  rw [if_pos hpos, List.drop_zero, Nat.add_zero] at this
  rw [toVal_list]
  exact this

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadInit` -/

section

/-!
# the loaded environment represents the initial VM configuration

`Loaded` collects the facts the loader leaves in the environment (scalars, and each array as a named function `arrOf`);
`abs_of_loaded` and `cst_of_loaded` turn them into the two hypotheses of `vm_ram_correctF`:
`Abs ⟨0, [Bv], [], heapOf x Bv⟩ σ` (via `Abs.init`) and `Cst (mkProgF …) W Bi σ` (via `Cst.of_arrays`).
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning ToVal

/-! ## The code lists -/

/-- The code of the machine program of `Δ` (functions `< N`, entry `main` of arity 1). -/
def codeL (Δ : ℕ → Option Tm) (N main : ℕ) : List Instr := progCode Δ N main 1

def opsL (Δ : ℕ → Option Tm) (N main : ℕ) : List ℕ := (codeL Δ N main).map opc

def opasL (Δ : ℕ → Option Tm) (N main : ℕ) : List ℕ := (codeL Δ N main).map opa

def ftL (Δ : ℕ → Option Tm) (N : ℕ) : List ℕ := (List.range N).map (offset Δ)

theorem opsL_getD (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    (opsL Δ N main).getD k 0 = opc ((mkProgF Δ N main 1 Bv).code k) := by
  show ((codeL Δ N main).map opc).getD k 0 = opc ((codeL Δ N main).getD k .halt)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (codeL Δ N main)[k]? <;> simp [opc]

theorem opasL_getD (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    (opasL Δ N main).getD k 0 = opa ((mkProgF Δ N main 1 Bv).code k) := by
  show ((codeL Δ N main).map opa).getD k 0 = opa ((codeL Δ N main).getD k .halt)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (codeL Δ N main)[k]? <;> simp [opa]

theorem ftL_getD (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    (ftL Δ N).getD k 0 = (mkProgF Δ N main 1 Bv).ft k := by
  rw [mkProgF_ft, ftL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : k < N
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem opasL_le (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    opa ((mkProgF Δ N main 1 Bv).code k) ≤ wordMax (opasL Δ N main) := by
  rw [← opasL_getD Δ N main Bv k]; exact wordMax_getD_le _ _

theorem opsL_length (Δ : ℕ → Option Tm) (N main : ℕ) : (opsL Δ N main).length = (codeL Δ N main).length := by
  simp [opsL]

theorem opasL_length (Δ : ℕ → Option Tm) (N main : ℕ) : (opasL Δ N main).length = (codeL Δ N main).length := by
  simp [opasL]

theorem ftL_length (Δ : ℕ → Option Tm) (N : ℕ) : (ftL Δ N).length = N := by simp [ftL]

theorem opsL_lt (Δ : ℕ → Option Tm) (N main : ℕ) : ∀ v ∈ opsL Δ N main, v ≤ 16 := by
  intro v hv
  simp only [opsL, List.mem_map] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact opc_le i

/-! ## The loaded environment -/

/-- What the loader leaves. `A = W + 1` is the length of every array. -/
structure Loaded (Δ : ℕ → Option Tm) (N main : ℕ) (x : List ℕ) (Bv A : ℕ) (σ : IEnv) : Prop where
  pc : σ.vars "pc" = 0
  sp : σ.vars "sp" = 1
  rp : σ.vars "rp" = 0
  hp : σ.vars "hp" = x.length
  tb : σ.vars "B" = Bv
  run : σ.vars "run" = 1
  ha : σ.arrs "HA" = arrOf A (fun j => x.getD j 0)
  hb : σ.arrs "HB" = arrOf A (hbF Bv x.length)
  stk : σ.arrs "STK" = arrOf A (fun j => if j = 0 then Bv else 0)
  rpc : (σ.arrs "RETPC").length = A
  rh : (σ.arrs "RETH").length = A
  op : σ.arrs "OP" = arrOf A (fun k => (opsL Δ N main).getD k 0)
  oa : σ.arrs "OA" = arrOf A (fun k => (opasL Δ N main).getD k 0)
  ft : σ.arrs "FT" = arrOf A (fun k => (ftL Δ N).getD k 0)

theorem pfx_arrOf {l : List ℕ} {A : ℕ} {f : ℕ → ℕ} (h : ∀ j (hj : j < l.length), f j = l[j]) (hA : l.length ≤ A) :
    Pfx l (arrOf A f) := by
  intro j hj
  rw [getElem?_arrOf f (by omega), h j hj, List.getElem?_eq_getElem hj]

theorem abs_of_loaded {Δ : ℕ → Option Tm} {N main : ℕ} {x : List ℕ} {Bv A : ℕ} {σ : IEnv}
    (h : Loaded Δ N main x Bv A σ) (hA : x.length ≤ A) (hA1 : 1 ≤ A) (hx : x ≠ []) :
    Abs ⟨0, [Bv], [], heapOf x Bv⟩ σ := by
  refine Abs.init h.pc (by simpa using h.sp) h.rp (by rw [h.hp, heapOf_length]) ?_ ?_ ?_
  · rw [h.stk]
    refine pfx_arrOf ?_ hA1
    intro j hj
    simp at hj
    subst hj; simp
  · rw [h.ha]
    refine pfx_arrOf ?_ (by simpa [heapOf] using hA)
    intro j hj
    simp [heapOf] at hj ⊢
  · rw [h.hb]
    refine pfx_arrOf ?_ (by simpa [heapOf] using hA)
    intro j hj
    simp [heapOf] at hj ⊢

theorem cst_of_loaded {Δ : ℕ → Option Tm} {N main : ℕ} {x : List ℕ} {Bv A Bi : ℕ} {σ : IEnv}
    (h : Loaded Δ N main x Bv A σ) {W : ℕ} (hAW : A = W + 1) (hBW : Bv ≤ W) (hBi : W + 18 ≤ Bi)
    (hmo : wordMax (opasL Δ N main) < Bi) :
    Cst (mkProgF Δ N main 1 Bv) W Bi σ := by
  subst hAW
  refine Cst.of_arrays h.tb ?_ ?_ ?_ ?_ ?_ hBW hBi
  · rw [h.op]; exact arrOf_congr (fun k _ => opsL_getD Δ N main Bv k)
  · rw [h.oa]; exact arrOf_congr (fun k _ => opasL_getD Δ N main Bv k)
  · rw [h.ft]; exact arrOf_congr (fun k _ => ftL_getD Δ N main Bv k)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [h.stk]; simp
    · exact h.rpc
    · exact h.rh
    · rw [h.ha]; simp
    · rw [h.hb]; simp
  · intro i _
    exact lt_of_le_of_lt (opasL_le Δ N main Bv i) hmo

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMSolveWrite` -/

section

/-!
# the writer — emit the output list from the final heap

After the VM has halted, `STK[0]` holds a word `w` with `Rep B H' w (listVal out)`.  The writer walks the list:
`while B - 1 < w do write HA[w - B]; w := HB[w - B]` (`B - 1 < w` is `w ≥ B`, i.e. `w` is a pointer, since `1 ≤ B`).
Its cost is linear in `|out|`; the caller must charge `|out|` (a value's tree size is not bounded by the derivation cost).
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning ToVal

def wrBody : Com :=
  .seq (.write (G "HA" (mi (V "w") (V "B")))) (.assign "w" (G "HB" (mi (V "w") (V "B"))))

def wrLoop : Com := .while (.lt (mi (V "B") (L 1)) (V "w")) wrBody

/-- `w := STK[0]` then the loop. -/
def wrCom : Com := .seq (.assign "w" (G "STK" (L 0))) wrLoop

theorem wrLoop_run {Bi B : ℕ} {H : List (ℕ × ℕ)} (hB : 1 ≤ B) (hBi : B + H.length + 1 < Bi) :
    ∀ (l : List ℕ) (w : ℕ) (σ : IEnv), Rep B H w (listVal l) → σ.vars "w" = w → σ.vars "B" = B →
      Pfx (H.map Prod.fst) (σ.arrs "HA") → Pfx (H.map Prod.snd) (σ.arrs "HB") →
      ∃ σ', Run Bi wrLoop σ σ' (16 * l.length + 6) ∧ σ'.out = σ.out ++ l := by
  intro l
  induction l with
  | nil =>
    intro w σ hr hw hb _ _
    have hw0 : w = 0 := (Rep.nat_inv (by simpa [listVal] using hr)).1
    have hcond : (Cond.lt (mi (V "B") (L 1)) (V "w")).evalB Bi σ = some false := by
      have := RunStep.cond_lt_false Bi σ (mi (V "B") (L 1)) (V "w") (B - 1) w
        (RunStep.eval_sub Bi σ _ _ B 1 (by rw [← hb]; exact RunStep.eval_var Bi σ "B" (by omega))
          (RunStep.eval_lit Bi 1 σ (by omega)) (by omega))
        (by rw [← hw]; exact RunStep.eval_var Bi σ "w" (by omega)) (by omega)
      exact this
    exact ⟨σ, (Run.while_false hcond).mono (by simp), by simp⟩
  | cons a l ih =>
    intro w σ hr hw hb hHA hHB
    have hr' : Rep B H w (Val.cons (Val.nat a) (listVal l)) := by simpa [listVal] using hr
    obtain ⟨p, a', b, hwp, hp, hra, hrb⟩ := hr'.cons_inv
    have ha' : a' = a := (Rep.nat_inv hra).1
    have hpl : p < H.length := (List.getElem?_eq_some_iff.mp hp).1
    have haB : a < B := (Rep.nat_inv hra).2
    rw [ha'] at hp hra
    have hcond : (Cond.lt (mi (V "B") (L 1)) (V "w")).evalB Bi σ = some true := by
      have := RunStep.cond_lt_true Bi σ (mi (V "B") (L 1)) (V "w") (B - 1) w
        (RunStep.eval_sub Bi σ _ _ B 1 (by rw [← hb]; exact RunStep.eval_var Bi σ "B" (by omega))
          (RunStep.eval_lit Bi 1 σ (by omega)) (by omega))
        (by rw [← hw]; exact RunStep.eval_var Bi σ "w" (by omega)) (by omega)
      exact this
    have hidx : (mi (V "w") (V "B")).evalB Bi σ = some p := by
      have := RunStep.eval_sub Bi σ (V "w") (V "B") w B
        (by rw [← hw]; exact RunStep.eval_var Bi σ "w" (by omega))
        (by rw [← hb]; exact RunStep.eval_var Bi σ "B" (by omega)) (by omega)
      rw [show w - B = p by omega] at this
      exact this
    have hHAp : (σ.arrs "HA")[p]? = some a := hHA.get (j := p) (x := a) (by simp [hp])
    have hHBp : (σ.arrs "HB")[p]? = some b := hHB.get (j := p) (x := b) (by simp [hp])
    have hpA : p < (σ.arrs "HA").length := (List.getElem?_eq_some_iff.mp hHAp).1
    have hpB : p < (σ.arrs "HB").length := (List.getElem?_eq_some_iff.mp hHBp).1
    have hgA : (σ.arrs "HA").getD p 0 = a := by
      rw [List.getD_eq_getElem?_getD, hHAp]; rfl
    have hgB : (σ.arrs "HB").getD p 0 = b := by
      rw [List.getD_eq_getElem?_getD, hHBp]; rfl
    have hbl : b < B + H.length := Rep.lt hrb
    -- the body
    have r1 : Run Bi (.write (G "HA" (mi (V "w") (V "B")))) σ { σ with out := σ.out ++ [a] } 5 := by
      have := Run.write (B := Bi) (σ := σ) (e := G "HA" (mi (V "w") (V "B"))) (v := a)
        (by have := RunStep.eval_get Bi σ "HA" (mi (V "w") (V "B")) p hidx hpA (by rw [hgA]; omega)
            rwa [hgA] at this)
      exact this.mono (by simp)
    set σ1 : IEnv := { σ with out := σ.out ++ [a] } with hσ1
    have hidx1 : (mi (V "w") (V "B")).evalB Bi σ1 = some p := hidx
    have r2 : Run Bi (.assign "w" (G "HB" (mi (V "w") (V "B")))) σ1 (σ1.setVar "w" b) 5 := by
      have := Run.assign (B := Bi) (σ := σ1) (x := "w") (e := G "HB" (mi (V "w") (V "B"))) (v := b)
        (by have := RunStep.eval_get Bi σ1 "HB" (mi (V "w") (V "B")) p hidx1 hpB (by rw [hgB]; omega)
            rwa [hgB] at this)
      exact this.mono (by simp)
    obtain ⟨σ', hr', hout'⟩ := ih b (σ1.setVar "w" b) hrb (by simp) (by simpa [hσ1] using hb)
      (by simpa [hσ1] using hHA) (by simpa [hσ1] using hHB)
    refine ⟨σ', ?_, ?_⟩
    · have := run_while_step hcond (r1.seq r2) hr'
      exact this.mono (by simp; omega)
    · simp [hσ1] at hout'
      simp [hout']

theorem wrCom_run {Bi B w : ℕ} {H : List (ℕ × ℕ)} {l : List ℕ} {σ : IEnv} (hB : 1 ≤ B)
    (hBi : B + H.length + 1 < Bi) (hr : Rep B H w (listVal l)) (hstk : (σ.arrs "STK")[0]? = some w)
    (hb : σ.vars "B" = B) (hHA : Pfx (H.map Prod.fst) (σ.arrs "HA"))
    (hHB : Pfx (H.map Prod.snd) (σ.arrs "HB")) :
    ∃ σ', Run Bi wrCom σ σ' (16 * l.length + 12) ∧ σ'.out = σ.out ++ l := by
  have hwl : w < B + H.length := Rep.lt hr
  have hlen : 0 < (σ.arrs "STK").length := (List.getElem?_eq_some_iff.mp hstk).1
  have hg : (σ.arrs "STK").getD 0 0 = w := by rw [List.getD_eq_getElem?_getD, hstk]; rfl
  have r1 : Run Bi (.assign "w" (G "STK" (L 0))) σ (σ.setVar "w" w) 3 := by
    have := Run.assign (B := Bi) (σ := σ) (x := "w") (e := G "STK" (L 0)) (v := w)
      (by have := RunStep.eval_get Bi σ "STK" (L 0) 0 (RunStep.eval_lit Bi 0 σ (by omega)) hlen
            (by rw [hg]; omega)
          rwa [hg] at this)
    exact this.mono (by simp)
  obtain ⟨σ', hr', ho⟩ := wrLoop_run hB hBi l w (σ.setVar "w" w) hr (by simp) (by simpa using hb)
    (by simpa using hHA) (by simpa using hHB)
  exact ⟨σ', (r1.seq hr').mono (by omega), by simpa using ho⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMSolveDefs` -/

section

/-!
# the whole program `solveCom`, its layout, and the numeric quantities

`solveCom Δ N main fmt p` is the single IMP+ command of `compile_solves`:

    read the word into the heap array · compute `K`, `B` · fill `HB` · initial scalars · load `OP`, `OA`, `FT`
    · `vmLoop` · write the output list.

Numeric quantities (all functions of the input `x` and of the fixed data `Δ N main fmt p`):

* `Kx p fmt x = c₀ · 2^(c₁ kw³) · (|x| + c₂)^c₃` — the cost bound of the functional run (`kw = fmt.kw x`, the entry `k`/`l`);
* `Bx p fmt x = (maxEntry x + Kx + 2)² + 1` — the tag bound of the VM;
* `kappa Δ N main p` — the constant, `1000 ·` (program length + table size + largest operand + largest table entry
  + `c₀ + c₁ + c₂` + size of `kE` + 1);
* the IMP+ value bound `Bimp = 2 Bx + 4 (Kx + |x| + 8) + kappa`, the word bound `Wx`, the array length `Wx + 1`.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram

def nOfWord (x : List ℕ) : ℕ := x.getD 0 0

/-- The length of the word in the format, read off the header. -/
def fmtLen : Fmt → List ℕ → ℕ
  | .graphK, x => nOfWord x * nOfWord x + 2
  | .graphKLD, x => 1 + nOfWord x * nOfWord x + 2 + 1 + 3 * x.getD (1 + nOfWord x * nOfWord x + 2) 0

def Fmt.loadCom : Fmt → Com
  | .graphK => loadK
  | .graphKLD => loadKLD

/-! ## The constants of the program -/

def progLen (Δ : ℕ → Option Tm) (N main : ℕ) : ℕ := (codeL Δ N main).length

def kS (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : ℕ :=
  progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 + (kE p).size + 1

def kappa (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : ℕ := 1000 * kS Δ N main p

/-- The IMP+ value bound. -/
def Bimp (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ :=
  2 * Bx p fmt x + 4 * (Kx p fmt x + x.length + 8) + kappa Δ N main p

/-- The IMP+ cost bound. -/
def Cimp (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ :=
  kappa Δ N main p * (Kx p fmt x + x.length + 1)

/-- The word bound of the VM run: `W₀ + len + B + 3K + 3` with `W₀ = B + |x| + 1`. -/
def Wx (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ :=
  (Bx p fmt x + x.length + 1) + progLen Δ N main + Bx p fmt x + 3 * Kx p fmt x + 3

/-! ## The program -/

def solveCom (Δ : ℕ → Option Tm) (N main : ℕ) (fmt : Fmt) (p : KP) : Com :=
  .seq fmt.loadCom (.seq (setKB fmt.off p) (.seq hbCom (.seq setupCom
    (.seq (storeSeq "OP" 0 (opsL Δ N main)) (.seq (storeSeq "OA" 0 (opasL Δ N main))
      (.seq (storeSeq "FT" 0 (ftL Δ N)) (.seq vmLoop wrCom)))))))

/-- The layout: the interpreter's plus the loader's scalars. -/
def solveLayout : Layout where
  scalars := ["pc", "sp", "rp", "hp", "B", "run", "op", "oa", "t1", "t2", "i", "tot", "v", "M", "len", "kw", "K", "w"]
  arrays := arrNames
  temps := 8

/-! ## Compilability -/

theorem ok_hdrCom (t0 : ℕ) : Com.Ok solveLayout (hdrCom t0) := by unfold hdrCom; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_rdOne : Com.Ok solveLayout rdOne := by unfold rdOne; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_rdLoop : Com.Ok solveLayout rdLoop := by unfold rdLoop; simp only [Com.Ok]; refine ⟨?_, ok_rdOne⟩; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_loadK : Com.Ok solveLayout loadK := ⟨ok_hdrCom 2, ok_rdLoop⟩

theorem ok_loadKLD : Com.Ok solveLayout loadKLD := by
  unfold loadKLD
  refine ⟨ok_hdrCom 3, ok_rdLoop, ok_rdOne, ?_, ok_rdLoop⟩
  (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_loadCom (fmt : Fmt) : Com.Ok solveLayout fmt.loadCom := by
  cases fmt
  · exact ok_loadK
  · exact ok_loadKLD

theorem pwE_ok {Ly : Layout} {e : Expr} {d : ℕ} (h1 : Expr.Ok Ly e (d + 1))
    (hd : d < Ly.temps) : ∀ n, Expr.Ok Ly (pwE e n) d := by
  intro n
  induction n with
  | zero => exact Expr.ok_lit _ _ _
  | succ n ih => exact ⟨ih, h1, hd⟩

theorem ok_kE (p : KP) : Expr.Ok solveLayout (kE p) 0 := by
  unfold kE
  refine ⟨?_, ?_, by simp [solveLayout]⟩
  · refine pwE_ok ?_ (by simp [solveLayout]) _
    simp [Expr.Ok, solveLayout, pl, V, L]
  · simp [Expr.Ok, solveLayout, ml, V, L]

theorem ok_setKB (off : ℕ) (p : KP) : Com.Ok solveLayout (setKB off p) := by
  unfold setKB
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Com.Ok, Expr.Ok, solveLayout, V]
  · simp [Com.Ok, Expr.Ok, solveLayout, V, L, G, pl, ml, arrNames]
  · exact ⟨by simp [solveLayout], ok_kE p⟩
  · refine ⟨by simp [solveLayout], ?_⟩
    simp [bE, Expr.Ok, solveLayout, V, L, pl, ml]

theorem ok_hbCom : Com.Ok solveLayout hbCom := by
  unfold hbCom hbLoop hbBody; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_setupCom : Com.Ok solveLayout setupCom := by unfold setupCom; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_wrCom : Com.Ok solveLayout wrCom := by unfold wrCom wrLoop wrBody; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_vmLoop' : Com.Ok solveLayout vmLoop :=
  com_ok_mono (L := Lvm) (L' := solveLayout) (by intro x hx; simp [Lvm] at hx; simp [solveLayout]; tauto)
    (by intro a ha; exact ha) (by simp [Lvm, solveLayout]) _ ok_vmLoop

theorem ok_solveCom (Δ : ℕ → Option Tm) (N main : ℕ) (fmt : Fmt) (p : KP) :
    Com.Ok solveLayout (solveCom Δ N main fmt p) := by
  have h0 : 0 < solveLayout.temps := by simp [solveLayout]
  unfold solveCom
  refine ⟨ok_loadCom fmt, ok_setKB _ p, ok_hbCom, ok_setupCom, ?_, ?_, ?_, ok_vmLoop', ok_wrCom⟩
  · exact storeSeq_ok (by simp [solveLayout, arrNames]) h0 _ _
  · exact storeSeq_ok (by simp [solveLayout, arrNames]) h0 _ _
  · exact storeSeq_ok (by simp [solveLayout, arrNames]) h0 _ _

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolvePhases` -/

section

/-!
# the phases of `solveCom` on the input `x`, with frames

`read_phase`, and the numeric facts about `Bimp` that all phases share.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram ToVal

/-! ## Numeric facts -/

theorem N_le_progLen (Δ : ℕ → Option Tm) (N main : ℕ) : N ≤ progLen Δ N main := by
  have h : progLen Δ N main = offset Δ N := by
    simp [progLen, codeL, progCode, stub, offset_eq]; ring
  rw [h]; exact le_offset Δ N

theorem le_wordMax_of_mem {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v ≤ wordMax l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have : l.getD j 0 = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [← this]; exact wordMax_getD_le l j

theorem bexp_gt_M (M K : ℕ) : M < bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M + K + 2)]

theorem bexp_gt_K (M K : ℕ) : K < bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M + K + 2)]

theorem bexp_ge_two (M K : ℕ) : 2 ≤ bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M + K + 2)]

theorem entry_lt_Bx (p : KP) (fmt : Fmt) (x : List ℕ) : ∀ v ∈ x, v < Bx p fmt x := by
  intro v hv
  have h1 : v ≤ wordMax x := by
    have : ∃ j, x.getD j 0 = v ∨ v = 0 := by
      obtain ⟨j, hj⟩ := List.getElem_of_mem hv
      exact ⟨j, Or.inl (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1]; simp [hj.2])⟩
    obtain ⟨j, hj | hj⟩ := this
    · rw [← hj]; exact wordMax_getD_le x j
    · omega
  exact lt_of_le_of_lt h1 (bexp_gt_M _ _)

theorem Bx_gt_K (p : KP) (fmt : Fmt) (x : List ℕ) : Kx p fmt x < Bx p fmt x := bexp_gt_K _ _

/-! ## The read phase -/

theorem read_phase (fmt : Fmt) {x : List ℕ} {A Bi : ℕ} (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) (hfmt : fmtLen fmt x = x.length) {σ : IEnv}
    (hinp : σ.inp = x) (hha : σ.arrs "HA" = arrOf A (fun _ => 0)) :
    ∃ σ', Run Bi fmt.loadCom σ σ' (52 * x.length + 60) ∧ Read x A σ' ∧
      (∀ y, y ∉ ["v", "M", "i", "tot"] → σ'.vars y = σ.vars y) ∧
      (∀ a, a ≠ "HA" → σ'.arrs a = σ.arrs a) ∧ σ'.out = σ.out := by
  cases fmt with
  | graphK =>
    have hlen : x.getD 0 0 * x.getD 0 0 + 2 = x.length := hfmt
    obtain ⟨σ', hr, hq⟩ := (loadK_spec hx hA hxB hL hlen).run (σ := σ) ⟨hinp, hha⟩
    refine ⟨σ', hr.mono (by omega), hq, ?_, ?_, ?_⟩
    · intro y hy; exact hr.frame_var y (by simp [loadK, hdrCom, rdLoop, rdOne, Com.wvars] at hy ⊢; tauto)
    · intro a ha; exact hr.frame_arr a (by simp [loadK, hdrCom, rdLoop, rdOne, Com.warrs]; exact ha)
    · exact hr.out_eq (by simp [loadK, hdrCom, rdLoop, rdOne, Com.NoWrite])
  | graphKLD =>
    have hlen : x.getD 0 0 * x.getD 0 0 + 4 + 3 * x.getD (x.getD 0 0 * x.getD 0 0 + 3) 0 = x.length := by
      have e : 1 + x.getD 0 0 * x.getD 0 0 + 2 = x.getD 0 0 * x.getD 0 0 + 3 := by omega
      have hfmt' : 1 + x.getD 0 0 * x.getD 0 0 + 2 + 1 + 3 * x.getD (1 + x.getD 0 0 * x.getD 0 0 + 2) 0
          = x.length := hfmt
      rw [e] at hfmt'
      omega
    obtain ⟨σ', hr, hq⟩ := (loadKLD_spec hx hA hxB hL hlen).run (σ := σ) ⟨hinp, hha⟩
    refine ⟨σ', hr.mono (by omega), hq, ?_, ?_, ?_⟩
    · intro y hy; exact hr.frame_var y (by simp [loadKLD, hdrCom, rdLoop, rdOne, bump, Com.wvars] at hy ⊢; tauto)
    · intro a ha; exact hr.frame_arr a (by simp [loadKLD, hdrCom, rdLoop, rdOne, bump, Com.warrs]; exact ha)
    · exact hr.out_eq (by simp [loadKLD, hdrCom, rdLoop, rdOne, bump, Com.NoWrite])

theorem idx_lt (fmt : Fmt) (x : List ℕ) (hfmt : fmtLen fmt x = x.length) :
    x.getD 0 0 * x.getD 0 0 + fmt.off < x.length := by
  cases fmt with
  | graphK =>
    have : x.getD 0 0 * x.getD 0 0 + 2 = x.length := hfmt
    show x.getD 0 0 * x.getD 0 0 + 1 < x.length
    omega
  | graphKLD =>
    have hh : 1 + x.getD 0 0 * x.getD 0 0 + 2 + 1 + 3 * x.getD (1 + x.getD 0 0 * x.getD 0 0 + 2) 0 = x.length :=
      hfmt
    show x.getD 0 0 * x.getD 0 0 + 2 < x.length
    omega

theorem two_le_len (fmt : Fmt) (x : List ℕ) (hfmt : fmtLen fmt x = x.length) : 2 ≤ x.length := by
  cases fmt with
  | graphK =>
    have : x.getD 0 0 * x.getD 0 0 + 2 = x.length := hfmt
    omega
  | graphKLD =>
    have hh : 1 + x.getD 0 0 * x.getD 0 0 + 2 + 1 + 3 * x.getD (1 + x.getD 0 0 * x.getD 0 0 + 2) 0 = x.length :=
      hfmt
    omega

/-! ## Cost and word arithmetic (isolated) -/

theorem cost_total_le (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x y : List ℕ)
    (hy : y.length ≤ Kx p fmt x) :
    (52 * x.length + 60) + ((kE p).size + 40) + (12 + (16 * x.length + 6)) + 12 +
      (3 * progLen Δ N main + 1) + (3 * progLen Δ N main + 1) + (3 * N + 1) +
      124 * (3 * Kx p fmt x + 4) + (16 * y.length + 12) ≤ Cimp Δ N main p fmt x := by
  unfold Cimp kappa kS
  set kk := progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 +
    (kE p).size + 1 with hkk
  set K := Kx p fmt x with hK
  set n := x.length with hn
  have h1 : 1000 * K ≤ 1000 * kk * K := Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * n ≤ 1000 * kk * n := Nat.mul_le_mul_right _ (by omega)
  have e : 1000 * kk * (K + n + 1) = 1000 * kk * K + 1000 * kk * n + 1000 * kk := by ring
  rw [e]
  omega

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolveRun` -/

section

/-!
# `solve_run` — the whole program on one input

From the initial environment `initEnv (fun _ => Wx + 1) x` the command `solveCom` runs, within `Cimp`, with every value
below `Bimp`, to an environment whose output tape is `y`, provided the functional run `Runs Δ (Bx x) main [toVal x] (toVal y) (Kx x)`
exists and `|y| ≤ Kx x`.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram ToVal

theorem getD_of_ge (x : List ℕ) {j : ℕ} (h : x.length ≤ j) : x.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem noWrite_dispatchFrom : ∀ (f k : ℕ), (dispatchFrom k f).NoWrite := by
  intro f
  induction f with
  | zero =>
    intro k
    simp only [dispatchFrom]
    unfold blkOp
    split <;> simp [bHalt, bLit, bVar, bBin, bLt, bEq, bCons, bFst, bSnd, bIsNat, bJz, bJmp, bSlide, bCall, bRet,
      incPc, incSp, decSp, Com.NoWrite]
  | succ f ih =>
    intro k
    simp only [dispatchFrom, Com.NoWrite]
    refine ⟨?_, ih (k + 1)⟩
    unfold blkOp
    split <;> simp [bHalt, bLit, bVar, bBin, bLt, bEq, bCons, bFst, bSnd, bIsNat, bJz, bJmp, bSlide, bCall, bRet,
      incPc, incSp, decSp, Com.NoWrite]

theorem noWrite_vmLoop : vmLoop.NoWrite := by
  unfold vmLoop bBody bFetch bDispatch
  simp only [Com.NoWrite]
  exact ⟨⟨trivial, trivial⟩, noWrite_dispatchFrom 16 0⟩


end Lax689794Proofs.Fun.Load
end
end SourceModule87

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
section
-- Adapted from the verified treewidth-lax VM loader and simulation proof,
-- revision b6743cf02087f552d8f023581f4718e68c42e444 (Apache-2.0).

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning
open Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram ToVal

/-- A parameter-independent polynomial bound for a raw sequential input. -/
def rawK (p : KP) (x : List ℕ) := p.k x.length 0

def rawB (p : KP) (x : List ℕ) := bexp (wordMax x) (rawK p x)

def rawBi (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (x : List ℕ) :=
  2*rawB p x + 4*(rawK p x+x.length+8) + kappa Δ N main p

def rawCost (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (x : List ℕ) :=
  kappa Δ N main p * (rawK p x+x.length+1)

def rawW (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (x : List ℕ) :=
  (rawB p x+x.length+1) + progLen Δ N main + rawB p x + 3*rawK p x+3

def rawSetKB (p : KP) : Com :=
  .seq (.assign "len" (V "i")) (.seq (.assign "kw" (L 0)) (.seq (.assign "K" (kE p)) (.assign "B" bE)))

def afterRawKB (x : List ℕ) (p : KP) (σ : IEnv) : IEnv :=
  (((σ.setVar "len" x.length).setVar "kw" 0).setVar "K" (rawK p x)).setVar "B" (rawB p x)

def rawCom (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : Com :=
  .seq rdLoop (.seq (rawSetKB p) (.seq hbCom (.seq setupCom
    (.seq (storeSeq "OP" 0 (opsL Δ N main)) (.seq (storeSeq "OA" 0 (opasL Δ N main))
      (.seq (storeSeq "FT" 0 (ftL Δ N)) (.seq vmLoop wrCom)))))))

theorem ok_rawSetKB (p : KP) : Com.Ok solveLayout (rawSetKB p) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [Com.Ok,Expr.Ok,solveLayout,V]
  · simp [Com.Ok,Expr.Ok,solveLayout,L]
  · exact ⟨by simp [solveLayout],ok_kE p⟩
  · refine ⟨by simp [solveLayout],?_⟩
    simp [bE,Expr.Ok,solveLayout,V,L,pl,ml]

theorem ok_rawCom (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : Com.Ok solveLayout (rawCom Δ N main p) := by
  have h0 : 0 < solveLayout.temps := by simp [solveLayout]
  refine ⟨ok_rdLoop,ok_rawSetKB p,ok_hbCom,ok_setupCom,?_,?_,?_,ok_vmLoop',ok_wrCom⟩
  all_goals exact storeSeq_ok (by simp [solveLayout,arrNames]) h0 _ _

theorem raw_read_phase {x : List ℕ} {A Bi : ℕ} (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length+1 < Bi) {σ : IEnv}
    (hin : σ.inp = x) (hha : σ.arrs "HA" = arrOf A (fun _ => 0))
    (hi : σ.vars "i" = 0) (hM : σ.vars "M" = 0) (hN : σ.vars "tot" = x.length) :
    ∃ σ', Run Bi rdLoop σ σ' (52*x.length+60) ∧ Read x A σ' ∧
      (∀ y, y ∉ ["v","M","i","tot"] → σ'.vars y = σ.vars y) ∧
      (∀ a, a ≠ "HA" → σ'.arrs a = σ.arrs a) ∧ σ'.out = σ.out := by
  have hv : RInv x A x.length σ := by
    refine ⟨⟨by omega,by simpa [hi] using hin,?_,by simp [hi,hM,wordMax]⟩,hN,le_rfl,by omega⟩
    simpa [hi] using hha
  obtain ⟨τ,hr,hq⟩ := (rdLoop_spec x.length hA hxB hL).run (σ := σ) hv
  refine ⟨τ,hr.mono (by omega),hq,?_,?_,?_⟩
  · intro y hy
    exact hr.frame_var y (by simp [rdLoop,rdOne,bump,Com.wvars] at hy ⊢; tauto)
  · intro a ha
    exact hr.frame_arr a (by simp [rdLoop,rdOne,Com.warrs]; exact ha)
  · exact hr.out_eq (by simp [rdLoop,rdOne,bump,Com.NoWrite])

theorem rawSetKB_run {x : List ℕ} {Bi : ℕ} (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2)
    (hxB : ∀ v ∈ x, v < Bi) (hc1 : p.c1 < Bi) (hlB : x.length + p.c2 < Bi)
    (hK : p.k x.length 0 < Bi) (hB : bexp (wordMax x) (p.k x.length 0) < Bi)
    {σ : IEnv} (hi : σ.vars "i" = x.length) (hM : σ.vars "M" = wordMax x) :
    Run Bi (rawSetKB p) σ (afterRawKB x p σ) ((kE p).size + 40) := by
  let kwv : ℕ := 0
  let Kv := p.k x.length kwv
  change Kv < Bi at hK
  change bexp (wordMax x) Kv < Bi at hB
  have hBi : 0 < Bi := by omega
  have hkwB : kwv < Bi := hBi
  -- step 1
  have r1 : Run Bi (.assign "len" (V "i")) σ (σ.setVar "len" x.length) 2 := by
    have := Run.assign (B := Bi) (x := "len") (e := V "i") (v := x.length)
      (by rw [← hi]; exact RunStep.eval_var Bi σ "i" (by omega))
    simpa using this.mono (by simp)
  set σ1 := σ.setVar "len" x.length with hσ1
  have r2 : Run Bi (.assign "kw" (L 0)) σ1 (σ1.setVar "kw" kwv) 2 := by
    exact (Run.assign (x := "kw") (RunStep.eval_lit Bi 0 σ1 hBi)).mono (by decide)
  set σ2 := σ1.setVar "kw" kwv with hσ2
  -- step 3
  have hσ2l : σ2.vars "len" = x.length := by simp [hσ2, hσ1]
  have hσ2k : σ2.vars "kw" = kwv := by simp [hσ2]
  have r3 : Run Bi (.assign "K" (kE p)) σ2 (σ2.setVar "K" Kv) ((kE p).size + 1) := by
    have := Run.assign (B := Bi) (x := "K") (kE_eval (σ := σ2) p h0 h1 h2 hσ2l hσ2k hc1 hlB hkwB hK)
    exact this.mono (by omega)
  set σ3 := σ2.setVar "K" Kv with hσ3
  -- step 4
  have hσ3M : σ3.vars "M" = wordMax x := by simp [hσ3, hσ2, hσ1, hM]
  have hσ3K : σ3.vars "K" = Kv := by simp [hσ3]
  have hMB : wordMax x < Bi := wordMax_lt hBi hxB
  have hKb : Kv < bexp (wordMax x) Kv := by
    unfold bexp; nlinarith [Nat.zero_le (wordMax x)]
  have hMK : wordMax x + Kv + 2 ≤ (wordMax x + Kv + 2) ^ 2 := by nlinarith [Nat.zero_le (wordMax x + Kv)]
  have hb1 : (pl (V "M") (V "K")).evalB Bi σ3 = some (wordMax x + Kv) :=
    RunStep.eval_add Bi σ3 _ _ _ _ (by rw [← hσ3M]; exact RunStep.eval_var Bi σ3 "M" (by omega))
      (by rw [← hσ3K]; exact RunStep.eval_var Bi σ3 "K" (by omega)) (by unfold bexp at hB; omega)
  have hb2 : (pl (pl (V "M") (V "K")) (L 2)).evalB Bi σ3 = some (wordMax x + Kv + 2) :=
    RunStep.eval_add Bi σ3 _ _ _ 2 hb1 (RunStep.eval_lit Bi 2 σ3 (by unfold bexp at hB; omega))
      (by unfold bexp at hB; omega)
  have hb3 : (ml (pl (pl (V "M") (V "K")) (L 2)) (pl (pl (V "M") (V "K")) (L 2))).evalB Bi σ3
      = some ((wordMax x + Kv + 2) * (wordMax x + Kv + 2)) :=
    RunStep.eval_mul Bi σ3 _ _ _ _ hb2 hb2 (by unfold bexp at hB; rw [← pow_two]; omega)
  have hb4 : bE.evalB Bi σ3 = some (bexp (wordMax x) Kv) := by
    have := RunStep.eval_add Bi σ3 _ _ _ 1 hb3 (RunStep.eval_lit Bi 1 σ3 (by unfold bexp at hB; omega)) (by
      unfold bexp at hB; rw [← pow_two]; omega)
    unfold bE bexp
    rw [← pow_two] at this
    exact this
  have r4 : Run Bi (.assign "B" bE) σ3 (σ3.setVar "B" (bexp (wordMax x) Kv)) 14 := by
    have := Run.assign (B := Bi) (x := "B") hb4
    exact this.mono (by rw [bE_size])
  unfold rawSetKB afterRawKB
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega)

theorem raw_cost_total_le (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (x y : List ℕ)
    (hy : y.length ≤ rawK p x) :
    (52 * x.length + 60) + ((kE p).size + 40) + (12 + (16 * x.length + 6)) + 12 +
      (3 * progLen Δ N main + 1) + (3 * progLen Δ N main + 1) + (3 * N + 1) +
      124 * (3 * rawK p x + 4) + (16 * y.length + 12) ≤ rawCost Δ N main p x := by
  unfold rawCost kappa kS
  set kk := progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 +
    (kE p).size + 1 with hkk
  set K := rawK p x with hK
  set n := x.length with hn
  have h1 : 1000 * K ≤ 1000 * kk * K := Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * n ≤ 1000 * kk * n := Nat.mul_le_mul_right _ (by omega)
  have e : 1000 * kk * (K + n + 1) = 1000 * kk * K + 1000 * kk * n + 1000 * kk := by ring
  rw [e]
  omega

theorem rawCom_run (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) (main : ℕ) (p : KP)
    (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2) {x y : List ℕ} (hx : x ≠ [])
    (hruns : Runs Δ (rawB p x) main [toVal x] (toVal y) (rawK p x)) (hy : y.length ≤ rawK p x) :
    ∃ σ', Run (rawBi Δ N main p x) (rawCom Δ N main p)
      ((initEnv (fun _ => rawW Δ N main p x + 1) x).setVar "tot" x.length) σ' (rawCost Δ N main p x) ∧ σ'.out = y := by
  have hn1 : 1 ≤ x.length := by cases x <;> simp_all
  have hBv2 : 2 ≤ rawB p x := bexp_ge_two _ _
  have hKB : rawK p x < rawB p x := bexp_gt_K _ _
  have hxBv : ∀ v ∈ x, v < rawB p x := fun v hv => (le_wordMax_of_mem hv).trans_lt (bexp_gt_M _ _)
  have hBiEq : rawBi Δ N main p x = 2 * rawB p x + 4 * (rawK p x + x.length + 8) + kappa Δ N main p := rfl
  have hWEq : rawW Δ N main p x = (rawB p x + x.length + 1) + progLen Δ N main + rawB p x + 3 * rawK p x + 3 := rfl
  have hkS : progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 + (kE p).size + 1
      = kS Δ N main p := rfl
  have hκ : kappa Δ N main p = 1000 * kS Δ N main p := rfl
  have hκpl : progLen Δ N main < kappa Δ N main p := by omega
  have hκN : N < kappa Δ N main p := by omega
  have hκo : wordMax (opasL Δ N main) < kappa Δ N main p := by omega
  have hκf : wordMax (ftL Δ N) < kappa Δ N main p := by omega
  have hκc1 : p.c1 < kappa Δ N main p := by omega
  have hκc2 : p.c2 < kappa Δ N main p := by omega
  have hκ16 : 16 < kappa Δ N main p := by omega
  have hNp := N_le_progLen Δ N main
  have hCost := raw_cost_total_le Δ N main p x y hy
  set n := x.length with hn
  set Bv := rawB p x with hBv
  set Kv := rawK p x with hKv
  set κ := kappa Δ N main p with hκdef
  set Bi := rawBi Δ N main p x with hBidef
  set W := rawW Δ N main p x with hWdef
  set A := W + 1 with hAdef
  set σ0 : IEnv := (initEnv (fun _ => A) x).setVar "tot" x.length with hσ0
  have hAn : n ≤ A := by omega
  have hxB : ∀ v ∈ x, v < Bi := fun v hv => by have := hxBv v hv; omega
  have hL : n + 1 < Bi := by omega
  have hσ0inp : σ0.inp = x := rfl
  have hσ0arr : ∀ a, σ0.arrs a = List.replicate A 0 := fun a => rfl
  have hσ0out : σ0.out = [] := rfl
  -- phase 1: read
  obtain ⟨σ1, hr1, hread, hv1, ha1, ho1⟩ := raw_read_phase (Bi := Bi) hAn hxB hL (σ := σ0) hσ0inp
    (by rw [hσ0arr]; exact replicate_eq_arrOf _ _) rfl rfl rfl
  have hi1 : σ1.vars "i" = n := hread.2
  have hha1 : σ1.arrs "HA" = arrOf A (fun j => x.getD j 0) := by
    rw [hread.1.1.ha, hi1]
    exact arrOf_congr (fun j _ => by
      by_cases hj : j < n
      · simp [hj]
      · rw [if_neg hj, getD_of_ge x (show x.length ≤ j by omega)])
  have hM1 : σ1.vars "M" = wordMax x := by
    have := hread.1.1.hM
    rw [hi1, hn, List.take_length] at this
    exact this
  -- phase 2: K, B
  have r2 := rawSetKB_run (x := x) (Bi := Bi) p h0 h1 h2 hxB (by omega) (by omega)
    (show rawK p x < Bi by omega) (show rawB p x < Bi by omega) hi1 hM1
  set σ2 := afterRawKB x p σ1 with hσ2
  have hσ2len : σ2.vars "len" = n := by simp [hσ2, afterRawKB]; rfl
  have hσ2B : σ2.vars "B" = Bv := by simp [hσ2, afterRawKB]; rfl
  have hσ2a : ∀ a, σ2.arrs a = σ1.arrs a := fun a => rfl
  have hσ2o : σ2.out = σ1.out := rfl
  have hσ2v : ∀ y, y ≠ "len" → y ≠ "kw" → y ≠ "K" → y ≠ "B" → σ2.vars y = σ1.vars y := by
    intro y a b c d; simp [hσ2, afterRawKB, a, b, c, d]
  -- phase 3: HB
  obtain ⟨σ3, hr3, hq3⟩ := (hbCom_spec (A := A) (Bv := Bv) (n := n) (Bi := Bi) hAn (by omega) (by omega)
    (by omega)).run (σ := σ2) ⟨hσ2len, hσ2B, by rw [hσ2a, ha1 "HB" (by decide), hσ0arr "HB"]; exact replicate_eq_arrOf _ _⟩
  have hv3 : ∀ y, y ≠ "tot" → y ≠ "i" → σ3.vars y = σ2.vars y := fun y a b =>
    hr3.frame_var y (by simp [hbCom, hbLoop, hbBody, bump, Com.wvars, a, b])
  have ha3 : ∀ a, a ≠ "HB" → σ3.arrs a = σ2.arrs a := fun a ha =>
    hr3.frame_arr a (by simp [hbCom, hbLoop, hbBody, Com.warrs, ha])
  have ho3 : σ3.out = σ2.out := hr3.out_eq (by simp [hbCom, hbLoop, hbBody, bump, Com.NoWrite])
  have hB3 : σ3.vars "B" = Bv := hq3.1.2.2.1
  have hlen3 : σ3.vars "len" = n := hq3.2.2
  have hi3 : σ3.vars "i" = n - 1 := hq3.2.1
  have hHB3 : σ3.arrs "HB" = arrOf A (fun j => if j < n - 1 then Bv + j + 1 else 0) := by
    have := hq3.1.2.2.2; rw [hi3] at this; exact this
  -- phase 4: scalars
  have hSTK3 : σ3.arrs "STK" = List.replicate A 0 := by
    rw [ha3 _ (by decide), hσ2a, ha1 _ (by decide), hσ0arr]
  have hr4 := setup_run (Bi := Bi) (n := n) (Bv := Bv) (by omega) (σ := σ3) hlen3 hB3 (by omega) (by omega)
    (by rw [hSTK3]; simp; omega)
  set σ4 := afterSetup n Bv σ3 with hσ4
  have hz : ∀ a, a ≠ "HA" → a ≠ "HB" → a ≠ "STK" → σ4.arrs a = List.replicate A 0 := by
    intro a a1 a2 a3'
    simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar, a3', if_false]
    rw [ha3 a a2, hσ2a, ha1 a a1, hσ0arr]
  have hv4 : ∀ y, y ≠ "sp" → y ≠ "hp" → y ≠ "run" → σ4.vars y = σ3.vars y := by
    intro y a b c; simp [hσ4, afterSetup, a, b, c]
  -- phases 5-7: the code arrays
  have hopsB : ∀ v ∈ opsL Δ N main, v < Bi := fun v hv => by have := opsL_lt Δ N main v hv; omega
  have hopasB : ∀ v ∈ opasL Δ N main, v < Bi := fun v hv => by have := le_wordMax_of_mem hv; omega
  have hftB : ∀ v ∈ ftL Δ N, v < Bi := fun v hv => by have := le_wordMax_of_mem hv; omega
  have hlo : (opsL Δ N main).length = progLen Δ N main := opsL_length Δ N main
  have hla : (opasL Δ N main).length = progLen Δ N main := opasL_length Δ N main
  have hlf : (ftL Δ N).length = N := ftL_length Δ N
  obtain ⟨σ5, hr5, ha5, hv5, hi5, ho5, hb5⟩ := storeSeq_run0 (Bi := Bi) "OP" (opsL Δ N main) σ4 A
    (hz "OP" (by decide) (by decide) (by decide)) (by omega) hopsB (by omega)
  obtain ⟨σ6, hr6, ha6, hv6, hi6, ho6, hb6⟩ := storeSeq_run0 (Bi := Bi) "OA" (opasL Δ N main) σ5 A
    (by rw [hb5 _ (by decide)]; exact hz "OA" (by decide) (by decide) (by decide)) (by omega) hopasB (by omega)
  obtain ⟨σ7, hr7, ha7, hv7, hi7, ho7, hb7⟩ := storeSeq_run0 (Bi := Bi) "FT" (ftL Δ N) σ6 A
    (by rw [hb6 _ (by decide), hb5 _ (by decide)]; exact hz "FT" (by decide) (by decide) (by decide)) (by omega) hftB
    (by omega)
  have hv47 : σ7.vars = σ4.vars := by rw [hv7, hv6, hv5]
  have hLoaded : Loaded Δ N main x Bv A σ7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv47, hv4 _ (by decide) (by decide) (by decide), hv3 _ (by decide) (by decide),
        hσ2v _ (by decide) (by decide) (by decide) (by decide), hv1 _ (by decide)]; rfl
    · rw [hv47]; simp [hσ4, afterSetup]
    · rw [hv47, hv4 _ (by decide) (by decide) (by decide), hv3 _ (by decide) (by decide),
        hσ2v _ (by decide) (by decide) (by decide) (by decide), hv1 _ (by decide)]; rfl
    · rw [hv47]; simp [hσ4, afterSetup]; rfl
    · rw [hv47, hv4 _ (by decide) (by decide) (by decide), hB3]
    · rw [hv47]; simp [hσ4, afterSetup]
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide)]
      simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar]
      rw [if_neg (by decide), ha3 _ (by decide), hσ2a, hha1]
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide)]
      simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar]
      rw [if_neg (by decide), hHB3]
      exact arrOf_congr (fun j _ => by unfold hbF; split_ifs <;> first | rfl | (exfalso; omega))
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide)]
      simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar]
      rw [if_true, hSTK3, replicate_eq_arrOf, set_arrOf]
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide), hz "RETPC" (by decide) (by decide) (by decide)]
      simp
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide), hz "RETH" (by decide) (by decide) (by decide)]
      simp
    · rw [hb7 _ (by decide), hb6 _ (by decide)]; exact ha5
    · rw [hb7 _ (by decide)]; exact ha6
    · exact ha7
  -- the VM run
  have hWeq' : W = (Bv + n + 1) + (mkProgF Δ N main 1 Bv).len + Bv + 3 * Kv + 3 := hWEq
  have hAbs7 : Abs ⟨0, [Bv] ++ [], [], heapOf x Bv⟩ σ7 := abs_of_loaded hLoaded hAn (by omega) hx
  have hCst7 : Cst (mkProgF Δ N main 1 Bv) ((Bv + n + 1) + (mkProgF Δ N main 1 Bv).len + Bv + 3 * Kv + 3) Bi σ7 := by
    rw [← hWeq']
    exact cst_of_loaded hLoaded (W := W) rfl (by omega) (by omega) (by omega)
  have hrep : RepL Bv (heapOf x Bv) [Bv] [toVal x] := RepL.cons (rep_input (by omega) hxBv hx) RepL.nil
  have hbd : St.Bd (Bv + n + 1) ⟨0, [Bv] ++ [], [], heapOf x Bv⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 0 ≤ _; omega
    · simp
    · intro w hw; simp at hw; omega
    · simp
    · intro q hq; simp at hq
    · show (heapOf x Bv).length ≤ Bv + n + 1
      rw [heapOf_length]; omega
    · intro q hq
      simp only [heapOf, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have := getD_lt (B := Bv) (x := x) (by omega) hxBv j
      unfold hbF
      constructor
      · omega
      · split_ifs <;> omega
  obtain ⟨w, H', σ8, hr8, hA8, hC8, hrun8, hext, hrep8, hlen8⟩ := vm_ram_correctF Δ hN hBv2 (main := main)
    (xs := [toVal x]) (y := toVal y) (c := Kv) hruns hrep hbd hAbs7 hCst7 hLoaded.run
  rw [heapOf_length] at hlen8
  have hrep8' : Rep Bv H' w (listVal y) := by rw [← toVal_list]; exact hrep8
  have hstk8 : (σ8.arrs "STK")[0]? = some w := by
    have := hA8.result.2
    simpa using this
  obtain ⟨σ9, hr9, ho9⟩ := wrCom_run (Bi := Bi) (B := Bv) (w := w) (H := H') (l := y) (σ := σ8) (by omega)
    (by omega) hrep8' hstk8 hC8.tb hA8.ha hA8.hb
  refine ⟨σ9, ?_, ?_⟩
  · exact ((hr1.seq (r2.seq (hr3.seq (hr4.seq (hr5.seq (hr6.seq (hr7.seq (hr8.seq hr9)))))))).mono
      (by have := hCost; omega))
  · rw [ho9]
    have e8 : σ8.out = σ7.out := hr8.out_eq noWrite_vmLoop
    have e4 : σ4.out = σ3.out := rfl
    rw [e8, ho7, ho6, ho5, e4, ho3, hσ2o, ho1]
    simp [σ0, initEnv]

/-- Compile the first-order program to one physical word-RAM program. Its
source receives the raw input as a list and returns the complete output list. -/
def rawProgram (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : Lax808846.Ram.Program :=
  BackreferenceMatching.InputRAM.compileWithLength solveLayout "tot" (rawCom Δ N main p)

theorem rawProgram_runs {Δ : ℕ → Option Tm} {N main bits : ℕ} (hN : ∀ f, N ≤ f → Δ f = none)
    (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2) {x y : List ℕ} (hx : x ≠ [])
    (hr : Runs Δ (rawB p x) main [toVal x] (toVal y) (rawK p x)) (hy : y.length ≤ rawK p x)
    (hfit : solveLayout.FitsWords (rawBi Δ N main p x) bits) :
    ∃ t ≤ solveLayout.const * rawCost Δ N main p x + 2,
      Lax808846.Ram.RunsTo bits (rawProgram Δ N main p) x y t := by
  obtain ⟨σ,⟨k,hk,run⟩,hout⟩ := rawCom_run Δ hN main p h0 h1 h2 hx hr hy
  have entry (v : ℕ) (hv : v ∈ x) : v < rawBi Δ N main p x := by
    have hmax := le_wordMax_of_mem hv
    have hB : wordMax x < rawB p x := bexp_gt_M _ _
    unfold rawBi
    omega
  obtain ⟨t,ht,run'⟩ := BackreferenceMatching.InputRAM.compileWithLength_runsTo hfit
    (by decide : "tot" ∈ solveLayout.scalars) (ok_rawCom Δ N main p) entry (by unfold rawBi; omega) run
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 2),by simpa [rawProgram,hout] using run'⟩

end Lax689794Proofs.Fun.Load
end
section
namespace WordRAM.Functional

open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794Proofs.Fun.VM.Ram ToVal
open Lax808846Proofs.Compile

def polynomialKP (C d : ℕ) : KP := ⟨C,1,1,d⟩

private theorem pK (x : List ℕ) (C d : ℕ) : rawK (polynomialKP C d) x = C*(x.length+1)^d := by
  simp [rawK,polynomialKP,KP.k]

private theorem poly_layout (Δ : ℕ → Option Tm) (N main C d : ℕ) (hd : 1≤d) :
    ∃ a, ∀ (x : List ℕ) (scale : ℕ), x.length ≤ scale → wordMax x ≤ scale →
      solveLayout.FitsWords (rawBi Δ N main (polynomialKP C d) x) (BackreferenceMatching.wordBits a scale) := by
  let p := polynomialKP C d
  let κ := kappa Δ N main p
  let coeff := 2*(C+1)^2+4*C+κ+40
  obtain ⟨a,fit⟩ := BackreferenceMatching.polynomial_layout_fits solveLayout coeff (d*2)
  refine ⟨a,?_⟩
  intro x scale hl hm
  let s := scale+2
  let H := s^d
  let P := s^(d*2)
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsH : s ≤ H := by simpa [H] using Nat.pow_le_pow_right hs hd
  have hHP : H≤P := Nat.pow_le_pow_right hs (by omega)
  have h1P : 1≤P := Nat.one_le_pow _ _ hs
  have hM2 : wordMax x+2 ≤ H := by dsimp [s] at hsH; omega
  have K₁ : rawK p x ≤ C*H := by
    rw [pK]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [s]; omega) _)
  have K₂ := K₁.trans (Nat.mul_le_mul_left C hHP)
  have hsum : wordMax x+rawK p x+2 ≤ (C+1)*H := by rw [Nat.succ_mul]; omega
  have hsq := Nat.pow_le_pow_left hsum 2
  have hsq' : ((C+1)*H)^2 = (C+1)^2*P := by rw [mul_pow]; dsimp [H,P]; rw [pow_mul]
  rw [hsq'] at hsq
  have hκ : κ ≤ κ*P := by simpa using Nat.mul_le_mul_left κ h1P
  apply fit _ _ (by unfold rawBi; omega)
  change 2*((wordMax x+rawK p x+2)^2+1)+4*(rawK p x+x.length+8)+κ ≤ coeff*P
  have hrest : x.length ≤ P := by dsimp [s] at hsH; omega
  rw [show coeff*P = 2*((C+1)^2*P)+4*(C*P)+κ*P+40*P by dsimp [coeff]; ring]
  omega

/-- A single program computes every bounded evaluation of the given first-order
program on a raw sequential input. Input and output are both charged. The
external scale need only dominate the length and every input entry. -/
theorem compile_polynomial_transducer (Δ : ℕ → Option Tm) (N main C d : ℕ)
    (endOfTable : ∀ f, N≤f → Δ f=none) (hC : 1≤C) (hd : 1≤d) :
    ∃ (p : Lax808846.Ram.Program) (a c : ℕ), ∀ (x y : List ℕ) (scale : ℕ),
      x≠[] → x.length ≤ scale → (∀ v ∈ x, v ≤ scale) →
      let K := C*(x.length+1)^d
      y.length≤K → Runs Δ ((x.foldr max 0+K+2)^2+1) main [toVal x] (toVal y) K →
      ∃ t, Lax808846.Ram.RunsTo ((a+1)*(1+Nat.log2 (scale+2))) p x y t ∧ t≤c*(x.length+1)^d := by
  let kp := polynomialKP C d
  let κ := kappa Δ N main kp
  obtain ⟨a,hfit⟩ := poly_layout Δ N main C d hd
  refine ⟨rawProgram Δ N main kp,a,solveLayout.const*κ*(C+1)+2,?_⟩
  intro x y scale hx hl he K hy hr
  have hmax (xs : List ℕ) (hs : ∀ v ∈ xs, v ≤ scale) : wordMax xs ≤ scale := by
    induction xs with
    | nil => simp [wordMax]
    | cons v l ih => exact max_le (hs v (.head _)) (ih (fun z hz => hs z (.tail _ hz)))
  have hK := pK x C d
  change rawK kp x = C*(x.length+1)^d at hK
  have hr' : Runs Δ (rawB kp x) main [toVal x] (toVal y) (rawK kp x) := by
    unfold rawB bexp; rw [hK]; exact hr
  obtain ⟨t,ht,run⟩ := rawProgram_runs endOfTable kp hC (by change 1 ≤ 1; decide) (by change 1 ≤ 1; decide) hx hr' (by rwa [hK])
    (hfit x scale hl (hmax x he))
  refine ⟨t,run,?_⟩
  let v := (x.length+1)^d
  have h1 : 1≤v := Nat.one_le_pow _ _ (by omega)
  have hlen : x.length+1 ≤ v := by simpa [v] using Nat.pow_le_pow_right (show 1≤x.length+1 by omega) hd
  have hs : rawK kp x+x.length+1 ≤ (C+1)*v := by rw [hK,Nat.succ_mul]; change C*v+x.length+1 ≤ C*v+v; omega
  have hm := Nat.mul_le_mul_left solveLayout.const (Nat.mul_le_mul_left κ hs)
  change t ≤ solveLayout.const*(κ*(rawK kp x+x.length+1))+2 at ht
  change t ≤ (solveLayout.const*κ*(C+1)+2)*v
  calc
    t ≤ solveLayout.const*(κ*((C+1)*v))+2 := ht.trans (Nat.add_le_add_right hm 2)
    _ ≤ solveLayout.const*(κ*((C+1)*v))+2*v := by omega
    _ = _ := by ring

end WordRAM.Functional
end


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

theorem Δ_nth : Δ fNth = some nthTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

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

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47


section
namespace BackreferenceMatching

variable {q : ℕ}

theorem run_alt_iff {e f : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.alt e f) ρ w σ i ↔ Run e ρ w σ i ∨ Run f ρ w σ i := by
  constructor
  · intro h
    cases h with
    | left h => exact Or.inl h
    | right h => exact Or.inr h
  · rintro (h | h)
    · exact .left h
    · exact .right h

theorem run_seq_iff {e f : Expr q} {ρ τ : Valuation q} {w : Word q} {n : ℕ} :
    Run (.seq e f) ρ w τ n ↔
      ∃ u v σ i j, Run e ρ u σ i ∧ Run f σ v τ j ∧ w = u ++ v ∧ n = i + j := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => exact ⟨_, _, _, _, _, h₁, h₂, rfl, rfl⟩
  · rintro ⟨u,v,σ,i,j,h₁,h₂,rfl,rfl⟩
    exact .seq h₁ h₂

theorem run_capture_iff {e : Expr q} {x : ℕ} {ρ τ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.capture x e) ρ w τ i ↔ ∃ σ, Run e ρ w σ i ∧ τ = Function.update σ x w := by
  constructor
  · intro h
    cases h with
    | capture _ h => exact ⟨_, h, rfl⟩
  · rintro ⟨σ,h,rfl⟩
    exact .capture _ h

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

theorem zeroRegex_correct (e : Expr q) (ρ : Valuation q) (w : Word q) :
    w ∈ (zeroRegex e).matches' ↔ ∃ σ, Run e ρ w σ 0 :=
  ⟨run_of_zero_mem e ρ, fun ⟨_,h⟩ => h.zero_mem rfl⟩

theorem zeroRegex_size (e : Expr q) : regSize (zeroRegex e) ≤ e.size := by
  induction e <;> simp_all [zeroRegex, regSize, Expr.size] <;> omega

end BackreferenceMatching
end

section
open scoped Computability

namespace BackreferenceMatching

variable {q : ℕ}

def Produces (e : Expr q) (ρ : Valuation q) (w : Word q) (σ : Valuation q) : Prop :=
  ∃ i, Run e ρ w σ i

theorem produces_seq {e f : Expr q} {ρ τ : Valuation q} {w : Word q} :
    Produces (.seq e f) ρ w τ ↔
      ∃ u v σ, Produces e ρ u σ ∧ Produces f σ v τ ∧ w = u ++ v := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨u,v,σ,i,j,hu,hv,hw,_⟩ := run_seq_iff.mp h
    exact ⟨u,v,σ,⟨i,hu⟩,⟨j,hv⟩,hw⟩
  · rintro ⟨u,v,σ,⟨i,hu⟩,⟨j,hv⟩,rfl⟩
    exact ⟨i+j,.seq hu hv⟩

theorem produces_capture {e : Expr q} {x : ℕ} {ρ τ : Valuation q} {w : Word q} :
    Produces (.capture x e) ρ w τ ↔ ∃ σ, Produces e ρ w σ ∧ τ = Function.update σ x w := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨σ,hs,he⟩ := run_capture_iff.mp h
    exact ⟨σ,⟨i,hs⟩,he⟩
  · rintro ⟨σ,⟨i,hs⟩,rfl⟩
    exact ⟨i,.capture x hs⟩

/-- An expression may inspect the store but every successful run preserves it. -/
def ReadOnly (e : Expr q) (L : Valuation q → Language (Fin q)) : Prop :=
  ∀ ρ w σ, Produces e ρ w σ ↔ w ∈ L ρ ∧ σ = ρ

theorem readOnly_zero : ReadOnly (.zero : Expr q) (fun _ => 0) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h
  · rintro ⟨h,_⟩; exact False.elim h

theorem readOnly_eps : ReadOnly (.eps : Expr q) (fun _ => 1) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩; obtain rfl : w = [] := h; exact ⟨_,.eps _⟩

theorem readOnly_letter (a : Fin q) : ReadOnly (.letter a) (fun _ => {[a]}) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩; obtain rfl : w = [a] := h; exact ⟨_,.letter _ _⟩

theorem readOnly_ref (x : ℕ) : ReadOnly (.read x : Expr q) (fun ρ => {ρ x}) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨h,hs⟩; subst σ; obtain rfl : w = ρ x := h; exact ⟨_,.read _ _⟩

theorem ReadOnly.alt {e f : Expr q} {L K : Valuation q → Language (Fin q)}
    (h : ReadOnly e L) (g : ReadOnly f K) : ReadOnly (.alt e f) (fun ρ => L ρ + K ρ) := by
  intro ρ w σ
  constructor
  · rintro ⟨i,h₀⟩
    rcases run_alt_iff.mp h₀ with hv | hv
    · obtain ⟨hw,hs⟩ := (h _ _ _).mp ⟨i,hv⟩; exact ⟨Or.inl hw,hs⟩
    · obtain ⟨hw,hs⟩ := (g _ _ _).mp ⟨i,hv⟩; exact ⟨Or.inr hw,hs⟩
  · rintro ⟨(hw | hw),rfl⟩
    · obtain ⟨i,hv⟩ := (h _ _ _).mpr ⟨hw,rfl⟩; exact ⟨i,.left hv⟩
    · obtain ⟨i,hv⟩ := (g _ _ _).mpr ⟨hw,rfl⟩; exact ⟨i,.right hv⟩

theorem ReadOnly.seq {e f : Expr q} {L K : Valuation q → Language (Fin q)}
    (h : ReadOnly e L) (g : ReadOnly f K) : ReadOnly (.seq e f) (fun ρ => L ρ * K ρ) := by
  intro ρ w σ
  rw [produces_seq]
  constructor
  · rintro ⟨u,v,τ,hu,hv,rfl⟩
    obtain ⟨hl,rfl⟩ := (h _ _ _).mp hu
    obtain ⟨hr,rfl⟩ := (g _ _ _).mp hv
    exact ⟨Language.append_mem_mul hl hr,rfl⟩
  · rintro ⟨hw,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    exact ⟨u,v,_,(h _ _ _).mpr ⟨hu,rfl⟩,(g _ _ _).mpr ⟨hv,rfl⟩,rfl⟩

theorem ReadOnly.star {e : Expr q} {L : Valuation q → Language (Fin q)}
    (h : ReadOnly e L) : ReadOnly e.star (fun ρ => (L ρ)∗) := by
  intro ρ w σ
  constructor
  · rintro ⟨i,hr⟩
    have hs := run_star_iff.mp hr
    clear hr
    induction hs with
    | nil => exact ⟨Language.nil_mem_kstar _,rfl⟩
    | cons head _ ih =>
      obtain ⟨hu,rfl⟩ := (h _ _ _).mp ⟨_,head⟩
      obtain ⟨hv,rfl⟩ := ih
      obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hv
      exact ⟨Language.mem_kstar.mpr ⟨_ :: chunks,rfl,by simpa using And.intro hu hc⟩,rfl⟩
  · rintro ⟨hw,rfl⟩
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks with
    | nil => exact ⟨0,.starZero _ _⟩
    | cons u us ih =>
      obtain ⟨i,h₁⟩ := (h _ _ _).mpr ⟨hc u (.head _),rfl⟩
      obtain ⟨j,h₂⟩ := ih (fun v hv => hc v (.tail _ hv))
      exact ⟨_,.starStep h₁ h₂⟩

def embedReg : Reg q → Expr q
  | .zero => .zero
  | .epsilon => .eps
  | .char a => .letter a
  | .plus e f => .alt (embedReg e) (embedReg f)
  | .comp e f => .seq (embedReg e) (embedReg f)
  | .star e => .star (embedReg e)

theorem readOnly_embed (r : Reg q) : ReadOnly (embedReg r) (fun _ => r.matches') := by
  induction r with
  | zero => exact readOnly_zero
  | epsilon => exact readOnly_eps
  | char a => exact readOnly_letter a
  | plus _ _ il ir => exact il.alt ir
  | comp _ _ il ir => exact il.seq ir
  | star _ ih => exact ih.star

def Branch.expression (p : Branch q) (x : ℕ) : Expr q :=
  .seq (embedReg p.first) (.seq (.capture x (embedReg p.copy))
    (.seq (embedReg p.middle) (.seq (.read x) (embedReg p.last))))

theorem branch_expression_iff (p : Branch q) (x : ℕ) (w : Word q) :
    Matches (p.expression x) w ↔ ABCBD p w := by
  change (∃ σ, Produces _ (initial q) w σ) ↔ _
  constructor
  · rintro ⟨σ,h⟩
    obtain ⟨a,t,ρ,ha,ht,rfl⟩ := produces_seq.mp h
    obtain ⟨hal,rfl⟩ := (readOnly_embed _ _ _ _).mp ha
    obtain ⟨b,t,ρ,hb,ht,rfl⟩ := produces_seq.mp ht
    obtain ⟨ρ',hbody,rfl⟩ := produces_capture.mp hb
    obtain ⟨hbl,rfl⟩ := (readOnly_embed _ _ _ _).mp hbody
    obtain ⟨c,t,ρ,hc,ht,rfl⟩ := produces_seq.mp ht
    obtain ⟨hcl,rfl⟩ := (readOnly_embed _ _ _ _).mp hc
    obtain ⟨u,d,ρ,hu,hd,rfl⟩ := produces_seq.mp ht
    obtain ⟨he,rfl⟩ := (readOnly_ref _ _ _ _).mp hu
    have eq : u = b := by
      simpa only [Function.update_self] using (show u = (Function.update (initial q) x b) x from he)
    obtain ⟨hdl,_⟩ := (readOnly_embed _ _ _ _).mp hd
    exact ⟨a,b,c,d,hal,hbl,hcl,hdl,by simp [eq,List.append_assoc]⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩
    let ρ := initial q
    let σ := Function.update ρ x b
    refine ⟨σ,produces_seq.mpr ⟨a,b ++ (c ++ (b ++ d)),ρ,(readOnly_embed _ _ _ _).mpr ⟨ha,rfl⟩,?_,
      by simp [List.append_assoc]⟩⟩
    refine produces_seq.mpr ⟨b,_,σ,produces_capture.mpr ⟨ρ,(readOnly_embed _ _ _ _).mpr ⟨hb,rfl⟩,rfl⟩,?_,rfl⟩
    refine produces_seq.mpr ⟨c,_,σ,(readOnly_embed _ _ _ _).mpr ⟨hc,rfl⟩,?_,rfl⟩
    exact produces_seq.mpr ⟨b,d,σ,(readOnly_ref _ _ _ _).mpr ⟨show b = σ x by simp [σ],rfl⟩,
      (readOnly_embed _ _ _ _).mpr ⟨hd,rfl⟩,rfl⟩

end BackreferenceMatching
end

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

theorem lastCapture_iff (x : ℕ) (e : Expr q) (ρ : Valuation q) (w value : Word q) :
    (∃ σ, Run e ρ w σ 0 ∧ σ x = value) ↔
      (w ∈ (noWrite x e).matches' ∧ ρ x = value) ∨
        ∃ p ∈ lastFrames x e, p.describes w value := by
  constructor
  · rintro ⟨σ,h,rfl⟩
    rcases h.classifyLast rfl x with ⟨hw,hx⟩ | hc
    · exact .inl ⟨hw,hx.symm⟩
    · exact .inr hc
  · rintro (⟨hw,rfl⟩ | ⟨p,hp,hw⟩)
    · exact run_of_noWrite x e ρ hw
    · exact run_of_lastFrame x e hp hw ρ

end BackreferenceMatching
end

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

section
namespace BackreferenceMatching

variable {q : ℕ}

theorem input_size_bounds (e : Expr q) :
    e.size ≤ (exprCode e).length ∧ (exprCode e).length ≤ 2 * e.size := by
  suffices h : ∀ xs : List ℕ, e.size ≤ (exprCodeWith xs e).length ∧
      (exprCodeWith xs e).length ≤ 2*e.size from h _
  intro xs
  induction e <;> simp_all [exprCodeWith,Expr.size] <;> omega

theorem regCode_length_le (r : Reg q) : (regCode r).length ≤ 2 * regSize r := by
  induction r <;> simp_all [regCode,regSize] <;> omega

theorem branchCode_length_le (p : Branch q) : p.code.length ≤ 2 * p.size := by
  have ha := regCode_length_le p.first
  have hb := regCode_length_le p.copy
  have hc := regCode_length_le p.middle
  have hd := regCode_length_le p.last
  simp only [Branch.code,Branch.size,List.length_append]
  omega

private theorem flatMap_bound {α β : Type} (f : α → List β) (l : List α) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (.head _)
    have hl := ih (fun b hb => h b (.tail _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

theorem normalize_output_length (e : Expr q) :
    (normalize e).code.length ≤ 23 * e.size^4 := by
  obtain ⟨hcount,hregular,hbranches⟩ := normalize_sizes e
  have hp : e.size ≤ e.size^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left e.size (expr_size_pos e)
  have positive : 1 ≤ e.size^2 := (expr_size_pos e).trans_le hp
  have hreg := regCode_length_le (normalize e).regular
  have hpiece : ∀ p ∈ (normalize e).branches, p.code.length ≤ 12*e.size^2 := by
    intro p hm
    obtain ⟨ha,hb,hc,hd⟩ := hbranches p hm
    have hlen := branchCode_length_le p
    unfold Branch.size at hlen
    omega
  have hflat := flatMap_bound Branch.code (normalize e).branches _ hpiece
  have hmul := Nat.mul_le_mul_right (12*e.size^2) hcount
  have hh : e.size^2 ≤ e.size^4 := by
    calc
      e.size^2 ≤ e.size^2*e.size^2 := by simpa using Nat.mul_le_mul_left (e.size^2) positive
      _ = _ := by ring
  rw [show e.size^2*(12*e.size^2) = 12*e.size^4 by ring] at hmul
  simp only [NormalForm.code,List.length_append,List.length_cons]
  omega

theorem normalSize_of_five_le (e : Expr q) {c : ℕ} (hc : 5 ≤ c) :
    NormalSize c e.size (normalize e) := by
  obtain ⟨hk,hr,hb⟩ := normalize_sizes e
  have big := Nat.mul_le_mul_right (e.size^2) hc
  have lin : e.size ≤ c * e.size := by
    simpa using Nat.mul_le_mul_right e.size (show 1 ≤ c by omega)
  unfold NormalSize
  refine ⟨by omega,hr.trans big,?_⟩
  intro p hp
  obtain ⟨ha,hb',hm,hd⟩ := hb p hp
  exact ⟨by omega,hb'.trans lin,by omega,hd.trans lin⟩

/-- Compilation obligation for the explicit tree transformation. -/
def EmitsNormalization (p : Program) (a c : ℕ) (e : Expr q) : Prop :=
  ∃ t, Lax808846.Ram.RunsTo (wordBits a ((exprCode e).length + q + 8)) p
    (exprCode e) (normalize e).code t ∧ t ≤ c*e.size^4

theorem normalizesWithin_of_emits {p : Program} {a c : ℕ} {e : Expr q}
    (he : BoundedUse 1 e) (h : EmitsNormalization p a c e) :
    NormalizesWithin p a (max c 5) e := by
  obtain ⟨t,ht,hcost⟩ := h
  exact ⟨normalize e,t,ht,hcost.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
    normalSize_of_five_le e (Nat.le_max_right _ _),normalize_correct he⟩

end BackreferenceMatching
end

section
namespace BackreferenceMatching

variable {q : ℕ}

def rename (names : ℕ → ℕ) : Expr q → Expr q
  | .zero => .zero
  | .eps => .eps
  | .letter a => .letter a
  | .alt e f => .alt (rename names e) (rename names f)
  | .seq e f => .seq (rename names e) (rename names f)
  | .star e => .star (rename names e)
  | .capture x e => .capture (names x) (rename names e)
  | .read x => .read (names x)

/-- Read a single prefix-coded syntax tree. The unconsumed suffix is the next
tree, or the subject word. Fuel bounds the nesting depth. -/
def parseExpr (q : ℕ) : ℕ → List ℕ → Option (Expr q × List ℕ)
  | 0, _ => none
  | _+1, 0 :: t => some (.zero,t)
  | _+1, 1 :: t => some (.eps,t)
  | _+1, 2 :: a :: t => if h : a<q then some (.letter ⟨a,h⟩,t) else none
  | f+1, 3 :: t => do
    let (e,r) ← parseExpr q f t
    let (h,s) ← parseExpr q f r
    return (.alt e h,s)
  | f+1, 4 :: t => do
    let (e,r) ← parseExpr q f t
    let (h,s) ← parseExpr q f r
    return (.seq e h,s)
  | f+1, 5 :: t => do
    let (e,r) ← parseExpr q f t
    return (.star e,r)
  | f+1, 6 :: x :: t => do
    let (e,r) ← parseExpr q f t
    return (.capture x e,r)
  | _+1, 7 :: x :: t => some (.read x,t)
  | _+1, _ => none

theorem parseExpr_code (xs : List ℕ) (e : Expr q) (fuel : ℕ) (rest : List ℕ)
    (hf : e.size ≤ fuel) :
    parseExpr q fuel (exprCodeWith xs e ++ rest) = some (rename xs.idxOf e,rest) := by
  induction e generalizing fuel rest with
  | zero | eps | letter _ | read _ =>
    cases fuel <;> simp_all [Expr.size,exprCodeWith,parseExpr,rename]
  | star e ih | capture _ e ih =>
    cases fuel with
    | zero => simp [Expr.size] at hf
    | succ f =>
      have hh : e.size ≤ f := by simp [Expr.size] at hf; omega
      simp [exprCodeWith,parseExpr,rename,ih f rest hh]
  | alt e h ih₁ ih₂ | seq e h ih₁ ih₂ =>
    cases fuel with
    | zero => simp [Expr.size] at hf
    | succ f =>
      have he : e.size ≤ f := by simp [Expr.size] at hf; omega
      have hh : h.size ≤ f := by simp [Expr.size] at hf; omega
      simp [exprCodeWith,parseExpr,rename,List.append_assoc,ih₁ _ _ he,ih₂ _ _ hh]

theorem parse_regexInput (e : Expr q) (w : Word q) :
    parseExpr q (regexInput e w).length (regexInput e w) =
      some (rename e.variables.eraseDups.idxOf e,wordCode w) := by
  apply parseExpr_code
  have := (input_size_bounds e).1
  simp [regexInput]
  omega

def asReg : Expr q → Option (Reg q)
  | .zero => some .zero
  | .eps => some .epsilon
  | .letter a => some (.char a)
  | .alt e f => return .plus (← asReg e) (← asReg f)
  | .seq e f => return .comp (← asReg e) (← asReg f)
  | .star e => return .star (← asReg e)
  | .capture _ _ | .read _ => none

@[simp] theorem asReg_embed (r : Reg q) : asReg (embedReg r) = some r := by
  induction r <;> simp_all [asReg,embedReg]

@[simp] theorem rename_embed (f : ℕ → ℕ) (r : Reg q) : rename f (embedReg r) = embedReg r := by
  induction r <;> simp_all [rename,embedReg]

theorem embed_code (xs : List ℕ) (r : Reg q) : exprCodeWith xs (embedReg r) = regCode r := by
  induction r <;> simp_all [embedReg,exprCodeWith,regCode]

theorem embed_size (r : Reg q) : (embedReg r).size = regSize r := by
  induction r <;> simp_all [embedReg,regSize,Expr.size]

def parseReg (q fuel : ℕ) (input : List ℕ) : Option (Reg q × List ℕ) := do
  let (e,rest) ← parseExpr q fuel input
  return (← asReg e,rest)

theorem parseReg_code (r : Reg q) (fuel : ℕ) (rest : List ℕ) (h : regSize r ≤ fuel) :
    parseReg q fuel (regCode r ++ rest) = some (r,rest) := by
  have h' := parseExpr_code ([] : List ℕ) (embedReg r) fuel rest (by simpa [embed_size] using h)
  rw [embed_code,rename_embed] at h'
  simp [parseReg,h']

def parseBranch (q fuel : ℕ) (input : List ℕ) : Option (Branch q × List ℕ) := do
  let (a,t) ← parseReg q fuel input
  let (b,t) ← parseReg q fuel t
  let (c,t) ← parseReg q fuel t
  let (d,s) ← parseReg q fuel t
  return (⟨a,b,c,d⟩,s)

theorem parseBranch_code (p : Branch q) (rest : List ℕ) (fuel : ℕ) (h : p.size ≤ fuel) :
    parseBranch q fuel (p.code ++ rest) = some (p,rest) := by
  obtain ⟨a,b,c,d⟩ := p
  simp [Branch.size] at h
  simp [parseBranch,Branch.code,List.append_assoc,parseReg_code a _ _ (by omega : regSize a ≤ fuel),
    parseReg_code b _ _ (by omega : regSize b ≤ fuel),parseReg_code c _ _ (by omega : regSize c ≤ fuel),
    parseReg_code d _ _ (by omega : regSize d ≤ fuel)]

end BackreferenceMatching
end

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

section
namespace BackreferenceMatching.Functional

open Lax689794Proofs.Fun

variable {q : ℕ}

def emitRegInto : Reg q → List ℕ → List ℕ
  | .zero, tail => 0 :: tail
  | .epsilon, tail => 1 :: tail
  | .char a, tail => 2 :: a.val :: tail
  | .plus e f, tail => 3 :: emitRegInto e (emitRegInto f tail)
  | .comp e f, tail => 4 :: emitRegInto e (emitRegInto f tail)
  | .star e, tail => 5 :: emitRegInto e tail

theorem emitReg_eq (r : Reg q) (tail : List ℕ) : emitRegInto r tail = regCode r ++ tail := by
  induction r generalizing tail <;> simp_all [emitRegInto,regCode,List.append_assoc]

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

/-- Prefix output is constructed in time linear in the regular syntax tree,
including deeply left-associated expressions. -/
theorem emitReg_runs {Δ : ℕ → Option Tm} {B : ℕ} (hf : Δ fEmitReg = some emitRegTm) (hB : 6 < B)
    (r : Reg q) (tail : List ℕ) :
    Runs Δ B fEmitReg [regVal r,ToVal.toVal tail] (ToVal.toVal (emitRegInto r tail)) (96*regSize r) := by
  induction r generalizing tail with
  | zero | epsilon | char _ =>
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (first
       | ((apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.iteT);
            (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.fst);
            (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl);
            (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => simp);
            (on_goal 3 => apply EvLe.var); rfl; rfl) <;> assumption)
       | ((apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.iteF);
            (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.fst);
            (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl);
            (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
            (on_goal 3 => apply EvLe.iteT); (on_goal 3 => apply EvLe.eq);
            (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
            (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl); (on_goal 3 => omega);
            (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => simp);
            (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.snd);
            (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.var); rfl; rfl; rfl) <;> assumption))
    · simp [regSize] <;> omega
  | plus e f ih₁ ih₂ | comp e f ih₁ ih₂ =>
    have hl := ih₁ (emitRegInto f tail)
    have hr := ih₂ tail
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.iteF);
       (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => apply EvLe.iteF); (on_goal 3 => apply EvLe.eq);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => apply EvLe.iteT); (on_goal 3 => apply EvLe.lt);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => simp);
       (on_goal 3 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply Runs.evle ?_ ?_);
       (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
       (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 9 => rfl); (on_goal 9 => rfl);
       (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · simp [regSize] <;> omega
  | star e ih =>
    have he := ih tail
    refine Runs.mk hf ?_
    apply EvLe.mono
    · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.iteF);
       (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => apply EvLe.iteF); (on_goal 3 => apply EvLe.eq);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => apply EvLe.iteF); (on_goal 3 => apply EvLe.lt);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLe.lit); (on_goal 3 => rfl); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => apply Runs.evle ?_ ?_);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp [regSize] <;> omega

end BackreferenceMatching.Functional
end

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

/-- Decoding the canonical names is sufficient to reproduce the entire encoded
output, including the order of all branches. -/
theorem normalization_from_input (e : Expr q) (tail : List ℕ) :
    ∃ decoded, parseExpr q (exprCode e).length (exprCode e ++ tail) = some (decoded,tail) ∧
      normalize decoded = normalize e := by
  exact ⟨rename e.variables.eraseDups.idxOf e,
    parseExpr_code _ e _ tail (input_size_bounds e).1, normalize_canonical e⟩

end BackreferenceMatching
end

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

theorem emitBranch_runs {Δ : ℕ → Option Tm} {B : ℕ}
    (hf : Δ fEmitReg = some emitRegTm) (hb : Δ fEmitBranch = some emitBranchTm)
    (hB : 6 < B) (p : Branch q) :
    Runs Δ B fEmitBranch [.nat 0,toVal p] (toVal p.code) (96*p.size+64) := by
  let d := emitRegInto p.last []
  let c := emitRegInto p.middle d
  let b := emitRegInto p.copy c
  have hd := emitReg_runs (B := B) hf hB p.last []
  have hc := emitReg_runs (B := B) hf hB p.middle d
  have hb' := emitReg_runs (B := B) hf hB p.copy c
  have ha := emitReg_runs (B := B) hf hB p.first b
  have he : p.code = emitRegInto p.first b := by simp [Branch.code,b,c,d,emitReg_eq,List.append_assoc]
  rw [he]
  refine Runs.mk hb ?_
  apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply Runs.evle ?_ ?_); (on_goal 8 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply Runs.evle ?_ ?_);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.fst);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.var); (on_goal 15 => apply EvLL.cons);
     (on_goal 15 => apply Runs.evle ?_ ?_); (on_goal 19 => apply EvLL.cons);
     (on_goal 17 => apply EvLe.snd); (on_goal 17 => apply EvLe.snd);
     (on_goal 17 => apply EvLe.snd); (on_goal 17 => apply EvLe.var);
     (on_goal 21 => apply EvLL.cons); (on_goal 21 => apply EvLe.lit);
     (on_goal 23 => exact EvLL.nil); (on_goal 17 => rfl); (on_goal 17 => omega);
     (on_goal 17 => rfl); (on_goal 17 => assumption); (on_goal 15 => exact EvLL.nil);
     (on_goal 11 => rfl); (on_goal 11 => assumption); (on_goal 9 => exact EvLL.nil);
     (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · simp only [Branch.size]; omega

end BackreferenceMatching.Functional
end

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

theorem normalize_runs {B : ℕ} (e : Expr q) (hB : 90+8*e.size^2 < B) :
    Runs normalTable B fNormalize [toVal e] (toVal (normalize e).code) (100000*(e.size+1)^4) := by
  let cs := readCuts e
  let n := normalize e
  have h80 : 80 < B := by omega
  have hid₁ : fCutBranches < B := by unfold fCutBranches; omega
  have hid₂ : fEmitBranch < B := by unfold fEmitBranch; omega
  have hcuts : cs.length ≤ e.size := readCuts_length e
  obtain ⟨hbn,hrn,hparts⟩ := normalize_sizes e
  have hbs : n.branches.length ≤ e.size^2 := hbn
  have hre : regSize n.regular ≤ 5*e.size^2 := hrn
  have hcs (p : ReadCut q) (h : p ∈ cs) := (readCut_sizes h).1
  have hs (p : Branch q) (h : p ∈ n.branches) : p.size ≤ 6*(e.size+1)^2 := by
    obtain ⟨ha,hb,hc,hd⟩ := hparts p h
    simp only [Branch.size]
    ring_nf
    omega
  let ck := fun (p : ReadCut q) => 5000*(p.before.size+1)^2
  let bk := fun (p : Branch q) => 96*p.size+64
  have hca := Lib1.flatMap_runs normal_ext B fCutBranches (.nat 0) ReadCut.branches ck cs
    (fun p _ => cutBranches_runs normal_ext normal_callbacks rfl rfl rfl h80 p)
  have hba := Lib1.flatMap_runs normal_ext B fEmitBranch (.nat 0) Branch.code bk n.branches
    (fun p _ => emitBranch_runs rfl rfl (by omega) p)
  have csBound := sum_map_bound cs (fun p => ck p+10*p.branches.length+20) (6000*(e.size+1)^2) (by
    intro p hp
    have h1 := hcs p hp
    have h2 := Nat.pow_le_pow_left (show p.before.size+1 ≤ e.size+1 by omega) 2
    have h3 : p.branches.length ≤ p.before.size := by
      simpa [ReadCut.branches] using lastFrames_length p.name p.before
    dsimp [ck]
    ring_nf at h2 ⊢
    omega)
  have brBound := sum_map_bound n.branches (fun p => bk p+10*p.code.length+20) (1000*(e.size+1)^2) (by
    intro p hp
    have h1 := hs p hp
    have h2 := branchCode_length_le p
    dsimp [bk]
    ring_nf at h1 ⊢
    omega)
  let tail := n.branches.length :: n.branches.flatMap Branch.code
  have hread := readCuts_runs (B := B) normal_ext normal_callbacks rfl rfl h80 e
  have hz := project_runs (Δ := normalTable) (B := B) rfl (by omega) false 0 e
  have hr := regularCases_runs (Δ := normalTable) (B := B) rfl rfl (by omega) (zeroRegex e) cs e.size hcs
  have hl := Lib1.length_runs normal_ext B n.branches (by omega)
  have he := emitReg_runs (Δ := normalTable) (B := B) rfl (by omega) n.regular tail
  rw [emitReg_eq] at he
  have cs' := Nat.mul_le_mul_left (6000*(e.size+1)^2) hcuts
  have br' := Nat.mul_le_mul_left (1000*(e.size+1)^2) hbs
  have regular' := Nat.mul_le_mul_left (128*e.size+100) hcuts
  refine Runs.mk (show normalTable fNormalize = some normalizeTm from rfl) ?_
  apply EvLe.mono
  · (apply EvLe.letE; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?_ ?_;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
     (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => assumption); apply Runs.evle ?_ ?_;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply Runs.evle ?_ ?_);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply Runs.evle ?_ ?_);
     (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.lit);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
     (on_goal 11 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => omega); (on_goal 6 => rfl);
     (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => assumption);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply Runs.evle ?_ ?_);
     (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil);
     (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => apply Runs.evle ?_ ?_); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var); (on_goal 9 => exact EvLL.nil);
     (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil);
     (on_goal 2 => assumption))
  · ring_nf at cs' br' regular' csBound brBound ⊢
    omega

/-- The closed program reads the actual, canonically numbered input stream and
writes the exact byte stream prescribed by the normalization. -/
theorem main_runs {B : ℕ} (e : Expr q) (hB : 90+8*e.size^2 < B) :
    Runs normalTable B fMain [toVal (exprCode e)] (toVal (normalize e).code) (101000*(e.size+1)^4) := by
  let names := e.variables.eraseDups
  have hparse := parse_runs (Δ := normalTable) (B := B) rfl (by omega) names e []
  simp only [List.append_nil] at hparse
  have hn := normalize_runs (B := B) (rename names.idxOf e) (by simpa using hB)
  have hren : normalize (rename names.idxOf e) = normalize e := normalize_canonical e
  rw [hren,rename_size_eq] at hn
  refine Runs.mk (show normalTable fMain = some normalMainTm from rfl) ?_
  apply EvLe.mono
  · (apply Runs.evle ?_ ?_; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply Runs.evle ?_ ?_);
     (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 5 => rfl); (on_goal 5 => assumption); (on_goal 2 => exact EvLL.nil);
     (on_goal 2 => assumption))
  · ring_nf; omega

end BackreferenceMatching.Functional
end

section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}

private theorem variables_length (e : Expr q) : e.variables.length ≤ e.size := by
  induction e <;> simp_all [Expr.variables,Expr.size] <;> omega

private theorem encoded_values (e : Expr q) (xs : List ℕ) :
    ∀ v ∈ exprCodeWith xs e, v ≤ q+xs.length+8 := by
  induction e with
  | zero | eps =>
    intro v hv
    simp [exprCodeWith] at hv
    omega
  | letter a =>
    intro v hv
    have ha := a.isLt
    simp [exprCodeWith] at hv
    omega
  | read x =>
    intro v hv
    have hx := List.idxOf_le_length (a := x) (l := xs)
    simp [exprCodeWith] at hv
    omega
  | alt e f ih₁ ih₂ | seq e f ih₁ ih₂ =>
    intro v hv
    simp only [exprCodeWith,List.mem_cons,List.mem_append] at hv
    rcases hv with rfl|h|h
    · omega
    · exact ih₁ v h
    · exact ih₂ v h
  | star e ih =>
    intro v hv
    simp only [exprCodeWith,List.mem_cons] at hv
    rcases hv with rfl|h
    · omega
    · exact ih v h
  | capture x e ih =>
    intro v hv
    simp only [exprCodeWith,List.mem_cons] at hv
    rcases hv with rfl|rfl|h
    · omega
    · have h := List.idxOf_le_length (a := x) (l := xs); omega
    · exact ih v h

private theorem input_entries_le (e : Expr q) : ∀ v ∈ exprCode e, v ≤ (exprCode e).length + q + 8 := by
  let xs := e.variables.eraseDups
  have h₁ := variables_length e
  have dedup (l acc : List ℕ) : (List.eraseDupsBy.loop (· == ·) l acc).length ≤ l.length + acc.length := by
    induction l generalizing acc with
    | nil => simp [List.eraseDupsBy.loop]
    | cons a l ih =>
      simp only [List.eraseDupsBy.loop,List.length_cons]
      split
      · have := ih acc; omega
      · have := ih (a::acc); simp only [List.length_cons] at this; omega
  have h₂ : xs.length ≤ e.variables.length := by simpa [xs,List.eraseDups,List.eraseDupsBy] using dedup e.variables []
  have h₃ := (input_size_bounds e).1
  have bound : ∀ v ∈ exprCode e, v ≤ (exprCode e).length+q+8 := by
    intro v hv
    have := encoded_values e xs v hv
    omega
  exact bound

/-- Compiling the functional normalizer gives one quartic-time transducer for the alphabet. -/
theorem emit_from_polynomial_compiler (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), ∀ e : Expr q,
      ∃ t, Lax808846.Ram.RunsTo (wordBits a ((exprCode e).length + q + 8)) p
        (exprCode e) (normalize e).code t ∧ t ≤ c * e.size^4 := by
  obtain ⟨p,a,c,compile⟩ := WordRAM.Functional.compile_polynomial_transducer
    normalTable 79 fMain 120000 4 normal_end (by decide) (by decide)
  refine ⟨p,a,c*81,?_⟩
  intro e
  let x := exprCode e
  let y := (normalize e).code
  let K := 120000*(x.length+1)^4
  let B := (x.foldr max 0+K+2)^2+1
  obtain ⟨hmin,hmax⟩ := input_size_bounds e
  have hm := expr_size_pos e
  have hx : x≠[] := by
    intro h
    change e.size ≤ x.length at hmin
    rw [h] at hmin
    simp at hmin
    omega
  have hK : 101000*(e.size+1)^4 ≤ K := by
    have le : e.size+1 ≤ x.length+1 := Nat.succ_le_succ hmin
    have := Nat.pow_le_pow_left le 4
    dsimp [K]; omega
  have h1 : 1 ≤ (e.size+1)^4 := Nat.one_le_pow _ _ (by omega)
  have hm2 : e.size^2 ≤ (e.size+1)^4 := calc
    _ ≤ (e.size+1)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hkB : K < B := by
    let v := x.foldr max 0+K+2
    have hv : 1 ≤ v := by dsimp [v]; omega
    have hh : v ≤ v^2 := by simpa using Nat.pow_le_pow_right hv (show 1 ≤ 2 by decide)
    have hvK : K ≤ v := by dsimp [v]; omega
    change K < v^2+1
    omega
  have functional := (main_runs (B := B) e (by omega)).mono hK
  have hy : y.length ≤ K := by
    have := normalize_output_length e
    have := Nat.pow_le_pow_left (show e.size ≤ e.size+1 by omega) 4
    dsimp [y]; omega
  have allInputs := input_entries_le e
  obtain ⟨t,rt,ht⟩ := compile x y (x.length+q+8) hx (by omega) allInputs hy functional
  refine ⟨t,rt,?_⟩
  have hlen : x.length+1 ≤ 3*e.size := by dsimp [x]; omega
  have hh := Nat.pow_le_pow_left hlen 4
  rw [show (3*e.size)^4=81*e.size^4 by ring] at hh
  calc
    t ≤ c*(x.length+1)^4 := ht
    _ ≤ c*(81*e.size^4) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

end BackreferenceMatching.Functional
end

theorem solution (q : ℕ) :
    ∃ (p : BackreferenceMatching.Program) (a c : ℕ), ∀ e : BackreferenceMatching.Expr q,
      BackreferenceMatching.BoundedUse 1 e →
      ∃ t, Lax808846.Ram.RunsTo (BackreferenceMatching.wordBits a ((BackreferenceMatching.exprCode e).length + q + 8)) p
        (BackreferenceMatching.exprCode e) (BackreferenceMatching.normalize e).code t ∧ t ≤ c*e.size^4 := by
  obtain ⟨p,a,c,emit⟩ := BackreferenceMatching.Functional.emit_from_polynomial_compiler q
  exact ⟨p,a,c,fun e _ => emit e⟩
