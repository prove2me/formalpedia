-- Prove2me | solution 1 for BackreferenceMatching.SubstringIndex.ContextQueries.Native.run_plan_native
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-02T06:50:57.767901+00:00
-- url     : https://prove2.me/submissions/8247270f-1fa4-4892-9105-f95b3b0d503b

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
end BackreferenceMatching
end

-- BackreferenceMatching.RangeProduct
section
namespace BackreferenceMatching.RangeProduct
def midpoint (k i : ℕ) := (i/2^(k+1))*2^(k+1)+2^k
private theorem xor_div (i j k : ℕ) : (i^^^j)/2^k=(i/2^k)^^^(j/2^k) := by
  simpa only [Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_xor_distrib (a := i) (b := j) (i := k))
/-- The most significant differing bit selects the one dyadic block whose
left and right halves contain the two query endpoints. -/
theorem separating_midpoint {i j : ℕ} (lt : i < j) :
    let k := (i^^^j).log2
    i < midpoint k i ∧ midpoint k i ≤ j ∧ midpoint k i=midpoint k j := by
  intro k
  let d := 2^k
  let block := 2^(k+1)
  have hb : block=d*2 := pow_succ .. 
  have dp : 0 < d := by dsimp [d]; positivity
  have distinct : i^^^j≠0 := fun e => lt.ne (xor_eq_zero_iff.mp e)
  have above : (i^^^j)/block=0 := Nat.div_eq_of_lt Nat.lt_log2_self
  have below : 0 < (i^^^j)/d := Nat.div_pos (Nat.log2_self_le distinct) dp
  have same : i/block=j/block := xor_eq_zero_iff.mp ((xor_div i j (k+1)).symm.trans above)
  have diff : i/d≠j/d := by
    intro eq
    change 0 < (i^^^j)/2^k at below
    rw [xor_div,show i/2^k=j/2^k from eq] at below
    simp at below
  let b := i/block
  have qi : i/d/2=b := by rw [Nat.div_div_eq_div_mul,←hb]
  have qj : j/d/2=b := by rw [Nat.div_div_eq_div_mul,←hb,←same]
  have order := Nat.div_le_div_right (c := d) lt.le
  have low : i/d < 2*b+1 := by omega
  have high : 2*b+1 ≤ j/d := by omega
  have center : midpoint k i=(2*b+1)*d := by
    change b*block+d=_
    rw [hb]; ring
  refine ⟨?_,?_,?_⟩
  · rw [center]; exact (Nat.div_lt_iff_lt_mul dp).mp low
  · rw [center]; exact (Nat.le_div_iff_mul_le dp).mp high
  · unfold midpoint; change i/block*block+d=j/block*block+d; rw [same]
variable {M : Type} [Monoid M]
theorem product_add (xs : List M) (i m n : ℕ) :
    product xs i (m+n)=product xs i m*product xs (i+m) n := by
  simp [product,List.take_add,List.drop_drop,Nat.add_comm i m]
def leftValue (xs : List M) (k i : ℕ) := product xs i (midpoint k i-i)
def rightValue (xs : List M) (k j : ℕ) := product xs (midpoint k j) (j+1-midpoint k j)
/-- A static interval aggregate is the ordered product of two precomputed
entries. Neither commutativity nor an inverse is required. -/
theorem query (xs : List M) {i j : ℕ} (strict : i < j) :
    let k := (i^^^j).log2
    product xs i (j+1-i)=leftValue xs k i*rightValue xs k j := by
  intro k
  obtain ⟨low,high,same⟩ := separating_midpoint strict
  change i < midpoint k i at low
  change midpoint k i ≤ j at high
  change midpoint k i=midpoint k j at same
  unfold leftValue rightValue
  rw [←same,show j+1-i=(midpoint k i-i)+(j+1-midpoint k i) by omega,product_add]
  rw [show i+(midpoint k i-i)=midpoint k i by omega]
theorem singleton (xs : List M) (i : ℕ) (inside : i < xs.length) :
    product xs i 1=xs[i] := by
  simp [product,List.take_one,List.getElem?_eq_getElem inside]
end BackreferenceMatching.RangeProduct
end

-- BackreferenceMatching.PatternContinuationProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
theorem selected_front (r : Reg q) (a : Fin q) : selected r true a.val=front r a := by
  induction r with
  | zero | epsilon => rfl
  | plus x y left right | star x left => simp_all [selected,front]
  | char ch => by_cases eq : ch=a <;> simp [selected,front,eq,Fin.val_inj]
  | comp x y lh rh => cases h : x.matchEpsilon <;> simp [selected,front,lh,rh,h]
end BackreferenceMatching.Functional
end

-- BackreferenceMatching.PatternTablesProgram
section
namespace BackreferenceMatching.Functional
open Lax689794Proofs.Fun ToVal
variable {q : ℕ}
theorem letter_rows_length (xs : List (Reg q)) (a : ℕ) : (letterRows xs a).length=xs.length*xs.length := by
  simp [letterRows,List.length_flatMap,Function.comp_def,rowBits]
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
theorem table_header (r : Reg q) : (patternWords r)[0]?=some (positions r).length := rfl
theorem table_nullable (r : Reg q) (i : Position r) : (patternWords r)[1+i.val]?=some (continuation r i).matchEpsilon.toNat := by
  rw [Nat.add_comm]
  simp only [patternWords,List.getElem?_cons_succ]
  rw [List.getElem?_append_left (show i.val < (finals (positions r)).length by simpa [finals] using i.isLt)]
  simp [finals,List.getElem?_eq_getElem i.isLt,continuation]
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

-- BackreferenceMatching.WordRAM.Imp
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
end Lax808846Proofs.Imp
end

-- BackreferenceMatching.WordRAM.Bounds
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
end Lax808846Proofs.Imp
end

-- BackreferenceMatching.WordRAM.Reasoning
section
namespace Lax808846Proofs.Reasoning
open Lax808846Proofs.Imp Lax808846Proofs.Compile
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
@[simp] theorem evalB_lit_iff {B n v : ℕ} {σ : Env} :
    (Expr.lit n).evalB B σ = some v ↔ v = n ∧ n < B := by
  rw [Expr.evalB, fit_eq_some]
@[simp] theorem evalB_var_iff {B : ℕ} {x : String} {σ : Env} {v : ℕ} :
    (Expr.var x).evalB B σ = some v ↔ v = σ.vars x ∧ σ.vars x < B := by
  rw [Expr.evalB, fit_eq_some]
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
end Lax808846Proofs.Reasoning
end

-- BackreferenceMatching.WordRAM.Frame
section
namespace Lax808846Proofs.Imp
end Lax808846Proofs.Imp
namespace Lax808846Proofs.Reasoning
open Lax808846Proofs.Imp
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
def anyThrough {n : ℕ} (f : Fin n → Bool) (k : ℕ) : Bool :=
  decide (∃ i : Fin n, i.val < k ∧ f i=true)
theorem any_succ {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    anyThrough f (i.val+1)=(anyThrough f i.val || f i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyThrough,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨j,lt,val⟩
    by_cases eq : j=i
    · exact Or.inr (eq ▸ val)
    · have ne : j.val≠i.val := fun h => eq (Fin.ext h)
      exact Or.inl ⟨j,by omega,val⟩
  · rintro (⟨j,lt,val⟩|val)
    · exact ⟨j,by omega,val⟩
    · exact ⟨i,by omega,val⟩
theorem any_done {n : ℕ} (f : Fin n → Bool) : anyThrough f n=(List.finRange n).any f := by
  apply Bool.eq_iff_iff.mpr; simp [anyThrough,List.any_eq_true,Fin.isLt]
theorem bool_word (b : Bool) {B : ℕ} (one : 1 < B) : b.toNat < B := by cases b <;> simp <;> omega
theorem or_word (a b : Bool) : Bop.or.apply a.toNat b.toNat=(a || b).toNat := by cases a <;> cases b <;> rfl
theorem and_word (a b : Bool) : Bop.and.apply a.toNat b.toNat=(a && b).toNat := by cases a <;> cases b <;> rfl
structure ReductionFrame (s t : Env) : Prop where
  vars : ∀ x, x≠"accepted" → x≠"testIndex" → t.vars x=s.vars x
  arrs : ∀ x, t.arrs x=s.arrs x
theorem ReductionFrame.set {s t : Env} (h : ReductionFrame s t) (x : String) (hx : x="accepted" ∨ x="testIndex") (v : ℕ) :
    ReductionFrame s (t.setVar x v) :=
  ⟨fun k a b => by rcases hx with rfl|rfl <;> simpa [Env.setVar,a,b] using h.vars k a b,h.arrs⟩
/-- Evaluate a finite disjunction by reading one bounded expression per
index. The cost includes initialization, guard tests and the full body. -/
theorem any_native {B n : ℕ} (s : Env) (limit : String) (e : Lax808846Proofs.Imp.Expr) (f : Fin n → Bool)
    (len : s.vars limit=n) (la : limit≠"accepted") (li : limit≠"testIndex") (nf : n < B) (one : 1 < B)
    (get : ∀ (i : Fin n) (u : Env), u.vars "testIndex"=i.val → ReductionFrame s u → e.evalB B u=some (f i).toNat) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (anyCode limit e) s t ((e.size+11)*n+8) ∧ t.vars "accepted"=((List.finRange n).any f).toNat := by
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "accepted") (evalB_lit (σ := s) (show 0 < B by omega))
  let a := s.setVar "accepted" 0
  let I k (t : Env) := t.vars "testIndex"=k ∧ t.vars limit=n ∧ t.vars "accepted"=(anyThrough f k).toNat ∧ ReductionFrame s t
  have start : ReductionFrame s s := ⟨fun _ _ _ => rfl,fun _ => rfl⟩
  have init : I 0 (a.setVar "testIndex" 0) := ⟨by simp,by simpa [a,Env.setVar,li,la] using len,
    by simp [a,anyThrough],(start.set _ (Or.inl rfl) 0).set _ (Or.inr rfl) 0⟩
  have item k (lt : k < n) t (h : I k t) :
      ∃ v, Lax808846Proofs.Reasoning.Run B (anyBody e) t v (e.size+3) ∧ t.vars "testIndex"=k ∧ I (k+1) (v.setVar "testIndex" (k+1)) := by
    let i : Fin n := ⟨k,lt⟩
    obtain ⟨idx,size,val,frame⟩ := h
    have read := get i t idx frame
    have op := evalB_bin (op := .or) (read_scalar val (bool_word _ one)) read (by rw [or_word]; exact bool_word _ one)
    rw [or_word] at op
    have put := Lax808846Proofs.Reasoning.Run.assign (x := "accepted") op
    have eq := any_succ f i
    change anyThrough f (k+1)=(anyThrough f k || f i) at eq
    exact ⟨_,put.mono (by simp [Lax808846Proofs.Imp.Expr.size]; omega),idx,by simp,by simpa [Env.setVar,li,la] using size,
      by simp [eq],(frame.set _ (Or.inl rfl) _).set _ (Or.inr rfl) _⟩
  have go k (lt : k < n) t (h : I k t) :
      ∃ v, Lax808846Proofs.Reasoning.Run B (anyBody e) t v (e.size+3) ∧ v.vars "testIndex"=k ∧ I (k+1) (v.setVar "testIndex" (k+1)) := by
    obtain ⟨v,run,idx,next⟩ := item k lt t h
    exact ⟨v,run,(run.frame_var _ (by change "testIndex"∉["accepted"]; decide)).trans idx,next⟩
  obtain ⟨t,loop,last⟩ := for_range "testIndex" limit (anyBody e) I nf (fun _ _ h => ⟨h.1,h.2.1⟩) go a init
  exact ⟨t,(zero.seq loop).mono (by change 2+((e.size+3+8)*n+6) ≤ _; ring_nf; omega),by rw [last.2.2.1,any_done]⟩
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

-- BackreferenceMatching.RadixScatter
section
namespace BackreferenceMatching.SubstringIndex
/-- Number of records whose bucket precedes b, and number of earlier
records already written into bucket b at scan position k. -/
def bucketBase {n : ℕ} (key : Fin n → ℕ) (b : ℕ) := (Finset.univ.filter (fun i => key i < b)).card
def bucketUsed {n : ℕ} (key : Fin n → ℕ) (b k : ℕ) :=
  (Finset.univ.filter (fun i => key i=b ∧ i.val < k)).card
def destination {n : ℕ} (key : Fin n → ℕ) (i : Fin n) := bucketBase key (key i)+bucketUsed key (key i) i.val
def tieKey {n : ℕ} (key : Fin n → ℕ) (i : Fin n) := key i*(n+1)+i.val
theorem destination_count {n : ℕ} (key : Fin n → ℕ) (i : Fin n) :
    destination key i+1=ordinal (tieKey key) i := by
  let A := Finset.univ.filter (fun j => key j < key i)
  let B := Finset.univ.filter (fun j => key j=key i ∧ j.val < i.val)
  have union : Finset.univ.filter (fun j => tieKey key j < tieKey key i)=A∪B := by
    apply Finset.ext
    intro j
    have cmp := packed_lt (n+1) (key j) j.val (key i) i.val (by have := j.isLt; omega) (by have := i.isLt; omega)
    constructor
    · intro good
      rcases cmp.mp (Finset.mem_filter.mp good).2 with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · intro good
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,cmp.mpr ?_⟩
      rcases Finset.mem_union.mp good with h|h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr (Finset.mem_filter.mp h).2
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    have l := (Finset.mem_filter.mp ha).2
    have e := (Finset.mem_filter.mp hb).2.1
    exact (ne_of_lt l) e
  unfold ordinal
  rw [union,Finset.card_union_of_disjoint disj]
  rfl
theorem destination_lt {n : ℕ} (key : Fin n → ℕ) (i j : Fin n) :
    destination key i < destination key j ↔ key i < key j ∨ (key i=key j ∧ i.val < j.val) := by
  rw [←Nat.succ_lt_succ_iff]
  change destination key i+1 < destination key j+1 ↔ _
  rw [destination_count,destination_count,ordinal_lt]
  exact packed_lt (n+1) (key i) i.val (key j) j.val (by have := i.isLt; omega) (by have := j.isLt; omega)
theorem destination_bound {n : ℕ} (key : Fin n → ℕ) (i : Fin n) : destination key i < n := by
  have h := ordinal_bound (tieKey key) i
  rw [←destination_count] at h
  omega
def scatterIndex {n : ℕ} (key : Fin n → ℕ) (i : Fin n) : Fin n := ⟨destination key i,destination_bound key i⟩
theorem scatter_bijective {n : ℕ} (key : Fin n → ℕ) : Function.Bijective (scatterIndex key) := by
  apply Finite.injective_iff_bijective.mp
  intro i j eq
  have same := congrArg Fin.val eq
  change destination key i=destination key j at same
  have neither (a b : Fin n) (h : destination key a=destination key b) :
      ¬(key a < key b ∨ (key a=key b ∧ a.val < b.val)) := fun bad => (ne_of_lt ((destination_lt key a b).mpr bad)) h
  have a := neither i j same
  have b := neither j i same.symm
  apply Fin.ext
  omega
theorem bucket_zero {n : ℕ} (key : Fin n → ℕ) (b : ℕ) : bucketUsed key b 0=0 := by simp [bucketUsed]
theorem bucket_step {n : ℕ} (key : Fin n → ℕ) (b : ℕ) (i : Fin n) :
    bucketUsed key b (i.val+1)=bucketUsed key b i.val+(if key i=b then 1 else 0) := by
  let old := Finset.univ.filter (fun j => key j=b ∧ j.val < i.val)
  let new := Finset.univ.filter (fun j => key j=b ∧ j.val < i.val+1)
  change new.card=old.card+_
  by_cases hit : key i=b
  · have eq : new=insert i old := by
      ext j; simp only [new,old,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨k,lt⟩
        by_cases e : j=i
        · exact Or.inl e
        · exact Or.inr ⟨k,by have dif : j.val≠i.val := fun x => e (Fin.ext x); omega⟩
      · rintro (rfl|⟨k,h⟩)
        · exact ⟨hit,by omega⟩
        · exact ⟨k,by omega⟩
    simp [eq,old,hit]
  · have eq : new=old := by
      ext j; simp only [new,old,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨k,h⟩
        have ne : j.val≠i.val := fun e => hit ((Fin.ext e : j=i) ▸ k)
        exact ⟨k,by omega⟩
      · rintro ⟨k,h⟩; exact ⟨k,by omega⟩
    simp [eq,hit]
theorem bucket_prefix {n : ℕ} (key : Fin n → ℕ) (b : ℕ) :
    bucketBase key (b+1)=bucketBase key b+bucketUsed key b n := by
  let A := Finset.univ.filter (fun i => key i < b)
  let B := Finset.univ.filter (fun i => key i=b ∧ i.val < n)
  have eq : Finset.univ.filter (fun i => key i < b+1)=A∪B := by
    ext i; simp only [A,B,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and,i.isLt,and_true]; omega
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j a b
    exact (ne_of_lt (Finset.mem_filter.mp a).2) (Finset.mem_filter.mp b).2.1
  unfold bucketBase; rw [eq,Finset.card_union_of_disjoint disj]; rfl
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RadixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem Window.map {s : Env} {key : String} {n : ℕ} {f g : Fin n → ℕ}
    (h : Window s key n f) (eq : ∀ i, f i=g i) : Window s key n g := ⟨h.size,fun i => (h.get i).trans (congrArg some (eq i))⟩
theorem Window.write {s : Env} {key : String} {n : ℕ} {ws : Fin n → ℕ}
    (h : Window s key n ws) (i : Fin n) (v : ℕ) :
    Window (s.setArr key i.val v) key n (Function.update ws i v) := by
  constructor
  · simpa [Env.setArr] using h.size
  · intro j
    have valid := j.isLt.trans_le h.size
    by_cases inj : j=i
    · subst j; simp [Env.setArr,List.getElem?_set,valid]
    · have ne : i.val≠j.val := fun eq => inj (Fin.ext eq.symm)
      simpa [Env.setArr,List.getElem?_set,ne,Ne.symm ne,inj] using h.get j
theorem Window.other {s : Env} {a b : String} {n : ℕ} {ws : Fin n → ℕ} (h : Window s a n ws)
    (i v : ℕ) (ne : a≠b) : Window (s.setArr b i v) a n ws := by
  exact ⟨by simpa [Env.setArr,ne] using h.size,fun j => by simpa [Env.setArr,ne] using h.get j⟩
theorem Window.setVar {s : Env} {a : String} {n : ℕ} {ws : Fin n → ℕ} (h : Window s a n ws)
    (k : String) (v : ℕ) : Window (s.setVar k v) a n ws := ⟨h.size,h.get⟩
theorem used_bound {n : ℕ} (key : Fin n → ℕ) (b i : ℕ) : bucketUsed key b i ≤ n := by
  simpa [bucketUsed] using Finset.card_le_card (Finset.filter_subset (fun j : Fin n => key j=b ∧ j.val < i) Finset.univ)
theorem count_native {B n u : ℕ} (key : Fin n → ℕ) (fit : ∀ i, key i < u) (nf : n < B) (uf : u < B)
    (s : Env) (len : s.vars "length"=n) (data : Window s "tag" n key) (empty : Window s "hist" u (fun _ => 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B countCode s t (16*n+6) ∧
      Window t "hist" u (fun a => bucketUsed key a.val n) := by
  let I (k : ℕ) (z : Env) := z.vars "index"=k ∧ z.vars "length"=n ∧ Window z "tag" n key ∧
    Window z "hist" u (fun a => bucketUsed key a.val k)
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,data.setVar ..,
    (empty.setVar "index" 0).map (fun x => (bucket_zero key x.val).symm)⟩
  have step (k : ℕ) (hk : k < n) (a : Env) (inv : I k a) :
      ∃ z, Lax808846Proofs.Reasoning.Run B countBody a z 8 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,hk⟩
    let b : Fin u := ⟨key i,fit i⟩
    let old := bucketUsed key b.val k
    have now : bucketUsed key b.val (k+1)=old+1 := by simpa [b,old,i] using bucket_step key (key i) i
    have maxVal := used_bound key b.val (k+1)
    have small : old+1 < B := by omega
    have idx := read_scalar inv.1 (hk.trans nf)
    have tag := evalB_get idx (inv.2.2.1.get i) ((fit i).trans uf)
    have hist := evalB_get tag (inv.2.2.2.get b) (show old < B by omega)
    have inc := evalB_bin (op := .add) hist (evalB_lit (by omega : 1 < B)) small
    have run := Lax808846Proofs.Reasoning.Run.store (a := "hist") tag inc (b.isLt.trans_le inv.2.2.2.size)
    let z := a.setArr "hist" b.val (old+1)
    have cells := inv.2.2.2.write b (old+1)
    have equal (j : Fin u) : Function.update (fun a : Fin u => bucketUsed key a.val k) b (old+1) j=bucketUsed key j.val (k+1) := by
      rw [bucket_step key j.val i]
      by_cases same : j=b
      · subst j; simp [b,old,i]
      · have dif : key i≠j.val := fun eq => same (Fin.ext eq.symm)
        simp [same,dif,i]
    exact ⟨z,run,inv.1,by simp [I,z,inv.2.1]; exact ⟨(inv.2.2.1.other b.val (old+1) (by decide)).setVar ..,(cells.map equal).setVar ..⟩⟩
  obtain ⟨t,run,final⟩ := for_range "index" "length" countBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) step s init
  exact ⟨t,run,final.2.2.2⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixOffsets
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem base_bound {n : ℕ} (key : Fin n → ℕ) (b : ℕ) : bucketBase key b ≤ n := by
  simpa [bucketBase] using Finset.card_le_card (Finset.filter_subset (fun i : Fin n => key i < b) Finset.univ)
theorem offsets_native {B n u : ℕ} (key : Fin n → ℕ) (nf : n < B) (uf : u < B)
    (s : Env) (lim : s.vars "radix"=u) (data : Window s "hist" u (fun j => bucketUsed key j.val n)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B offsetsCode s t (18*u+8) ∧
      Window t "hist" u (fun j => bucketBase key j.val) := by
  let values (k : ℕ) (j : Fin u) := if j.val < k then bucketBase key j.val else bucketUsed key j.val n
  let I (k : ℕ) (v : Env) := v.vars "index"=k ∧ v.vars "radix"=u ∧ v.vars "sum"=bucketBase key k ∧
    Window v "hist" u (values k)
  let a := s.setVar "sum" 0
  have start : I 0 (a.setVar "index" 0) := ⟨by simp,by simpa [a] using lim,by simp [a,bucketBase],
    ((data.setVar "sum" 0).setVar "index" 0).map (fun j => by simp [values])⟩
  have item (k : ℕ) (hk : k < u) (v : Env) (inv : I k v) :
      ∃ z, Lax808846Proofs.Reasoning.Run B offsetsBody v z 10 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let j : Fin u := ⟨k,hk⟩
    let old := bucketUsed key k n
    let off := bucketBase key k
    let t := v.setVar "saved" old
    let y := t.setArr "hist" k off
    let z := y.setVar "sum" (off+old)
    have eq : values k j=old := by simp [values,j,old]
    have plus : off+old=bucketBase key (k+1) := (bucket_prefix key k).symm
    have p := read_scalar inv.1 (hk.trans uf)
    have cell := (inv.2.2.2.get j).trans (congrArg some eq)
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "saved") (evalB_get p cell ((used_bound key k n).trans_lt nf))
    have it : t.vars "index"=k := by simpa [t] using inv.1
    have total : t.vars "sum"=off := by simpa [t] using inv.2.2.1
    have offFit := (base_bound key k).trans_lt nf
    have write := Lax808846Proofs.Reasoning.Run.store (a := "hist") (read_scalar it (hk.trans uf)) (read_scalar total offFit)
      (hk.trans_le inv.2.2.2.size)
    have finish := Lax808846Proofs.Reasoning.Run.assign (x := "sum") (evalB_bin (op := .add)
      (read_scalar (show y.vars "sum"=off from total) offFit)
      (read_scalar (show y.vars "saved"=old by simp [y,t]) ((used_bound key k n).trans_lt nf))
      (show off+old < B by rw [plus]; exact (base_bound key (k+1)).trans_lt nf))
    have cells := ((inv.2.2.2.setVar "saved" old).write j off).setVar "sum" (off+old)
    have same (r : Fin u) : Function.update (values k) j off r=values (k+1) r := by
      by_cases eq : r=j
      · subst r; simp [values,j,off]
      · have diff : r.val≠k := fun h => eq (Fin.ext h)
        have test : r.val < k+1 ↔ r.val < k := by omega
        simp [eq,values,test]
    refine ⟨z,first.seq (write.seq finish),by simpa [z,y,t] using inv.1,by simp,?_,by simpa [z] using plus,?_⟩
    · simpa [z,y,t] using inv.2.1
    · exact (cells.map same).setVar ..
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "sum") (evalB_lit (σ := s) (by omega : 0 < B))
  obtain ⟨t,run,last⟩ := for_range "index" "radix" offsetsBody I uf (fun _ _ h => ⟨h.1,h.2.1⟩) item a start
  refine ⟨t,(set.seq run).mono (by change 2+((10+8)*u+6) ≤ 18*u+8; omega),last.2.2.2.map ?_⟩
  intro j; simp [values,j.isLt]
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPlacement
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem Window.copy {s t : Env} {k : String} {n : ℕ} {f : Fin n → ℕ} (w : Window s k n f)
    (same : t.arrs k=s.arrs k) : Window t k n f := ⟨by simpa only [same] using w.size,fun i => by rw [same]; exact w.get i⟩
theorem place_native {B n u : ℕ} (key payload : Fin n → ℕ) (keys : ∀ i, key i < u) (values : ∀ i, payload i < B)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n)
    (tags : Window s "tag" n key) (data : Window s "payload" n payload) (space : n ≤ (s.arrs "sorted").length)
    (offset : Window s "hist" u (fun j => bucketBase key j.val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B placeCode s t (23*n+6) ∧
      ∀ i : Fin n, (t.arrs "sorted")[destination key i]?=some (payload i) := by
  let positions (k : ℕ) (j : Fin u) := bucketBase key j.val+bucketUsed key j.val k
  let I (k : ℕ) (v : Env) := v.vars "index"=k ∧ v.vars "length"=n ∧
    Window v "tag" n key ∧ Window v "payload" n payload ∧ Window v "hist" u (positions k) ∧
    n ≤ (v.arrs "sorted").length ∧ ∀ i : Fin n, i.val < k → (v.arrs "sorted")[destination key i]?=some (payload i)
  have initial : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,tags.setVar ..,data.setVar ..,
    (offset.setVar "index" 0).map (fun i => by simp [positions,bucket_zero]),space,fun _ h => by omega⟩
  have item (k : ℕ) (hk : k < n) (v : Env) (inv : I k v) :
      ∃ z, Lax808846Proofs.Reasoning.Run B placeBody v z 15 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,hk⟩
    let b : Fin u := ⟨key i,keys i⟩
    let pos := destination key i
    let a := v.setVar "bucket" b.val
    let c := a.setVar "cursor" pos
    let d := c.setArr "sorted" pos (payload i)
    let z := d.setArr "hist" b.val (pos+1)
    have pf : pos < n := destination_bound key i
    have kf : b.val < B := b.isLt.trans uf
    have rd := read_scalar inv.1 (hk.trans nf)
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "bucket") (evalB_get rd (inv.2.2.1.get i) kf)
    have akey : a.vars "bucket"=b.val := by simp [a]
    have bval : (a.arrs "hist")[b.val]?=some pos := inv.2.2.2.2.1.get b
    have fetch := Lax808846Proofs.Reasoning.Run.assign (x := "cursor") (evalB_get (read_scalar akey kf) bval (pf.trans nf))
    have pc : c.vars "cursor"=pos := by simp [c]
    have ic : c.vars "index"=k := by simpa [c,a] using inv.1
    have fromTape : (c.arrs "payload")[k]?=some (payload i) := inv.2.2.2.1.get i
    have write := Lax808846Proofs.Reasoning.Run.store (a := "sorted") (read_scalar pc (pf.trans nf))
      (evalB_get (read_scalar ic (hk.trans nf)) fromTape (values i)) (pf.trans_le inv.2.2.2.2.2.1)
    have keyd : d.vars "bucket"=b.val := by simp [d,c,a]
    have add := evalB_bin (op := .add) (read_scalar (show d.vars "cursor"=pos from pc) (pf.trans nf))
      (evalB_lit (by omega : 1 < B)) (show pos+1 < B by omega)
    have inc := Lax808846Proofs.Reasoning.Run.store (a := "hist") (read_scalar keyd kf) add
      (b.isLt.trans_le (show u ≤ (d.arrs "hist").length by simpa [d,c,a] using inv.2.2.2.2.1.size))
    have arrays : Window d "hist" u (positions k) := inv.2.2.2.2.1.copy (by simp [d,c,a])
    have newer (j : Fin u) : Function.update (positions k) b (pos+1) j=positions (k+1) j := by
      unfold positions; rw [bucket_step key j.val i]
      by_cases eq : j=b
      · subst j; simp [b,pos,destination,Nat.add_assoc]
      · have ne : key i≠j.val := fun h => eq (Fin.ext h.symm)
        simp [eq,ne,i]
    have sorted : z.arrs "sorted"=(v.arrs "sorted").set pos (payload i) := by simp [z,d,c,a,Env.setArr]
    have fresh (j : Fin n) (small : j.val < k+1) : (z.arrs "sorted")[destination key j]?=some (payload j) := by
      rw [sorted]
      by_cases eq : i=j
      · subst j
        have valid : pos < (v.arrs "sorted").length := pf.trans_le inv.2.2.2.2.2.1
        exact List.getElem?_set_self valid
      · have neq : pos≠destination key j := fun e => eq ((scatter_bijective key).1 (Fin.ext e))
        have lt : j.val < k := by have ne : j.val≠k := fun e => eq (Fin.ext e.symm); omega
        rw [List.getElem?_set_ne neq]; exact inv.2.2.2.2.2.2 j lt
    refine ⟨z,first.seq (fetch.seq (write.seq inc)),by simpa [z,d,c,a] using inv.1,by simp,?_,?_,?_,?_,?_,fresh⟩
    · simpa [z,d,c,a] using inv.2.1
    · exact inv.2.2.1.copy (by simp [z,d,c,a])
    · exact inv.2.2.2.1.copy (by simp [z,d,c,a])
    · exact ((arrays.write b (pos+1)).map newer).setVar ..
    · simpa [sorted] using inv.2.2.2.2.2.1
  obtain ⟨t,run,final⟩ := for_range "index" "length" placeBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item s initial
  exact ⟨t,run,fun i => final.2.2.2.2.2.2 i i.isLt⟩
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

-- BackreferenceMatching.MatrixCellMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure Square {n : ℕ} (s : Env) (bank : String) (base : ℕ) (A : BitMatrix n) : Prop where
  cell : ∀ i j : Fin n, (s.arrs bank)[base+i.val*n+j.val]?=some (A.bit i j).toNat
theorem Square.copy {n off : ℕ} {s t : Env} {a b : String} {A : BitMatrix n} (sq : Square s a off A)
    (eq : t.arrs b=s.arrs a) : Square t b off A := ⟨fun i j => by rw [eq]; exact sq.cell i j⟩
theorem pair_bound {n : ℕ} (i j : Fin n) : i.val*n+j.val < n*n := by
  calc
    _ < i.val*n+n := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*n := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
theorem get_bit {B n off : ℕ} (s : Env) (arr base row col : String) (A : BitMatrix n) (i j : Fin n)
    (sq : Square s arr off A) (atBase : s.vars base=off) (size : s.vars "dim"=n)
    (r : s.vars row=i.val) (c : s.vars col=j.val) (fit : off+n*n < B) (nf : n < B) (one : 1 < B) :
    (getBit arr base row col).evalB B s=some (A.bit i j).toNat := by
  have small := pair_bound i j
  have mult := evalB_bin (op := .mul) (read_scalar r (i.isLt.trans nf)) (read_scalar size nf) (show i.val*n < B by omega)
  have add := evalB_bin (op := .add) (read_scalar atBase (show off < B by omega)) mult (show off+i.val*n < B by omega)
  have pos := evalB_bin (op := .add) add (read_scalar c (j.isLt.trans nf)) (show off+i.val*n+j.val < B by omega)
  exact evalB_get pos (sq.cell i j) (bool_word _ one)
theorem product_cell_native {n B l r : ℕ} (s : Env) (a b : String) (A D : BitMatrix n) (i j : Fin n)
    (left : s.vars "leftBase"=l) (right : s.vars "rightBase"=r) (size : s.vars "dim"=n)
    (row : s.vars "matrixI"=i.val) (col : s.vars "matrixJ"=j.val) (xs : Square s a l A) (ys : Square s b r D)
    (lf : l+n*n < B) (rf : r+n*n < B) (nf : n < B) (one : 1 < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (productCell a b) s t (28*n+8) ∧
      t.vars "accepted"=((A*D).bit i j).toNat := by
  let f := fun k : Fin n => A.bit i k && D.bit k j
  obtain ⟨t,run,result⟩ := any_native s "dim" (productBit a b) f size (by decide) (by decide) nf one (fun k u key frame => by
    have dim := (frame.vars "dim" (by decide) (by decide)).trans size
    have x := get_bit u a "leftBase" "matrixI" "testIndex" A i k (xs.copy (frame.arrs a))
      ((frame.vars _ (by decide) (by decide)).trans left) dim ((frame.vars _ (by decide) (by decide)).trans row) key lf nf one
    have y := get_bit u b "rightBase" "testIndex" "matrixJ" D k j (ys.copy (frame.arrs b))
      ((frame.vars _ (by decide) (by decide)).trans right) dim key ((frame.vars _ (by decide) (by decide)).trans col) rf nf one
    have bit := evalB_bin (op := .and) x y (by rw [and_word]; exact bool_word _ one)
    simpa only [and_word,productBit,f] using bit)
  exact ⟨t,run,by simpa only [HMul.hMul,Mul.mul,BitMatrix.multiply,BitMatrix.bit_ofFn] using result⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.MatrixProductMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem decode_pair {k n : ℕ} (hk : k < n*n) :
    k/n < n ∧ k%n < n ∧ k/n*n+k%n=k := by
  have pos : 0 < n := by cases n <;> simp_all
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr hk,Nat.mod_lt k pos,Nat.div_add_mod' ..⟩
private theorem coords_native {B k n : ℕ} (s : Env) (loc : s.vars "cellIndex"=k) (sz : s.vars "dim"=n)
    (lim : k < n*n) (kf : n*n < B) (nf : n < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B matrixCoords s t 10 ∧ t.vars "matrixI"=k/n ∧ t.vars "matrixJ"=k%n := by
  obtain ⟨row,_,exactK⟩ := decode_pair lim
  have divide := Lax808846Proofs.Reasoning.Run.assign (x := "matrixI")
    (evalB_bin (op := .div) (read_scalar loc (lim.trans kf)) (read_scalar sz nf) (show k/n < B by omega))
  let v := s.setVar "matrixI" (k/n)
  have mul := evalB_bin (op := .mul) (read_scalar (show v.vars "matrixI"=k/n by simp [v]) (row.trans nf))
    (read_scalar (show v.vars "dim"=n by simpa [v] using sz) nf) (show k/n*n < B by omega)
  have rem := Lax808846Proofs.Reasoning.Run.assign (x := "matrixJ") (evalB_bin (op := .sub)
    (read_scalar (show v.vars "cellIndex"=k by simpa [v] using loc) (lim.trans kf)) mul (show k-k/n*n < B by omega))
  exact ⟨_,divide.seq rem,by simp [v],by simp; omega⟩
structure ProductSpace {n : ℕ} (s : Env) (a b dst : String) (A D : BitMatrix n) (l r d : ℕ) : Prop where
  left : s.vars "leftBase"=l
  right : s.vars "rightBase"=r
  base : s.vars "outputBase"=d
  dim : s.vars "dim"=n
  slots : s.vars "cells"=n*n
  room : d+n*n ≤ (s.arrs dst).length
  xs : Square s a l A
  ys : Square s b r D
theorem ProductSpace.frame {n B K l r d : ℕ} {a b dst : String} {A D : BitMatrix n} {s t : Env} {c : Com}
    (p : ProductSpace s a b dst A D l r d) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (vars : ∀ x, x∈["leftBase","rightBase","outputBase","dim","cells"] → x∉c.wvars)
    (ar : a∉c.warrs) (br : b∉c.warrs) : ProductSpace t a b dst A D l r d :=
  ⟨(run.frame_var _ (vars _ (by decide))).trans p.left,(run.frame_var _ (vars _ (by decide))).trans p.right,
   (run.frame_var _ (vars _ (by decide))).trans p.base,(run.frame_var _ (vars _ (by decide))).trans p.dim,
   (run.frame_var _ (vars _ (by decide))).trans p.slots,by rw [array_length run]; exact p.room,
   p.xs.copy (run.frame_arr _ ar),p.ys.copy (run.frame_arr _ br)⟩
/-- Each iteration computes one Boolean dot product and stores one output
cell. Both sources can occupy the same bank. -/
theorem multiply_native {n B l r d : ℕ} (s : Env) (a b dst : String) (A D : BitMatrix n)
    (ax : a≠dst) (bx : b≠dst) (p : ProductSpace s a b dst A D l r d)
    (lf : l+n*n < B) (rf : r+n*n < B) (df : d+n*n < B) (nf : n < B) (one : 1 < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (multiplyCode a b dst) s t ((28*n+31)*(n*n)+6) ∧ Square t dst d (A*D) := by
  let I k (t : Env) := t.vars "cellIndex"=k ∧ ProductSpace t a b dst A D l r d ∧
    ∀ i j : Fin n, i.val*n+j.val < k → (t.arrs dst)[d+i.val*n+j.val]?=some ((A*D).bit i j).toNat
  have setvar (x : Env) (k : ℕ) (space : ProductSpace x a b dst A D l r d) :
      ProductSpace (x.setVar "cellIndex" k) a b dst A D l r d :=
    ⟨by simpa using space.left,by simpa using space.right,by simpa using space.base,by simpa using space.dim,
      by simpa using space.slots,space.room,space.xs.copy rfl,space.ys.copy rfl⟩
  have init : I 0 (s.setVar "cellIndex" 0) := ⟨by simp,setvar _ _ p,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  have item k (hk : k < n*n) u (inv : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B (multiplyBody a b dst) u t (28*n+23) ∧ t.vars "cellIndex"=k ∧ I (k+1) (t.setVar "cellIndex" (k+1)) := by
    obtain ⟨idx,mem,old⟩ := inv
    obtain ⟨ri,cj,exactK⟩ := decode_pair hk
    let i : Fin n := ⟨k/n,ri⟩
    let j : Fin n := ⟨k%n,cj⟩
    obtain ⟨v,coords,rv,cv⟩ := coords_native u idx mem.dim hk (by omega : n*n < B) nf
    have vmem := mem.frame coords (fun x hx => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide) (by change a∉([] : List String); simp) (by change b∉([] : List String); simp)
    obtain ⟨z,cell,out⟩ := product_cell_native v a b A D i j vmem.left vmem.right vmem.dim rv cv vmem.xs vmem.ys lf rf nf one
    have prep := coords.seq cell
    let dummy := Com.seq matrixCoords (productCell "" "")
    have pos := (prep.frame_var "cellIndex" (by change "cellIndex"∉dummy.wvars; decide)).trans idx
    have base := (prep.frame_var "outputBase" (by change "outputBase"∉dummy.wvars; decide)).trans mem.base
    have addr := evalB_bin (op := .add) (read_scalar base (show d < B by omega)) (read_scalar pos (show k < B by omega)) (show d+k < B by omega)
    have set := Lax808846Proofs.Reasoning.Run.store (a := dst) addr (read_scalar out (bool_word _ one))
      (show d+k < (z.arrs dst).length by rw [array_length prep]; have := mem.room; omega)
    let t := z.setArr dst (d+k) ((A*D).bit i j).toNat
    have run := coords.seq (cell.seq set)
    have keep : ProductSpace t a b dst A D l r d := mem.frame run (fun x hx => by
      change x∉(multiplyBody "" "" "").wvars
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide) (by change a∉[dst]; simpa using ax) (by change b∉[dst]; simpa using bx)
    refine ⟨t,run.mono (by change 10+(28*n+8+5) ≤ _; omega),pos,by simp,setvar t (k+1) keep,?_⟩
    intro x y before
    change (t.arrs dst)[d+x.val*n+y.val]?=_
    have arr : t.arrs dst=(u.arrs dst).set (d+k) ((A*D).bit i j).toNat := by
      simp [t,Env.setArr,prep.frame_arr dst (by change dst∉([] : List String); simp)]
    rw [arr]
    by_cases equal : x.val*n+y.val=k
    · have hn : 0 < n := by have := x.isLt; omega
      have xi : x=i := by apply Fin.ext; change x.val=k/n; rw [←equal,Nat.mul_comm x.val n,Nat.mul_add_div hn]; simp [Nat.div_eq_of_lt y.isLt]
      have yj : y=j := by apply Fin.ext; change y.val=k%n; rw [←equal,Nat.mul_add_mod_of_lt y.isLt]
      subst x; subst y
      rw [Nat.add_assoc,show i.val*n+j.val=k from exactK]
      exact List.getElem?_set_self (by have := mem.room; omega)
    · rw [List.getElem?_set_ne (show d+k≠d+x.val*n+y.val by omega)]
      exact old x y (by omega)
  obtain ⟨t,run,last⟩ := for_range "cellIndex" "cells" (multiplyBody a b dst) I (show n*n < B by omega)
    (fun _ _ h => ⟨h.1,h.2.1.slots⟩) item s init
  exact ⟨t,run,⟨fun i j => last.2.2 i j (pair_bound i j)⟩⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.ArrayRows
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
theorem Rows.copy {n rows : ℕ} {s t : Env} {bank : String} {f : ℕ → Fin n → ℕ}
    (p : Rows s bank f rows) (eq : t.arrs bank=s.arrs bank) : Rows t bank f rows := by
  intro k hk i; rw [eq]; exact p k hk i
theorem ReadAt.load {B n : ℕ} {s : Env} {dst src : String} {a v : Fin n → ℕ} {e : Lax808846Proofs.Imp.Expr}
    (read : ReadAt B dst s e a) (dif : src≠dst) (cells : ∀ i, (s.arrs src)[a i]?=some (v i)) (fit : ∀ i, v i < B) :
    ReadAt B dst s (.get src e) v := by
  intro i t pos eq
  exact evalB_get (read i t pos eq) (by rw [eq.array src dif]; exact cells i) (fit i)
theorem copy_row {B n k : ℕ} {s : Env} (src bank : String) (dif : src≠bank) (v : ℕ → Fin n → ℕ)
    (nf : n < B) (len : s.vars "length"=n) (off : s.vars "rowStart"=k*n) (rf : (k+1)*n < B)
    (data : Window s src n (v k)) (words : ∀ i, v k i < B) (prev : Rows s bank v k) (space : (k+1)*n ≤ (s.arrs bank).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (copyRow src bank) s t (14*n+6) ∧ Rows t bank v (k+1) := by
  rw [Nat.succ_mul] at rf space
  have sourceRead := (ReadAt.index (dst := bank) nf).get (idx := id) data dif words
  have base := ReadAt.scalar (B := B) (n := n) (dst := bank) "rowStart" (k*n) (by decide) off (by omega)
  have toAdr := ReadAt.bin .add base (ReadAt.index nf) (fun i => by change k*n+i.val < B; have := i.isLt; omega)
  obtain ⟨t,run,place,frame⟩ := tabulate_native bank _ _ s (fun i : Fin n => k*n+i.val) (v k) len nf
    (fun i => by have := i.isLt; omega) (fun i j h => Fin.ext (Nat.add_left_cancel h))
    (fun i t p same => ⟨toAdr i t p same,sourceRead i t p same⟩)
  refine ⟨t,run,?_⟩
  intro j hj i
  by_cases eq : k=j
  · subst j; exact place i
  · have before : j < k := by omega
    rw [frame]
    · exact prev j before i
    · intro i'
      have stop := Nat.mul_le_mul_right n before
      rw [Nat.succ_mul] at stop
      have room := i.isLt
      omega
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.MatrixBlocks
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def flatBit {n : ℕ} (A : BitMatrix n) (i : Fin (n*n)) := A.bit (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
theorem address_pair {n : ℕ} (i j : Fin n) : (finProdFinEquiv (i,j)).val=i.val*n+j.val := by
  change j.val+n*i.val=i.val*n+j.val; ring
theorem Square.flat {n off : ℕ} {s : Env} {bank : String} {A : BitMatrix n} (h : Square s bank off A) (k : Fin (n*n)) :
    (s.arrs bank)[off+k.val]?=some (flatBit A k).toNat := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [address_pair,flatBit,Equiv.symm_apply_apply,←Nat.add_assoc]
  exact h.cell i j
theorem square_of_flat {n off : ℕ} {s : Env} {bank : String} {A : BitMatrix n}
    (h : ∀ k : Fin (n*n), (s.arrs bank)[off+k.val]?=some (flatBit A k).toNat) : Square s bank off A :=
  ⟨fun i j => by simpa only [address_pair,flatBit,Equiv.symm_apply_apply,←Nat.add_assoc] using h (finProdFinEquiv (i,j))⟩
theorem move_block {n a b B : ℕ} (s : Env) (src dst : String) (A : BitMatrix n) (dif : src≠dst)
    (length : s.vars "length"=n*n) (fromPtr : s.vars "sourcePtr"=a) (toPtr : s.vars "targetPtr"=b)
    (data : Square s src a A) (af : a+n*n < B) (bf : b+n*n < B) (one : 1 < B)
    (room : b+n*n ≤ (s.arrs dst).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (moveBlock src dst) s t (16*(n*n)+6) ∧ Square t dst b A ∧
      ∀ j, j < b ∨ b+n*n ≤ j → (t.arrs dst)[j]?=(s.arrs dst)[j]? := by
  have small : n*n < B := by omega
  have x := ReadAt.index (dst := dst) (s := s) small
  have left := ReadAt.scalar (n := n*n) (dst := dst) "sourcePtr" a (by decide) fromPtr (show a < B by omega)
  have right := ReadAt.scalar (n := n*n) (dst := dst) "targetPtr" b (by decide) toPtr (show b < B by omega)
  have atA := left.bin .add x (fun k => (show a+k.val < B by have := k.isLt; omega))
  have atB := right.bin .add x (fun k => (show b+k.val < B by have := k.isLt; omega))
  have val := ReadAt.load atA dif data.flat (fun i => bool_word _ one)
  obtain ⟨t,run,full,out⟩ := tabulate_native dst (indexFrom "targetPtr") (.get src (indexFrom "sourcePtr")) s (fun i : Fin (n*n) => b+i.val)
    (fun i => (flatBit A i).toNat) length small (fun i => by have := i.isLt; omega)
    (fun i j eq => Fin.ext (Nat.add_left_cancel eq)) (fun i u iv fr => ⟨atB i u iv fr,val i u iv fr⟩)
  exact ⟨t,run,square_of_flat full,fun j hj => out j (fun i => by have := i.isLt; omega)⟩
theorem equal_bit {B i j : ℕ} {e f : Lax808846Proofs.Imp.Expr} {s : Env} (a : e.evalB B s=some i)
    (b : f.evalB B s=some j) (one : 1 < B) : (equalBit e f).evalB B s=some (decide (i=j)).toNat := by
  have hi := Lax808846Proofs.Imp.Expr.lt_of_evalB a
  have hj := Lax808846Proofs.Imp.Expr.lt_of_evalB b
  have l := evalB_bin (op := .sub) a b (show i-j < B by omega)
  have r := evalB_bin (op := .sub) b a (show j-i < B by omega)
  have d := evalB_bin (op := .add) l r (show i-j+(j-i) < B by omega)
  have eq := evalB_bin (op := .sub) (evalB_lit (σ := s) one) d (show 1-(i-j+(j-i)) < B by omega)
  have num : 1-(i-j+(j-i))=(decide (i=j)).toNat := by by_cases e : i=j <;> simp [e] <;> omega
  exact eq.trans (congrArg some num)
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.PatternPorts
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Functional
structure PatternAt {q : ℕ} (s : Env) (off : ℕ) (r : Reg q) : Prop where
  header : (s.arrs "returnWords")[off]?=some (positions r).length
  final : ∀ i : Position r, (s.arrs "returnWords")[off+1+i.val]?=some (continuation r i).matchEpsilon.toNat
  edge : ∀ a : Fin q, Square s "returnWords" (off+1+(positions r).length+a.val*((positions r).length*(positions r).length)) (BitMatrix.letterBits r a)
theorem PatternAt.copy {q off : ℕ} {s t : Env} {r : Reg q} (p : PatternAt s off r)
    (arr : t.arrs "returnWords"=s.arrs "returnWords") : PatternAt t off r :=
  ⟨by rw [arr]; exact p.header,fun i => by rw [arr]; exact p.final i,fun a => (p.edge a).copy arr⟩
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
theorem read_header_native {B q off : ℕ} (s : Env) (r : Reg q) (p : PatternAt s off r)
    (ptr : s.vars "patternPtr"=off) (qFit : q < B) (allFit : off+(patternWords r).length < B)
    (squareFit : (positions r).length*(positions r).length < B) :
    let d := (positions r).length
    ∃ t, Lax808846Proofs.Reasoning.Run B (readHeader q) s t 25 ∧ t.vars "dim"=d ∧ t.vars "cells"=d*d ∧
      t.vars "length"=d*d ∧ t.vars "transBase"=off+1+d ∧ t.vars "nextPatternPtr"=off+(patternWords r).length := by
  intro d
  have size : (patternWords r).length=1+d+q*(d*d) := pattern_words_length r
  have header := Lax808846Proofs.Reasoning.Run.assign (x := "dim") (evalB_get (read_scalar ptr (by omega)) p.header (by omega : d < B))
  let a := s.setVar "dim" d
  have dv := read_scalar (show a.vars "dim"=d by simp [a]) (show d < B by omega)
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "cells") (evalB_bin (op := .mul) dv dv squareFit)
  let b := a.setVar "cells" (d*d)
  have length := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar (show b.vars "cells"=d*d by simp [b]) squareFit)
  let c := b.setVar "length" (d*d)
  have base := evalB_bin (op := .add) (read_scalar (show c.vars "patternPtr"=off by simpa [c,b,a] using ptr) (show off < B by omega))
    (evalB_lit (show 1 < B by omega)) (show off+1 < B by omega)
  have trans := Lax808846Proofs.Reasoning.Run.assign (x := "transBase") (evalB_bin (op := .add) base
    (read_scalar (show c.vars "dim"=d by simp [c,b,a]) (show d < B by omega)) (show off+1+d < B by omega))
  let t := c.setVar "transBase" (off+1+d)
  have offsets := evalB_bin (op := .mul) (evalB_lit (σ := t) qFit)
    (read_scalar (show t.vars "cells"=d*d by simp [t,c,b]) squareFit) (show q*(d*d) < B by omega)
  have stop := Lax808846Proofs.Reasoning.Run.assign (x := "nextPatternPtr") (evalB_bin (op := .add)
    (read_scalar (show t.vars "transBase"=off+1+d by simp [t]) (show off+1+d < B by omega)) offsets (show off+1+d+q*(d*d) < B by omega))
  exact ⟨_,(header.seq (count.seq (length.seq (trans.seq stop)))).mono (by change 3+(4+(2+(6+6))) ≤ 25; decide),by simp [t,c,b,a],by simp [t,c,b],
    by simp [t,c],by simp [t],by simp [size,Nat.add_assoc]⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.NullablePortMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Functional
theorem nullable_native {q B off : ℕ} (s : Env) (r : Reg q) (dst : String) (diff : "returnWords"≠dst)
    (p : PatternAt s off r) (dim : s.vars "dim"=(positions r).length) (ptr : s.vars "patternPtr"=off)
    (fit : off+(patternWords r).length < B) (room : (positions r).length ≤ (s.arrs dst).length) :
    let d := (positions r).length
    ∃ t, Lax808846Proofs.Reasoning.Run B (copyNullable dst) s t (16*d+8) ∧
      Window t dst d (fun i => (continuation r i).matchEpsilon.toNat) := by
  intro d
  have words : (patternWords r).length=1+d+q*(d*d) := pattern_words_length r
  have size := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar dim (show d < B by omega))
  let u := s.setVar "length" d
  obtain ⟨t,go,result⟩ := map_native (s := u) dst (fun i : Fin d => (continuation r i).matchEpsilon.toNat) nullableEntry
    (by simp [u]) (show d < B by omega) room (fun i v iv same => by
      have ov := read_scalar ((same.scalar _ (by decide)).trans (show u.vars "patternPtr"=off by simpa [u] using ptr))
        (show off < B by omega)
      have base := evalB_bin (op := .add) ov (evalB_lit (show 1 < B by omega)) (show off+1 < B by omega)
      have index := evalB_bin (op := .add) base (read_scalar iv (i.isLt.trans (by omega : d < B))) (show off+1+i.val < B by have hi := i.isLt; omega)
      exact evalB_get index (by rw [same.array _ diff]; exact p.final i) (bool_word _ (by omega)))
  exact ⟨t,(size.seq go).mono (by change 2+((10+6)*d+6) ≤ _; omega),result⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.TextMatrixMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
/-- Expand alphabet transition blocks at the symbols of the input word.
The row-major sweep reads one text symbol and one dictionary bit per cell. -/
theorem expand_native {B d q base : ℕ} (w : List (Fin q)) (m : Fin q → BitMatrix d) (s : Env) (dict dst : String)
    (diff : dict≠dst) (noText : "letters"≠dst) (width : s.vars "cells"=d*d) (textSize : s.vars "textSize"=w.length)
    (pointer : s.vars "transBase"=base) (text : Window s "letters" w.length (fun i => w[i.val].val))
    (table : ∀ a, Square s dict (base+a.val*(d*d)) (m a)) (nonzero : 0 < d*d) (nf : w.length < B) (df : d*d < B)
    (total : w.length*(d*d) < B) (alphabet : q < B) (allFit : base+q*(d*d) < B) (one : 1 < B)
    (room : w.length*(d*d) ≤ (s.arrs dst).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (expandText dict dst) s t (31*(w.length*(d*d))+14) ∧ t.vars "length"=d*d ∧
      ∀ i : Fin w.length, Square t dst (i.val*(d*d)) (m w[i.val]) := by
  let c := d*d
  let N := w.length*c
  let wordIx (j : Fin N) : Fin w.length := ⟨j.val/c,(Nat.div_lt_iff_lt_mul nonzero).mpr j.isLt⟩
  let bitIx (j : Fin N) : Fin c := ⟨j.val%c,Nat.mod_lt _ nonzero⟩
  let value (j : Fin N) := (flatBit (m w[(wordIx j).val]) (bitIx j)).toNat
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .mul) (read_scalar textSize nf) (read_scalar width df) total)
  let u := s.setVar "length" N
  have read : ReadAt B dst u (expandEntry dict) value := by
    intro j v idx keep
    let i := wordIx j
    let z := bitIx j
    let a := w[i.val]
    have iv := read_scalar idx (j.isLt.trans total)
    have cv := read_scalar ((keep.scalar "cells" (by decide)).trans (show u.vars "cells"=c by simpa [u,c] using width)) df
    have pos := evalB_bin (op := .div) iv cv (i.isLt.trans nf)
    have multiple := Nat.div_mul_le_self j.val c
    have block := evalB_bin (op := .mul) pos cv (multiple.trans_lt (j.isLt.trans total))
    have rem := evalB_bin (op := .sub) iv block (show j.val-j.val/c*c < B by have h := j.isLt.trans total; omega)
    have eq : j.val-j.val/c*c=z.val := by have e := Nat.div_add_mod' j.val c; change _=j.val%c; omega
    simp only [Bop.apply_div,Bop.apply_mul,Bop.apply_sub,eq] at rem
    have chr := evalB_get pos (by rw [keep.array "letters" noText]; exact text.get i) (a.isLt.trans alphabet)
    have lim := Nat.mul_le_mul_right c a.isLt
    rw [Nat.succ_mul] at lim
    have mul := evalB_bin (op := .mul) chr cv (show a.val*c < B by change base+q*c < B at allFit; omega)
    have baseVal := read_scalar ((keep.scalar "transBase" (by decide)).trans (show u.vars "transBase"=base by simpa [u] using pointer))
      (show base < B by omega)
    have top := evalB_bin (op := .add) baseVal mul (show base+a.val*c < B by change base+q*c < B at allFit; omega)
    have address := evalB_bin (op := .add) top rem (show base+a.val*c+z.val < B by have h := z.isLt; change base+q*c < B at allFit; omega)
    exact evalB_get address (by rw [keep.array dict diff]; exact (table a).flat z) (bool_word _ one)
  obtain ⟨v,loop,bits⟩ := map_native (s := u) dst value (expandEntry dict) (by simp [u]) total room read
  have size := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar
    ((loop.frame_var "cells" (by change "cells"∉(tabulate "" (.var "index") (.lit 0)).wvars; decide)).trans
      (show u.vars "cells"=c by simpa [u,c] using width)) df)
  refine ⟨_,(set.seq (loop.seq size)).mono ?_,by simp [c],?_⟩
  · change 4+((10+_)*N+6+2) ≤ 31*N+14
    have cost : 10+(expandEntry dict).size ≤ 31 := by change 10+(expandEntry "").size ≤ 31; decide
    have h := Nat.mul_le_mul_right N cost; omega
  · intro i
    apply square_of_flat; intro z
    have lim := Nat.mul_le_mul_right c i.isLt
    rw [Nat.succ_mul] at lim
    have zc : z.val < c := z.isLt
    let j : Fin N := ⟨i.val*c+z.val,by dsimp [N]; omega⟩
    have ij : wordIx j=i := by
      apply Fin.ext; change (i.val*c+z.val)/c=i.val
      rw [Nat.mul_comm i.val c,Nat.mul_add_div nonzero]; simp [Nat.div_eq_of_lt zc]
    have zj : bitIx j=z := Fin.ext (Nat.mul_add_mod_of_lt zc)
    have get := bits.get j
    simp only [value,ij,zj] at get
    exact get
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.MatrixIdentityMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem identity_native {n b B : ℕ} (s : Env) (bank : String) (size : s.vars "length"=n*n)
    (dim : s.vars "dim"=n) (ptr : s.vars "targetPtr"=b) (nf : n < B) (fit : b+n*n < B) (one : 1 < B)
    (room : b+n*n ≤ (s.arrs bank).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (identityCode bank) s t (40*(n*n)+6) ∧ Square t bank b (1 : BitMatrix n) := by
  have index := ReadAt.index (s := s) (dst := bank) (show n*n < B by omega)
  have target := ReadAt.scalar (s := s) (dst := bank) (n := n*n) "targetPtr" b (by decide) ptr (show b < B by omega)
  have addr := target.bin .add index (fun i => (show b+i.val < B by have := i.isLt; omega))
  have read (k : Fin (n*n)) (u : Env) (iv : u.vars "index"=k.val) (same : Unchanged s u bank) :
      diagonalBit.evalB B u=some (flatBit (1 : BitMatrix n) k).toNat := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    let pos := i.val*n+j.val
    have atCell : u.vars "index"=pos := iv.trans (address_pair i j)
    have key := read_scalar atCell ((pair_bound i j).trans (show n*n < B by omega))
    have N := read_scalar ((same.scalar "dim" (by decide)).trans dim) nf
    have nz : 0 < n := by have := i.isLt; omega
    have div : pos/n=i.val := by dsimp [pos]; rw [Nat.mul_comm i.val n,Nat.mul_add_div nz]; simp [Nat.div_eq_of_lt j.isLt]
    have row := evalB_bin (op := .div) key N (show pos/n < B by rw [div]; exact i.isLt.trans nf)
    simp only [Bop.apply_div,div] at row
    have product := evalB_bin (op := .mul) row N (show i.val*n < B by have := pair_bound i j; omega)
    have col := evalB_bin (op := .sub) key product (show pos-i.val*n < B by dsimp [pos]; have := pair_bound i j; omega)
    have rem : pos-i.val*n=j.val := by dsimp [pos]; omega
    simp only [Bop.apply_sub,Bop.apply_mul,rem] at col
    have out := equal_bit row col one
    change _=some ((BitMatrix.identity n).bit (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2).toNat
    simpa only [diagonalBit,Fin.val_inj,Equiv.symm_apply_apply,BitMatrix.identity,BitMatrix.bit_ofFn] using out
  obtain ⟨t,run,cells,_⟩ := tabulate_native bank (indexFrom "targetPtr") diagonalBit s (fun i : Fin (n*n) => b+i.val)
    (fun i => (flatBit (1 : BitMatrix n) i).toNat) size (by omega) (fun i => by have := i.isLt; omega)
    (fun _ _ eq => Fin.ext (Nat.add_left_cancel eq)) (fun i u p same => ⟨addr i u p same,read i u p same⟩)
  refine ⟨t,run.mono ?_,square_of_flat cells⟩
  change (9+3+_)*(n*n)+6 ≤ _
  apply Nat.add_le_add_right; apply Nat.mul_le_mul_right; decide
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeProductRows
section
namespace BackreferenceMatching.RangeProduct
private theorem block_limits (k i : ℕ) :
    let W := 2^(k+1)
    let left := i/W*W
    left ≤ i ∧ i < left+W ∧ midpoint k i=left+2^k ∧ 2^k < W := by
  intro W left
  have pos : 0 < W := by dsimp [W]; positivity
  have eq := Nat.mod_add_div i W
  rw [Nat.mul_comm W (i/W)] at eq
  have m := Nat.mod_lt i pos
  have ends : left ≤ i ∧ i < left+W := by dsimp [left]; omega
  have half : 0 < 2^k := by positivity
  exact ⟨ends.1,ends.2,rfl,by dsimp [W]; rw [pow_succ]; omega⟩
private theorem same_mid (k i j : ℕ) (lo : i/2^(k+1)*2^(k+1) ≤ j)
    (hi : j < i/2^(k+1)*2^(k+1)+2^(k+1)) : midpoint k j=midpoint k i := by
  let W := 2^(k+1)
  have above : j < (i/W+1)*W := by rwa [Nat.add_mul,Nat.one_mul]
  have div := Nat.div_eq_of_lt_le lo above
  unfold midpoint; rw [div]
variable {M : Type} [Monoid M]
def letterOrOne (xs : List M) (i : ℕ) : M := xs[i]?.getD 1
theorem singleton_any (xs : List M) (i : ℕ) : product xs i 1=letterOrOne xs i := by
  by_cases h : i < xs.length
  · rw [singleton xs i h]; simp [letterOrOne,List.getElem?_eq_getElem h]
  · have beyond := List.drop_eq_nil_of_le (by omega : xs.length ≤ i)
    simp [product,beyond,letterOrOne,List.getElem?_eq_none (by omega : xs.length ≤ i)]
/-- Fill a suffix-product row in decreasing position order. The register is
reset at the midpoint and once at the end of the text. -/
theorem left_step (xs : List M) (k i : ℕ) :
    leftValue xs k i=if i < midpoint k i then
      letterOrOne xs i*(if i+1 < midpoint k i then leftValue xs k (i+1) else 1) else 1 := by
  let mid := midpoint k i
  by_cases on : i < mid
  · rw [if_pos on]
    have sf : mid-i=1+(mid-(i+1)) := by omega
    change product xs i (mid-i)=_
    rw [sf,product_add,singleton_any]
    by_cases more : i+1 < mid
    · obtain ⟨lo,_,eq,span⟩ := block_limits k i
      have m : midpoint k (i+1)=mid := same_mid k i (i+1) (by omega) (by change i+1 < _; change mid=_ at eq; omega)
      rw [if_pos more,leftValue,m]
    · rw [if_neg more,show mid-(i+1)=0 by omega]; simp [product]
  · rw [if_neg on]
    change product xs i (mid-i)=1
    simp [product,show mid-i=0 by omega]
/-- The right half uses the prefix accumulated at the preceding position,
in the same multiplication order as the input. -/
theorem right_step (xs : List M) (k i : ℕ) :
    rightValue xs k i=if midpoint k i ≤ i then
      (if midpoint k i < i then rightValue xs k (i-1) else 1)*letterOrOne xs i else 1 := by
  let mid := midpoint k i
  by_cases on : mid ≤ i
  · rw [if_pos on]
    have sf : i+1-mid=(i-mid)+1 := by omega
    change product xs mid (i+1-mid)=_
    rw [sf,product_add,show mid+(i-mid)=i by omega,singleton_any]
    by_cases more : mid < i
    · obtain ⟨lo,hi,eq,span⟩ := block_limits k i
      have m : midpoint k (i-1)=mid := same_mid k i (i-1) (by change mid=_ at eq; omega) (by omega)
      rw [if_pos more,rightValue,m,show i-1+1=i by omega]
    · rw [if_neg more,show i-mid=0 by omega]; simp [product]
  · rw [if_neg on]; change product xs mid (i+1-mid)=1
    simp [product,show i+1-mid=0 by omega]
theorem end_left (xs : List M) (k : ℕ) : leftValue xs k xs.length=1 := by simp [leftValue,product]
end BackreferenceMatching.RangeProduct
end

-- BackreferenceMatching.RangeProductScan
section
namespace BackreferenceMatching.RangeProduct
variable {M : Type} [Monoid M]
private theorem midpoint_left (k i : ℕ) : i/2^(k+1)*2^(k+1) ≤ i := Nat.div_mul_le_self .. 
private theorem adjacent_mid (k i : ℕ) {j : ℕ}
    (lo : i/2^(k+1)*2^(k+1) ≤ j) (hi : j < i/2^(k+1)*2^(k+1)+2^(k+1)) : midpoint k j=midpoint k i := by
  let W := 2^(k+1)
  have bound : j < (i/W+1)*W := by rwa [Nat.add_mul,Nat.one_mul]
  unfold midpoint; rw [Nat.div_eq_of_lt_le lo bound]
theorem left_scan (xs : List M) (k i : ℕ) :
    leftValue xs k i=if i < midpoint k i then letterOrOne xs i*leftValue xs k (i+1) else 1 := by
  rw [left_step]
  by_cases hit : i < midpoint k i
  · rw [if_pos hit,if_pos hit]
    by_cases inside : i+1 < midpoint k i
    · rw [if_pos inside]
    · have edge : i+1=midpoint k i := by omega
      have d : 0 < 2^k := by positivity
      have half : 2^k < 2^(k+1) := by rw [pow_succ]; omega
      have same : midpoint k (i+1)=midpoint k i := adjacent_mid k i
        ((midpoint_left k i).trans (Nat.le_succ i)) (by rw [edge]; unfold midpoint; omega)
      rw [if_neg inside]; congr 1
      change 1=product xs (i+1) (midpoint k (i+1)-(i+1))
      rw [same,←edge,Nat.sub_self]; simp [product]
  · rw [if_neg hit,if_neg hit]
theorem right_scan (xs : List M) (k i : ℕ) :
    rightValue xs k i=if midpoint k i ≤ i then rightValue xs k (i-1)*letterOrOne xs i else 1 := by
  rw [right_step]
  by_cases hit : midpoint k i ≤ i
  · rw [if_pos hit,if_pos hit]
    by_cases inside : midpoint k i < i
    · rw [if_pos inside]
    · have edge : i=midpoint k i := by omega
      have d : 0 < 2^k := by positivity
      have half : 2^k < 2^(k+1) := by rw [pow_succ]; omega
      have lo : i/2^(k+1)*2^(k+1) ≤ i-1 := by change i=i/2^(k+1)*2^(k+1)+2^k at edge; omega
      have hi : i-1 < i/2^(k+1)*2^(k+1)+2^(k+1) := by change i=i/2^(k+1)*2^(k+1)+2^k at edge; omega
      have same := adjacent_mid k i lo hi
      rw [if_neg inside]; congr 1
      change 1=product xs (midpoint k (i-1)) (i-1+1-midpoint k (i-1))
      rw [same,←edge]
      have pos : 0 < i := by change i=i/2^(k+1)*2^(k+1)+2^k at edge; omega
      simp [product,show i-1+1-i=0 by omega]
  · rw [if_neg hit,if_neg hit]
end BackreferenceMatching.RangeProduct
end

-- BackreferenceMatching.LogTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- Logarithms for word indices and XOR differences are tabulated once.
A query only reads a cell regardless of the size of its index. -/
theorem logs_native {B n : ℕ} (s : Env) (len : s.vars "logCount"=n) (small : n < B) (two : 2 < B)
    (space : n ≤ (s.arrs "logs").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B logCode s t (20*n+6) ∧ Window t "logs" n (fun i => i.val.log2) := by
  let I k (t : Env) := t.vars "index"=k ∧ t.vars "logCount"=n ∧ n ≤ (t.arrs "logs").length ∧
    ∀ i, i < k → (t.arrs "logs")[i]?=some i.log2
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,space,fun _ h => by omega⟩
  have item k (lt : k < n) t (inv : I k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B logBody t z 12 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    obtain ⟨idx,length,cap,old⟩ := inv
    let z := t.setArr "logs" k k.log2
    have ix := read_scalar idx (lt.trans small)
    have cond := evalB_condLt ix (evalB_lit two)
    have room := lt.trans_le cap
    have run : Lax808846Proofs.Reasoning.Run B logBody t z 12 := by
      by_cases base : k < 2
      · have eq : k.log2=0 := by rw [Nat.log2_def,if_neg (by omega)]
        have write := Lax808846Proofs.Reasoning.Run.store (a := "logs") ix (evalB_lit (by omega : 0 < B)) room
        have res := Lax808846Proofs.Reasoning.Run.ite_true (b := .lt (.var "index") (.lit 2)) (d := Com.store "logs" (.var "index")
          (.add (.get "logs" (.div (.var "index") (.lit 2))) (.lit 1))) (by simpa only [base,decide_true,decide_false] using cond) write
        rw [show z=t.setArr "logs" k 0 by simp [z,eq]]
        exact res.mono (show 1+3+3 ≤ 12 by decide)
      · have earlier := Nat.log2_terminates k (by omega)
        have half := evalB_bin (op := .div) ix (evalB_lit two) (show k/2 < B by omega)
        have retrieve := evalB_get half (old (k/2) earlier) (show (k/2).log2 < B by have := Nat.log2_le_self (k/2); omega)
        have eq : k.log2=(k/2).log2+1 := by rw [Nat.log2_def k,if_pos (by omega)]
        have add := evalB_bin (op := .add) retrieve (evalB_lit (by omega : 1 < B))
          (show (k/2).log2+1 < B by rw [←eq]; exact (Nat.log2_le_self k).trans_lt (lt.trans small))
        have write := Lax808846Proofs.Reasoning.Run.store (a := "logs") ix add room
        have res := Lax808846Proofs.Reasoning.Run.ite_false (b := .lt (.var "index") (.lit 2)) (c := Com.store "logs" (.var "index") (.lit 0))
          (by simpa only [base,decide_true,decide_false] using cond) write
        rw [show z=t.setArr "logs" k ((k/2).log2+1) by simp [z,eq]]
        exact res
    refine ⟨z,run,idx,by simp,by simpa [z] using length,by simpa [z,Env.setArr] using cap,?_⟩
    intro j hj
    change (z.arrs "logs")[j]?=_
    have cells : z.arrs "logs"=(t.arrs "logs").set k k.log2 := by simp [z,Env.setArr]
    rw [cells]
    by_cases equal : k=j
    · subst j; exact List.getElem?_set_self room
    · rw [List.getElem?_set_ne equal]; exact old j (by omega)
  obtain ⟨t,run,all⟩ := for_range "index" "logCount" logBody I small (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run,all.2.2.1,fun i => all.2.2.2 _ i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RangeMatrixIndex
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
def tableOffset (n d k i : ℕ) := (k*n+i)*(d*d)
theorem log_capacity_le (n : ℕ) : logCapacity n ≤ 2*(n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    have small : 2^(n+1).log2 ≤ n+1 := Nat.log2_self_le (Nat.succ_ne_zero n)
    change 2^((n+1).log2+1) ≤ 2*((n+1)+1)
    rw [pow_succ]; omega
theorem xor_cell {n i j : ℕ} (lo : i < j) (hi : j < n) : i^^^j < logCapacity n ∧ (i^^^j).log2 < n.log2+1 := by
  have room : n < logCapacity n := Nat.lt_log2_self
  have xor := Nat.xor_lt_two_pow (lo.trans (hi.trans room)) (hi.trans room)
  have ne : i^^^j≠0 := fun h => lo.ne (xor_eq_zero_iff.mp h)
  exact ⟨xor,(Nat.log2_lt ne).mpr xor⟩
theorem offset_fits {d n k i R : ℕ} (row : k < R) (col : i < n) :
    tableOffset n d k i+d*d ≤ R*n*(d*d) := by
  have cell : k*n+i+1 ≤ R*n := calc
    _ ≤ k*n+n := by omega
    _ = (k+1)*n := (Nat.succ_mul ..).symm
    _ ≤ R*n := Nat.mul_le_mul_right _ row
  exact (Nat.succ_mul (k*n+i) (d*d)) ▸ Nat.mul_le_mul_right (d*d) cell
structure RangeTables {d : ℕ} (s : Env) (xs : List (BitMatrix d)) (names : RangeBanks) : Prop where
  identity : Square s names.unit 0 (1 : BitMatrix d)
  single : ∀ i : Fin xs.length, Square s names.letters (i.val*(d*d)) xs[i.val]
  left : ∀ k, k < xs.length.log2+1 → ∀ i : Fin xs.length,
    Square s names.left (tableOffset xs.length d k i.val) (leftValue xs k i.val)
  right : ∀ k, k < xs.length.log2+1 → ∀ i : Fin xs.length,
    Square s names.right (tableOffset xs.length d k i.val) (rightValue xs k i.val)
theorem RangeTables.copy {d : ℕ} {s t : Env} {xs : List (BitMatrix d)} {b : RangeBanks} (v : RangeTables s xs b)
    (frame : ∀ x, x∈[b.unit,b.letters,b.left,b.right] → t.arrs x=s.arrs x) : RangeTables t xs b :=
  ⟨v.identity.copy (frame _ (by simp)),fun i => (v.single i).copy (frame _ (by simp)),
   fun k hk i => (v.left k hk i).copy (frame _ (by simp)),fun k hk i => (v.right k hk i).copy (frame _ (by simp))⟩
structure RangeSpace (B n d : ℕ) (s : Env) : Prop where
  text : s.vars "textSize"=n
  dim : s.vars "dim"=d
  cells : s.vars "cells"=d*d
  length : s.vars "length"=d*d
  logs : Window s "logs" (logCapacity n) (fun i => i.val.log2)
  nf : n+1 < B
  df : d < B
  df2 : d*d < B
  cap : (n.log2+1)*n*(d*d) < B
  rowCount : (n.log2+1)*n < B
  lf : logCapacity n < B
  one : 1 < B
theorem coordinates_for_range {B n d a b : ℕ} (s : Env) (space : RangeSpace B n d s)
    (start : s.vars "rangeStart"=a) (stop : s.vars "rangeStop"=b) (more : a+1 < b) (bound : b ≤ n) :
    let j := b-1
    let k := (a^^^j).log2
    ∃ t, Lax808846Proofs.Reasoning.Run B rangeCoordinates s t 29 ∧ t.vars "leftBase"=tableOffset n d k a ∧
      t.vars "rightBase"=tableOffset n d k j ∧ t.vars "outputBase"=0 := by
  intro j k
  have nf := space.nf
  have aj : a < j := by dsimp [j]; omega
  have jn : j < n := by dsimp [j]; omega
  have small := xor_cell aj jn
  have level : k < n.log2+1 := small.2
  have last := Lax808846Proofs.Reasoning.Run.assign (x := "lastCell") (evalB_bin (op := .sub)
    (read_scalar stop (show b < B by omega)) (evalB_lit space.one) (show b-1 < B by omega))
  let u := s.setVar "lastCell" j
  have av : u.vars "rangeStart"=a := by simpa [u] using start
  have jv : u.vars "lastCell"=j := by simp [u]
  have xor := evalB_bin (op := .xor) (read_scalar av (show a < B by omega)) (read_scalar jv (show j < B by omega)) (small.1.trans space.lf)
  have entry : (u.arrs "logs")[a^^^j]?=some k := space.logs.get ⟨_,small.1⟩
  have kBound : k < B := lt_of_le_of_lt (Nat.log2_le_self _) (small.1.trans space.lf)
  have log := evalB_get xor entry kBound
  have frame : k*n+n ≤ (n.log2+1)*n := by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ level
  have bank := space.rowCount
  have rows := Lax808846Proofs.Reasoning.Run.assign (x := "rowOffset") (evalB_bin (op := .mul) log
    (read_scalar (show u.vars "textSize"=n from space.text) (show n < B by omega)) (show k*n < B by omega))
  let v := u.setVar "rowOffset" (k*n)
  have compute (w : Env) (name : String) (i : ℕ) (lim : i < n) (p : w.vars name=i)
      (offset : w.vars "rowOffset"=k*n) (cells : w.vars "cells"=d*d) : (tableEntry name).evalB B w=some (tableOffset n d k i) := by
    have base := evalB_bin (op := .add) (read_scalar offset (show k*n < B by omega)) (read_scalar p (lim.trans (by omega))) (show k*n+i < B by omega)
    have fitted := offset_fits (d := d) level lim
    have upper := space.cap
    exact evalB_bin (op := .mul) base (read_scalar cells space.df2) (show (k*n+i)*(d*d) < B by dsimp [tableOffset] at fitted; omega)
  have left := Lax808846Proofs.Reasoning.Run.assign (x := "leftBase") (compute v "rangeStart" a (aj.trans jn)
    (by simpa [v] using av) (by simp [v]) (by simpa [v,u] using space.cells))
  let z := v.setVar "leftBase" (tableOffset n d k a)
  have right := Lax808846Proofs.Reasoning.Run.assign (x := "rightBase") (compute z "lastCell" j jn
    (by simp [z,v,u]) (by simp [z,v]) (by simpa [z,v,u] using space.cells))
  have clear := Lax808846Proofs.Reasoning.Run.assign (x := "outputBase") (evalB_lit
    (σ := z.setVar "rightBase" (tableOffset n d k j)) (show 0 < B by omega))
  exact ⟨_,(last.seq (rows.seq (left.seq (right.seq clear)))).mono (by decide),by simp [z],by simp,by simp⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeQueryMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
theorem copy_at {d i j B : ℕ} (s : Env) (src dst : String) (a b : Term) (A : BitMatrix d) (diff : src≠dst)
    (size : s.vars "length"=d*d) (source : a.evalB B s=some i) (target : b.evalB B (s.setVar "sourcePtr" i)=some j)
    (table : Square s src i A) (af : i+d*d < B) (bf : j+d*d < B) (one : 1 < B)
    (room : j+d*d ≤ (s.arrs dst).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (copyAt src dst a b) s t (a.size+b.size+8+16*(d*d)) ∧ Square t dst j A ∧
      ∀ k, k < j ∨ j+d*d ≤ k → (t.arrs dst)[k]?=(s.arrs dst)[k]? := by
  let u := (s.setVar "sourcePtr" i).setVar "targetPtr" j
  obtain ⟨t,run,result,other⟩ := move_block u src dst A diff (by simpa [u] using size) (by simp [u]) (by simp [u])
    (table.copy rfl) af bf one room
  exact ⟨t,((Lax808846Proofs.Reasoning.Run.assign source).seq ((Lax808846Proofs.Reasoning.Run.assign target).seq run)).mono
    (by omega),result,other⟩
/-- The interval is half-open. Two stored products suffice at every nontrivial
length, independent of the number of levels of the index. -/
theorem range_query_native {d a b B : ℕ} (xs : List (BitMatrix d)) (s : Env) (banks : RangeBanks) (dst : String)
    (tables : RangeTables s xs banks) (space : RangeSpace B xs.length d s)
    (independent : dst∉[banks.unit,banks.letters,banks.left,banks.right])
    (aReg : s.vars "rangeStart"=a) (bReg : s.vars "rangeStop"=b) (order : a ≤ b) (endOK : b ≤ xs.length)
    (room : d*d ≤ (s.arrs dst).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (rangeQuery banks dst) s t (queryTime d) ∧
      Square t dst 0 (product xs a (b-a)) := by
  have nf := space.nf
  have dim2 := space.df2
  have one := space.one
  have zero : 0 < B := by omega
  have dif (name : String) (h : name∈[banks.unit,banks.letters,banks.left,banks.right]) : name≠dst :=
    fun eq => independent (eq ▸ h)
  have aRead := read_scalar aReg (show a < B by omega)
  have bRead := read_scalar bReg (show b < B by omega)
  have inc := evalB_bin (op := .add) aRead (evalB_lit one) (show a+1 < B by omega)
  have first := evalB_condEq aRead bRead
  have second := evalB_condEq inc bRead
  let D := copyAt banks.unit dst (.lit 0) (.lit 0)
  let L := copyAt banks.letters dst (.mul (.var "rangeStart") (.var "cells")) (.lit 0)
  let M := queryProduct banks dst
  let cond := Cond.eq (.add (.var "rangeStart") (.lit 1)) (.var "rangeStop")
  by_cases same : a=b
  · obtain ⟨t,run,square,_⟩ := copy_at s banks.unit dst (.lit 0) (.lit 0) (1 : BitMatrix d)
      (dif _ (by simp)) space.length (evalB_lit zero) (evalB_lit zero) tables.identity (by simpa using dim2) (by simpa using dim2)
      one (by simpa using room)
    have branch := Lax808846Proofs.Reasoning.Run.ite_true (d := Com.ite cond L M) (b := Cond.eq (.var "rangeStart") (.var "rangeStop")) (by simpa only [beq_iff_eq.mpr same] using first) run
    refine ⟨t,branch.mono ?_,by simpa [same,product] using square⟩
    change 1+3+(1+1+8+16*(d*d)) ≤ _; unfold queryTime; nlinarith [Nat.zero_le (28*d*(d*d))]
  · have firstFalse : (Cond.eq (.var "rangeStart") (.var "rangeStop")).evalB B s=some false := by simpa only [beq_eq_false_iff_ne.mpr same] using first
    by_cases single : a+1=b
    · have ok : a < xs.length := by omega
      have area : xs.length*(d*d) ≤ (xs.length.log2+1)*xs.length*(d*d) :=
        Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; omega)
      have off := Nat.mul_le_mul_right (d*d) ok
      rw [Nat.succ_mul] at off
      have cap := space.cap
      have addr := evalB_bin (op := .mul) aRead (read_scalar space.cells dim2) (show a*(d*d) < B by omega)
      simp only [Bop.apply_mul] at addr
      obtain ⟨t,run,square,_⟩ := copy_at s banks.letters dst _ (.lit 0) _ (dif _ (by simp)) space.length addr
        (evalB_lit zero) (tables.single ⟨a,ok⟩) (by omega) (by simpa using dim2) one (by simpa using room)
      have true2 : cond.evalB B s=some true := by simpa only [cond,Bop.apply_add,beq_iff_eq.mpr single] using second
      have branch := Lax808846Proofs.Reasoning.Run.ite_false (c := D) firstFalse
        (Lax808846Proofs.Reasoning.Run.ite_true (d := M) true2 run)
      refine ⟨t,branch.mono ?_,by rw [show b-a=1 by omega,singleton xs a ok]; exact square⟩
      change 1+3+(1+5+(3+1+8+16*(d*d))) ≤ _; unfold queryTime; nlinarith [Nat.zero_le (28*d*(d*d))]
    · have more : a+1 < b := by omega
      let j := b-1
      let k := (a^^^j).log2
      have aj : a < j := by dsimp [j]; omega
      have high : j < xs.length := by dsimp [j]; omega
      have kr : k < xs.length.log2+1 := (xor_cell aj high).2
      obtain ⟨u,prep,lp,rp,out⟩ := coordinates_for_range s space aReg bReg more endOK
      have arr (name : String) := prep.frame_arr name (by change name∉([] : List String); simp)
      have p : ProductSpace u banks.left banks.right dst (leftValue xs k a) (rightValue xs k j)
          (tableOffset xs.length d k a) (tableOffset xs.length d k j) 0 :=
        ⟨lp,rp,out,(prep.frame_var "dim" (by decide)).trans space.dim,(prep.frame_var "cells" (by decide)).trans space.cells,
         by simpa [arr] using room, (tables.left k kr ⟨a,aj.trans high⟩).copy (arr _),
         (tables.right k kr ⟨j,high⟩).copy (arr _)⟩
      obtain ⟨t,run,square⟩ := multiply_native u banks.left banks.right dst _ _ (dif _ (by simp)) (dif _ (by simp)) p
        ((offset_fits kr (aj.trans high)).trans_lt space.cap) ((offset_fits kr high).trans_lt space.cap)
        (by simpa using dim2) space.df one
      have false2 : cond.evalB B s=some false := by simpa only [cond,Bop.apply_add,beq_eq_false_iff_ne.mpr single] using second
      have branch := Lax808846Proofs.Reasoning.Run.ite_false (c := D) firstFalse
        (Lax808846Proofs.Reasoning.Run.ite_false (c := L) false2 (prep.seq run))
      have eq := query xs aj
      have span : j+1-a=b-a := by dsimp [j]; omega
      rw [span] at eq
      refine ⟨t,branch.mono ?_,by rw [eq]; exact square⟩
      change 1+3+(1+5+(29+((28*d+31)*(d*d)+6))) ≤ _; unfold queryTime; nlinarith
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.MatrixAccumulate
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem product_at {d i j B : ℕ} (s : Env) (left right target : String) (a b : Term) (A D : BitMatrix d)
    (dif : left≠target) (dif' : right≠target) (dim : s.vars "dim"=d) (cells : s.vars "cells"=d*d)
    (first : a.evalB B s=some i) (second : b.evalB B (s.setVar "leftBase" i)=some j)
    (xs : Square s left i A) (ys : Square s right j D) (af : i+d*d < B) (bf : j+d*d < B) (df : d < B) (one : 1 < B)
    (room : d*d ≤ (s.arrs target).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (productAt left right target a b) s t
      ((28*d+31)*(d*d)+a.size+b.size+10) ∧ Square t target 0 (A*D) := by
  let v := (s.setVar "leftBase" i).setVar "rightBase" j
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "outputBase") (evalB_lit (σ := v) (by omega : 0 < B))
  let z := v.setVar "outputBase" 0
  have p : ProductSpace z left right target A D i j 0 :=
    ⟨by simp [z,v],by simp [z,v],by simp [z],by simpa [z,v] using dim,by simpa [z,v] using cells,by simpa [z,v] using room,
     xs.copy rfl,ys.copy rfl⟩
  obtain ⟨t,run,ok⟩ := multiply_native z left right target A D dif dif' p af bf (by omega) df one
  exact ⟨t,((Lax808846Proofs.Reasoning.Run.assign first).seq
    ((Lax808846Proofs.Reasoning.Run.assign second).seq (init.seq run))).mono (by change (1+a.size)+(1+b.size+(2+((28*d+31)*(d*d)+6))) ≤ _; omega),ok⟩
def orderedProduct {d : ℕ} (forward : Bool) (acc letter : BitMatrix d) :=
  if forward then acc*letter else letter*acc
theorem scan_product_native {B d pos : ℕ} (forward : Bool) (s : Env) (letters acc tmp : String) (cur A : BitMatrix d)
    (dif : letters≠tmp) (dif' : acc≠tmp) (dim : s.vars "dim"=d) (cells : s.vars "cells"=d*d) (base : s.vars "letterBase"=pos)
    (accum : Square s acc 0 cur) (letter : Square s letters pos A) (fit : pos+d*d < B) (df : d < B) (one : 1 < B)
    (room : d*d ≤ (s.arrs tmp).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (scanProduct forward letters acc tmp) s t ((28*d+31)*(d*d)+12) ∧
      Square t tmp 0 (orderedProduct forward cur A) := by
  cases forward with
  | false =>
    exact product_at s letters acc tmp (.var "letterBase") (.lit 0) A cur dif dif' dim cells (read_scalar base (by omega))
      (evalB_lit (by omega)) letter accum fit (by omega) df one room
  | true =>
    exact product_at s acc letters tmp (.lit 0) (.var "letterBase") cur A dif' dif dim cells (evalB_lit (by omega))
      (read_scalar (by simpa using base) (by omega)) accum letter (by omega) fit df one room
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeScanCoordinates
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
def scanPos (forward : Bool) (n j : ℕ) := if forward then j else n-1-j
structure LevelParams (B n d k : ℕ) (s : Env) : Prop where
  text : s.vars "textSize"=n
  dim : s.vars "dim"=d
  length : s.vars "length"=d*d
  cells : s.vars "cells"=d*d
  half : s.vars "halfWidth"=2^k
  block : s.vars "blockWidth"=2^(k+1)
  base : s.vars "levelBase"=k*n
  level : k < n.log2+1
  dimension : d < B
  square : d*d < B
  sums : n+2*logCapacity n+2 < B
  rows : (n.log2+1)*n < B
  addresses : (n.log2+1)*n*(d*d) < B
theorem LevelParams.frame {B n d k K : ℕ} {s t : Env} {c : Com} (p : LevelParams B n d k s)
    (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (kept : ∀ x, x∈["textSize","dim","length","cells","halfWidth","blockWidth","levelBase"] → x∉c.wvars) :
    LevelParams B n d k t :=
  ⟨(run.frame_var _ (kept _ (by decide))).trans p.text,(run.frame_var _ (kept _ (by decide))).trans p.dim,
   (run.frame_var _ (kept _ (by decide))).trans p.length,(run.frame_var _ (kept _ (by decide))).trans p.cells,
   (run.frame_var _ (kept _ (by decide))).trans p.half,(run.frame_var _ (kept _ (by decide))).trans p.block,
   (run.frame_var _ (kept _ (by decide))).trans p.base,p.level,p.dimension,p.square,p.sums,p.rows,p.addresses⟩
theorem LevelParams.setScan {B n d k : ℕ} (s : Env) (p : LevelParams B n d k s) (j : ℕ) :
    LevelParams B n d k (s.setVar "scanIndex" j) :=
  ⟨by simpa using p.text,by simpa using p.dim,by simpa using p.length,by simpa using p.cells,
   by simpa using p.half,by simpa using p.block,by simpa using p.base,p.level,p.dimension,p.square,p.sums,p.rows,p.addresses⟩
theorem scan_pos_bound (forward : Bool) {j n : ℕ} (h : j < n) : scanPos forward n j < n := by
  cases forward <;> simp [scanPos] <;> omega
theorem scan_coordinates_native {B n d k j : ℕ} (dir : Bool) (s : Env) (p : LevelParams B n d k s)
    (idx : s.vars "scanIndex"=j) (inside : j < n) :
    let i := scanPos dir n j
    ∃ t, Lax808846Proofs.Reasoning.Run B (scanCoordinates dir) s t 30 ∧ t.vars "scanPos"=i ∧
      t.vars "halfway"=midpoint k i ∧ t.vars "letterBase"=i*(d*d) ∧ t.vars "rowAddress"=tableOffset n d k i := by
  intro i
  have high : i < n := scan_pos_bound dir inside
  have budget := p.sums
  have cap := p.addresses
  have rows := p.rows
  have level := p.level
  have half : 2^k ≤ logCapacity n := Nat.pow_le_pow_right (by decide) level.le
  have full : 2^(k+1) ≤ logCapacity n := Nat.pow_le_pow_right (by decide) level
  have row : k*n+n ≤ (n.log2+1)*n := by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ level
  have index : (scanPosition dir).evalB B s=some i := by
    cases dir with
    | true => exact read_scalar idx (by omega)
    | false =>
      have nval := read_scalar p.text (show n < B by omega)
      have sub := evalB_bin (op := .sub) nval (evalB_lit (show 1 < B by omega)) (show n-1 < B by omega)
      exact evalB_bin (op := .sub) sub (read_scalar idx (show j < B by omega)) (show n-1-j < B by omega)
  have loc := Lax808846Proofs.Reasoning.Run.assign (x := "scanPos") index
  let u := s.setVar "scanPos" i
  have atI := read_scalar (show u.vars "scanPos"=i by simp [u]) (show i < B by omega)
  let W := 2^(k+1)
  have wide := read_scalar (show u.vars "blockWidth"=W from by simpa [u,W] using p.block) (show W < B by dsimp [W]; omega)
  have div := evalB_bin (op := .div) atI wide ((Nat.div_le_self ..).trans_lt (by omega : i < B))
  have left := Nat.div_mul_le_self i W
  have mul := evalB_bin (op := .mul) div wide (left.trans_lt (by omega : i < B))
  have mid := Lax808846Proofs.Reasoning.Run.assign (x := "halfway") (evalB_bin (op := .add) mul
    (read_scalar (show u.vars "halfWidth"=2^k from by simpa [u] using p.half) (show 2^k < B by omega))
    (show i/W*W+2^k < B by omega))
  let v := u.setVar "halfway" (midpoint k i)
  have fit := offset_fits (d := d) level high
  have sizeOne := offset_fits (d := d) (k := 0) (R := n.log2+1) (by omega) high
  simp only [tableOffset,Nat.zero_mul,Nat.zero_add] at sizeOne
  have letter := Lax808846Proofs.Reasoning.Run.assign (x := "letterBase") (evalB_bin (op := .mul)
    (read_scalar (show v.vars "scanPos"=i from by simp [v,u]) (show i < B by omega))
    (read_scalar (show v.vars "cells"=d*d from by simpa [v,u] using p.cells) p.square) (show i*(d*d) < B by omega))
  let z := v.setVar "letterBase" (i*(d*d))
  have address := evalB_bin (op := .add)
    (read_scalar (show z.vars "levelBase"=k*n from by simpa [z,v,u] using p.base) (show k*n < B by omega))
    (read_scalar (show z.vars "scanPos"=i from by simp [z,v,u]) (show i < B by omega)) (show k*n+i < B by omega)
  have last := Lax808846Proofs.Reasoning.Run.assign (x := "rowAddress") (evalB_bin (op := .mul) address
    (read_scalar (show z.vars "cells"=d*d from by simpa [z,v,u] using p.cells) p.square)
    (show (k*n+i)*(d*d) < B by dsimp [tableOffset] at fit; omega))
  exact ⟨_,(loc.seq (mid.seq (letter.seq last))).mono (by cases dir <;> decide),by simp [z,v,u],by simp [z,v],
    by simp [z],by simp [tableOffset]⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeRowUpdate
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
structure ScanBanks.Distinct (b : ScanBanks) : Prop where
  lu : b.letters≠b.acc
  lt' : b.letters≠b.tmp
  lo : b.letters≠b.out
  ua : b.unit≠b.acc
  ut : b.unit≠b.tmp
  uo : b.unit≠b.out
  at' : b.acc≠b.tmp
  ao : b.acc≠b.out
  to' : b.tmp≠b.out
def inHalf (forward : Bool) (mid pos : ℕ) : Prop :=
  if forward then mid ≤ pos else pos < mid
instance (forward : Bool) (mid pos : ℕ) : Decidable (inHalf forward mid pos) := by unfold inHalf; split <;> infer_instance
def rowValue {d : ℕ} (xs : List (BitMatrix d)) (dir : Bool) (k pos : ℕ) :=
  if dir then rightValue xs k pos else leftValue xs k pos
def carry {d : ℕ} (xs : List (BitMatrix d)) (dir : Bool) (k j : ℕ) :=
  if dir then rightValue xs k (j-1) else leftValue xs k (xs.length-j)
theorem first_carry {d : ℕ} (xs : List (BitMatrix d)) (dir : Bool) (k : ℕ) : carry xs dir k 0=1 := by
  cases dir with
  | false => simpa [carry] using end_left xs k
  | true =>
    have pos : 1 ≤ 2^k := by change 0 < 2^k; positivity
    simp [carry,rightValue,RangeProduct.midpoint,product,show 1-2^k=0 by omega]
theorem next_carry {d : ℕ} (xs : List (BitMatrix d)) (dir : Bool) (k j : ℕ) (inside : j < xs.length) :
    carry xs dir k (j+1)=rowValue xs dir k (scanPos dir xs.length j) := by
  cases dir <;> simp [carry,rowValue,scanPos,show xs.length-(j+1)=xs.length-1-j by omega]
theorem row_formula {d : ℕ} (xs : List (BitMatrix d)) (dir : Bool) (k j : ℕ) (inside : j < xs.length) :
    let i := scanPos dir xs.length j
    rowValue xs dir k i=if inHalf dir (midpoint k i) i then
      orderedProduct dir (carry xs dir k j) (xs.get ⟨i,scan_pos_bound dir inside⟩) else 1 := by
  intro i
  have letter : letterOrOne xs i=(xs.get ⟨i,scan_pos_bound dir inside⟩) := by
    have ok : i < xs.length := scan_pos_bound dir inside
    change xs[i]?.getD 1=xs[i]
    rw [List.getElem?_eq_getElem ok]; rfl
  cases dir with
  | false =>
    have next : i+1=xs.length-j := by dsimp [i,scanPos]; omega
    simpa only [rowValue,inHalf,orderedProduct,carry,Bool.false_eq_true,if_false,next,letter] using left_scan xs k i
  | true =>
    have val : letterOrOne xs j=xs.get ⟨j,inside⟩ := letter
    simpa only [rowValue,inHalf,orderedProduct,carry,if_true,show i=j from rfl,val] using right_scan xs k j
theorem update_native {B d pos mid offset : ℕ} (dir : Bool) (s : Env) (b : ScanBanks) (dif : b.Distinct)
    (cur A : BitMatrix d) (dim : s.vars "dim"=d) (len : s.vars "length"=d*d) (cells : s.vars "cells"=d*d)
    (whereAt : s.vars "scanPos"=pos) (boundary : s.vars "halfway"=mid) (base : s.vars "letterBase"=offset)
    (identity : Square s b.unit 0 (1 : BitMatrix d)) (acc : Square s b.acc 0 cur) (letter : Square s b.letters offset A)
    (pf : pos+1 < B) (mf : mid < B) (fit : offset+d*d < B) (df : d < B)
    (accRoom : d*d ≤ (s.arrs b.acc).length) (tempRoom : d*d ≤ (s.arrs b.tmp).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (updateCode dir b) s t (updateTime d) ∧
      Square t b.acc 0 (if inHalf dir mid pos then orderedProduct dir cur A else 1) := by
  have one : 1 < B := by omega
  have test : (halfGuard dir).evalB B s=some (decide (inHalf dir mid pos)) := by
    cases dir with
    | false => exact evalB_condLt (read_scalar whereAt (by omega)) (read_scalar boundary mf)
    | true =>
      have lt := evalB_condLt (read_scalar boundary mf) (evalB_bin (op := .add) (read_scalar whereAt (show pos < B by omega))
        (evalB_lit one) pf)
      simpa only [halfGuard,inHalf,if_true,Nat.lt_succ_iff,Bop.apply_add] using lt
  have gc : (halfGuard dir).size ≤ 5 := by cases dir <;> decide
  by_cases hit : inHalf dir mid pos
  · obtain ⟨u,mul,prod⟩ := scan_product_native dir s b.letters b.acc b.tmp cur A dif.lt' dif.at' dim cells base acc letter fit df one tempRoom
    have size : u.vars "length"=d*d := (mul.frame_var _ (by cases dir <;> change "length"∉(productAt "" "" "" (.lit 0) (.lit 0)).wvars <;> decide)).trans len
    obtain ⟨t,save,ans,_⟩ := copy_at u b.tmp b.acc (.lit 0) (.lit 0) _ dif.at'.symm size
      (evalB_lit (by omega : 0 < B)) (evalB_lit (by omega)) prod (by omega) (by omega) one
      (by rw [array_length mul]; simpa using accRoom)
    have yes := Lax808846Proofs.Reasoning.Run.ite_true (d := copyAt b.unit b.acc (.lit 0) (.lit 0))
      (by simpa only [hit,decide_true] using test) (mul.seq save)
    refine ⟨t,yes.mono ?_,by simpa [hit] using ans⟩
    change 1+(halfGuard dir).size+(((28*d+31)*(d*d)+12)+(1+1+8+16*(d*d))) ≤ _
    unfold updateTime; omega
  · obtain ⟨t,save,ans,_⟩ := copy_at s b.unit b.acc (.lit 0) (.lit 0) (1 : BitMatrix d) dif.ua len
      (evalB_lit (by omega : 0 < B)) (evalB_lit (by omega)) identity (by omega) (by omega) one (by simpa using accRoom)
    have no := Lax808846Proofs.Reasoning.Run.ite_false (c := multiplyAcc dir b) (by simpa only [hit,decide_false] using test) save
    refine ⟨t,no.mono ?_,by simpa [hit] using ans⟩
    change 1+(halfGuard dir).size+(1+1+8+16*(d*d)) ≤ _
    unfold updateTime; omega
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeRowMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
structure RowStorage {d : ℕ} (s : Env) (xs : List (BitMatrix d)) (b : ScanBanks) : Prop where
  identity : Square s b.unit 0 (1 : BitMatrix d)
  letter : ∀ i : Fin xs.length, Square s b.letters (i.val*(d*d)) xs[i.val]
  accRoom : d*d ≤ (s.arrs b.acc).length
  tmpRoom : d*d ≤ (s.arrs b.tmp).length
  outRoom : (xs.length.log2+1)*xs.length*(d*d) ≤ (s.arrs b.out).length
theorem RowStorage.copy {d B K : ℕ} {s t : Env} {xs : List (BitMatrix d)} {b : ScanBanks} {c : Com}
    (h : RowStorage s xs b) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (lu : b.unit∉c.warrs) (ll : b.letters∉c.warrs) : RowStorage t xs b :=
  ⟨h.identity.copy (run.frame_arr _ lu),fun i => (h.letter i).copy (run.frame_arr _ ll),
   by rw [array_length run]; exact h.accRoom,by rw [array_length run]; exact h.tmpRoom,by rw [array_length run]; exact h.outRoom⟩
theorem RowStorage.setVar {d : ℕ} {s : Env} {xs : List (BitMatrix d)} {b : ScanBanks} (h : RowStorage s xs b)
    (key : String) (v : ℕ) : RowStorage (s.setVar key v) xs b :=
  ⟨h.identity.copy rfl,fun i => (h.letter i).copy rfl,h.accRoom,h.tmpRoom,h.outRoom⟩
theorem row_step {B d k j : ℕ} (dir : Bool) (xs : List (BitMatrix d)) (s : Env) (b : ScanBanks) (dif : b.Distinct)
    (p : LevelParams B xs.length d k s) (mem : RowStorage s xs b) (idx : s.vars "scanIndex"=j) (inside : j < xs.length)
    (acc : Square s b.acc 0 (carry xs dir k j)) :
    let i := scanPos dir xs.length j
    let off := tableOffset xs.length d k i
    ∃ t, Lax808846Proofs.Reasoning.Run B (rowBody dir b) s t (rowStepTime d) ∧ Square t b.acc 0 (carry xs dir k (j+1)) ∧
      Square t b.out off (rowValue xs dir k i) ∧
      ∀ a, a < off ∨ off+d*d ≤ a → (t.arrs b.out)[a]?=(s.arrs b.out)[a]? := by
  intro i off
  have ok : i < xs.length := scan_pos_bound dir inside
  have lim := p.sums
  have cap := p.addresses
  have hRow := p.level
  have span : 2^k ≤ logCapacity xs.length := Nat.pow_le_pow_right (by decide) hRow.le
  have midFit : midpoint k i < B := by
    have ext := Nat.div_mul_le_self i (2^(k+1)); unfold RangeProduct.midpoint; omega
  have offFit : off+d*d ≤ (xs.length.log2+1)*xs.length*(d*d) := offset_fits hRow ok
  have letterFit := offset_fits (d := d) (k := 0) (R := xs.length.log2+1) (by omega) ok
  simp only [tableOffset,Nat.zero_mul,Nat.zero_add] at letterFit
  obtain ⟨u,loc,position,mid,base,address⟩ := scan_coordinates_native dir s p idx inside
  let empty := ScanBanks.mk "" "" "" "" ""
  have parr (name : String) := loc.frame_arr name (by change name∉([] : List String); simp)
  have var (x : String) (hx : x∉(scanCoordinates false).wvars) := loc.frame_var x hx
  obtain ⟨v,next,computed⟩ := update_native (pos := i) (mid := RangeProduct.midpoint k i) (offset := i*(d*d)) dir u b dif (carry xs dir k j) xs[i] ((var _ (by decide)).trans p.dim)
    ((var _ (by decide)).trans p.length) ((var _ (by decide)).trans p.cells) position mid base
    (mem.identity.copy (parr _)) (acc.copy (parr _)) ((mem.letter ⟨i,ok⟩).copy (parr _)) (by omega) midFit
    (by omega) p.dimension (by rw [parr]; exact mem.accRoom) (by rw [parr]; exact mem.tmpRoom)
  have active : Square v b.acc 0 (rowValue xs dir k i) := by rw [row_formula xs dir k j inside]; exact computed
  have untouched : b.out∉(updateCode dir b).warrs := by
    cases dir <;> change b.out∉[b.tmp,b.acc,b.acc] <;> simp [Ne.symm dif.to',Ne.symm dif.ao]
  have keep := (next.frame_arr _ untouched).trans (parr b.out)
  have frame (x : String) (hx : x∉(updateCode false empty).wvars) := next.frame_var x (by cases dir <;> exact hx)
  have address' := (frame _ (by decide)).trans address
  have length := (frame "length" (by decide)).trans ((var _ (by decide)).trans p.length)
  obtain ⟨t,save,table,rest⟩ := copy_at v b.acc b.out (.lit 0) (.var "rowAddress") _ dif.ao length
    (evalB_lit (by omega : 0 < B)) (read_scalar (by simpa using address') (show off < B by omega)) active
    (by simpa using p.square) (by omega) (by omega) (by rw [keep]; exact offFit.trans mem.outRoom)
  have after := active.copy (save.frame_arr b.acc (by change b.acc∉[b.out]; simp [dif.ao]))
  refine ⟨t,(loc.seq (next.seq save)).mono (by unfold rowStepTime; change 30+(updateTime d+(1+1+8+16*(d*d))) ≤ _; omega),?_,table,?_⟩
  · rw [next_carry xs dir k j inside]; exact after
  · intro a ha; rw [rest a ha,keep]
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeRowLoop
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
def rowBegin (n d k : ℕ) := k*n*(d*d)
theorem slot_before {u v d : ℕ} (order : u < v) : u*(d*d)+d*d ≤ v*(d*d) :=
  (Nat.succ_mul u (d*d)) ▸ Nat.mul_le_mul_right _ order
theorem scan_separate {i j n : ℕ} (dir : Bool) (lt : i < j) (fit : j < n) :
    scanPos dir n i≠scanPos dir n j := by cases dir <;> simp [scanPos] <;> omega
theorem Square.unchanged_outside {d offset target : ℕ} {A : BitMatrix d} {s t : Env} {bank : String}
    (h : Square s bank offset A) (outside : offset+d*d ≤ target ∨ target+d*d ≤ offset)
    (keep : ∀ u, u < target ∨ target+d*d ≤ u → (t.arrs bank)[u]?=(s.arrs bank)[u]?) : Square t bank offset A := by
  apply square_of_flat; intro i
  rw [keep _ (by have := i.isLt; omega)]
  exact h.flat i
theorem row_body_frame {B K : ℕ} {dir : Bool} {b : ScanBanks} {s t : Env}
    (run : Lax808846Proofs.Reasoning.Run B (rowBody dir b) s t K) (distinct : b.Distinct) :
    (∀ x, x∈["scanIndex","textSize","dim","length","cells","halfWidth","blockWidth","levelBase"] →
      t.vars x=s.vars x) ∧ b.letters∉(rowBody dir b).warrs ∧ b.unit∉(rowBody dir b).warrs := by
  refine ⟨?_,?_,?_⟩
  · intro x hit; apply run.frame_var
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases dir <;> change _∉(rowBody false ⟨"","","","",""⟩).wvars <;> decide
  · cases dir <;> change b.letters∉[b.tmp,b.acc,b.acc,b.out] <;> simp [distinct.lt',distinct.lu,distinct.lo]
  · cases dir <;> change b.unit∉[b.tmp,b.acc,b.acc,b.out] <;> simp [distinct.ut,distinct.ua,distinct.uo]
/-- The result bank may contain older rows. Every address outside the current
row agrees with its value on entry. -/
theorem row_native {B d k : ℕ} (dir : Bool) (xs : List (BitMatrix d)) (s : Env) (b : ScanBanks) (dif : b.Distinct)
    (p : LevelParams B xs.length d k s) (mem : RowStorage s xs b) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (runRow dir b) s t (rowTime d xs.length) ∧
      (∀ i : Fin xs.length, Square t b.out (tableOffset xs.length d k i.val) (rowValue xs dir k i.val)) ∧
      ∀ a, a < rowBegin xs.length d k ∨ rowBegin xs.length d (k+1) ≤ a → (t.arrs b.out)[a]?=(s.arrs b.out)[a]? := by
  let n := xs.length
  have budget := p.sums
  have nf : n < B := by dsimp [n]; omega
  obtain ⟨u,reset,identity,_⟩ := copy_at s b.unit b.acc (.lit 0) (.lit 0) (1 : BitMatrix d) dif.ua p.length
    (evalB_lit (by omega : 0 < B)) (evalB_lit (by omega)) mem.identity (by simpa using p.square) (by simpa using p.square)
    (by omega) (by simpa using mem.accRoom)
  let I j (v : Env) := v.vars "scanIndex"=j ∧ LevelParams B n d k v ∧ RowStorage v xs b ∧
    Square v b.acc 0 (carry xs dir k j) ∧
    (∀ m, m < j → Square v b.out (tableOffset n d k (scanPos dir n m)) (rowValue xs dir k (scanPos dir n m))) ∧
    ∀ a, a < rowBegin n d k ∨ rowBegin n d (k+1) ≤ a → (v.arrs b.out)[a]?=(s.arrs b.out)[a]?
  have p0 := p.frame reset (fun x hit => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> change _∉(copyAt "" "" (.lit 0) (.lit 0)).wvars <;> decide)
  have m0 := mem.copy reset (by change b.unit∉[b.acc]; simp [dif.ua]) (by change b.letters∉[b.acc]; simp [dif.lu])
  have a0 : Square u b.acc 0 (carry xs dir k 0) := by rw [first_carry]; exact identity
  have out0 := reset.frame_arr b.out (by change b.out∉[b.acc]; simp [Ne.symm dif.ao])
  have init : I 0 (u.setVar "scanIndex" 0) := ⟨by simp,p0.setScan _ _,m0.setVar _ _,a0.copy rfl,
    fun _ lt => (Nat.not_lt_zero _ lt).elim,fun a _ => congrArg (fun l : List ℕ => l[a]?) out0⟩
  have item j (inside : j < n) v (h : I j v) :
      ∃ t, Lax808846Proofs.Reasoning.Run B (rowBody dir b) v t (rowStepTime d) ∧
        t.vars "scanIndex"=j ∧ I (j+1) (t.setVar "scanIndex" (j+1)) := by
    obtain ⟨idx,params,storage,cur,prev,out⟩ := h
    let i := scanPos dir n j
    let off := tableOffset n d k i
    have high : i < n := scan_pos_bound dir inside
    obtain ⟨t,step,next,placed,kept⟩ := row_step dir xs v b dif params storage idx inside cur
    obtain ⟨vars,letters,unit⟩ := row_body_frame step dif
    have stay : LevelParams B n d k t :=
      ⟨(vars _ (by decide)).trans params.text,(vars _ (by decide)).trans params.dim,
       (vars _ (by decide)).trans params.length,(vars _ (by decide)).trans params.cells,
       (vars _ (by decide)).trans params.half,(vars _ (by decide)).trans params.block,
       (vars _ (by decide)).trans params.base,params.level,params.dimension,params.square,params.sums,params.rows,params.addresses⟩
    refine ⟨t,step,(vars _ (by decide)).trans idx,by simp,stay.setScan _ _,
      (storage.copy step unit letters).setVar _ _,next.copy rfl,?_,?_⟩
    · intro m bound
      by_cases eq : m=j
      · subst m; exact placed.copy rfl
      · have old := prev m (by omega)
        have ne := scan_separate dir (show m < j by omega) inside
        have disj : tableOffset n d k (scanPos dir n m)+d*d ≤ off ∨ off+d*d ≤ tableOffset n d k (scanPos dir n m) := by
          rcases lt_or_gt_of_ne ne with lt|lt
          · exact Or.inl (slot_before (Nat.add_lt_add_left lt (k*n)))
          · exact Or.inr (slot_before (Nat.add_lt_add_left lt (k*n)))
        exact (old.unchanged_outside disj kept).copy rfl
    · intro a ea
      have low : rowBegin n d k ≤ off := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
      have hi : off+d*d ≤ rowBegin n d (k+1) := by
        apply slot_before; rw [Nat.succ_mul]; omega
      have outside : a < off ∨ off+d*d ≤ a := by omega
      exact (kept a outside).trans (out a ea)
  obtain ⟨t,loop,last⟩ := for_range "scanIndex" "textSize" (rowBody dir b) I nf (fun _ _ h => ⟨h.1,h.2.1.text⟩) item u init
  refine ⟨t,(reset.seq loop).mono (by rfl),?_,last.2.2.2.2.2⟩
  intro i
  let j := scanPos dir n i.val
  have jn : j < n := scan_pos_bound dir i.isLt
  have same : scanPos dir n j=i.val := by cases dir <;> simp [j,scanPos] <;> have := i.isLt <;> change i.val < n at this <;> omega
  simpa only [same] using last.2.2.2.2.1 j jn
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeLevelMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def BuiltRows {d : ℕ} (dir : Bool) (xs : List (BitMatrix d)) (bank : String) (k : ℕ) (s : Env) : Prop :=
  ∀ l, l < k → ∀ i : Fin xs.length, Square s bank (tableOffset xs.length d l i.val) (rowValue xs dir l i.val)
theorem BuiltRows.copy {d k : ℕ} {dir : Bool} {xs : List (BitMatrix d)} {bank : String} {s t : Env}
    (rows : BuiltRows dir xs bank k s) (arr : t.arrs bank=s.arrs bank) : BuiltRows dir xs bank k t :=
  fun l hl i => (rows l hl i).copy arr
theorem extend_rows {B d k : ℕ} (dir : Bool) (xs : List (BitMatrix d)) (s : Env) (b : ScanBanks) (dif : b.Distinct)
    (p : LevelParams B xs.length d k s) (mem : RowStorage s xs b) (prev : BuiltRows dir xs b.out k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (runRow dir b) s t (rowTime d xs.length) ∧ BuiltRows dir xs b.out (k+1) t := by
  obtain ⟨t,loop,last,keep⟩ := row_native dir xs s b dif p mem
  refine ⟨t,loop,?_⟩
  intro l hl i
  by_cases eq : l=k
  · subst l; exact last i
  · have lt : l < k := by omega
    have a := prev l lt i
    apply square_of_flat; intro j
    have fit := offset_fits (d := d) lt i.isLt
    rw [keep _ (Or.inl (by change _ < k*xs.length*(d*d); have := j.isLt; omega))]
    exact a.flat j
theorem row_arrays {B K : ℕ} {dir : Bool} {b : ScanBanks} {s t : Env}
    (r : Lax808846Proofs.Reasoning.Run B (runRow dir b) s t K) (x : String) (a : x≠b.acc) (p : x≠b.tmp) (o : x≠b.out) :
    t.arrs x=s.arrs x := r.frame_arr x (by cases dir <;> change x∉[b.acc,b.tmp,b.acc,b.acc,b.out] <;> simp [a,p,o])
theorem RowStorage.afterRow {d B K : ℕ} {xs : List (BitMatrix d)} {b c : ScanBanks} {s t : Env} {dir : Bool}
    (m : RowStorage s xs c) (r : Lax808846Proofs.Reasoning.Run B (runRow dir b) s t K)
    (lu : c.unit≠b.acc ∧ c.unit≠b.tmp ∧ c.unit≠b.out)
    (ll : c.letters≠b.acc ∧ c.letters≠b.tmp ∧ c.letters≠b.out) : RowStorage t xs c :=
  ⟨m.identity.copy (row_arrays r _ lu.1 lu.2.1 lu.2.2),fun i => (m.letter i).copy (row_arrays r _ ll.1 ll.2.1 ll.2.2),
   by rw [array_length r]; exact m.accRoom,by rw [array_length r]; exact m.tmpRoom,by rw [array_length r]; exact m.outRoom⟩
theorem row_pair_native {B d k : ℕ} (xs : List (BitMatrix d)) (s : Env) (b : RangeBanks) (acc tmp : String)
    (distinct : ∀ dir, (makeScan b acc tmp dir).Distinct) (apart : b.left≠b.right)
    (p : LevelParams B xs.length d k s) (storage : ∀ dir, RowStorage s xs (makeScan b acc tmp dir))
    (left : BuiltRows false xs b.left k s) (right : BuiltRows true xs b.right k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (rowPair b acc tmp) s t (2*rowTime d xs.length) ∧
      BuiltRows false xs b.left (k+1) t ∧ BuiltRows true xs b.right (k+1) t := by
  let L := makeScan b acc tmp false
  let R := makeScan b acc tmp true
  obtain ⟨u,first,leftDone⟩ := extend_rows false xs s L (distinct false) p (storage false) left
  have ps : LevelParams B xs.length d k u := p.frame first (fun x h => by
    change x∉(runRow false ⟨"","","","",""⟩).wvars
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ms : RowStorage u xs R := (storage true).afterRow first
    ⟨(distinct false).ua,(distinct false).ut,(distinct false).uo⟩ ⟨(distinct false).lu,(distinct false).lt',(distinct false).lo⟩
  have prev := right.copy (row_arrays first b.right (Ne.symm (distinct true).ao) (Ne.symm (distinct true).to') apart.symm)
  obtain ⟨t,second,rightDone⟩ := extend_rows true xs u R (distinct true) ps ms prev
  exact ⟨t,(first.seq second).mono (by omega),
    leftDone.copy (row_arrays second b.left (Ne.symm (distinct false).ao) (Ne.symm (distinct false).to') apart),rightDone⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.RangeBuildMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure BuildInputs {d : ℕ} (xs : List (BitMatrix d)) (b : RangeBanks) (acc tmp : String) (s : Env) : Prop where
  text : s.vars "textSize"=xs.length
  dim : s.vars "dim"=d
  cells : s.vars "cells"=d*d
  length : s.vars "length"=d*d
  store : ∀ dir, RowStorage s xs (makeScan b acc tmp dir)
theorem BuildInputs.setLevel {d : ℕ} {s : Env} {xs : List (BitMatrix d)} {b : RangeBanks} {acc tmp : String}
    (p : BuildInputs xs b acc tmp s) (i : ℕ) : BuildInputs xs b acc tmp (s.setVar "rangeLevel" i) :=
  ⟨by simpa using p.text,by simpa using p.dim,by simpa using p.cells,by simpa using p.length,fun dir => (p.store dir).setVar _ _⟩
theorem one_level_native {B d k : ℕ} (xs : List (BitMatrix d)) (b : RangeBanks) (acc tmp : String) (s : Env)
    (params : BuildInputs xs b acc tmp s) (lim : TableLimits B xs.length d)
    (distinct : ∀ dir, (makeScan b acc tmp dir).Distinct) (apart : b.left≠b.right)
    (level : s.vars "rangeLevel"=k) (half : s.vars "halfWidth"=2^k) (small : k < xs.length.log2+1)
    (left : BuiltRows false xs b.left k s) (right : BuiltRows true xs b.right k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (buildBody b acc tmp) s t (buildStepTime d xs.length) ∧
      t.vars "halfWidth"=2^(k+1) ∧ BuiltRows false xs b.left (k+1) t ∧ BuiltRows true xs b.right (k+1) t := by
  let n := xs.length
  have wide := lim.wide
  have rows := lim.rows
  have lg := Nat.log2_le_self xs.length
  have powFit : 2^k ≤ logCapacity xs.length := Nat.pow_le_pow_right (by decide) small.le
  have step := read_scalar half (show 2^k < B by omega)
  have twice := Lax808846Proofs.Reasoning.Run.assign (x := "blockWidth") (evalB_bin (op := .add) step step (show 2^k+2^k < B by omega))
  have eq : 2^k+2^k=2^(k+1) := by rw [pow_succ]; omega
  let u := s.setVar "blockWidth" (2^k+2^k)
  have rowFit := Nat.mul_le_mul_right xs.length small.le
  have base := Lax808846Proofs.Reasoning.Run.assign (x := "levelBase") (evalB_bin (op := .mul)
    (read_scalar (show u.vars "rangeLevel"=k by simpa [u] using level) (show k < B by omega))
    (read_scalar (show u.vars "textSize"=xs.length by simpa [u] using params.text) (show xs.length < B by omega)) (show k*xs.length < B by omega))
  let v := u.setVar "levelBase" (k*xs.length)
  have p : LevelParams B n d k v :=
    ⟨by simpa [v,u,n] using params.text,by simpa [v,u] using params.dim,by simpa [v,u] using params.length,
     by simpa [v,u] using params.cells,by simpa [v,u] using half,by simp [v,u,eq],by simp [v,n],small,lim.dim,lim.square,lim.wide,lim.rows,lim.space⟩
  obtain ⟨z,pair,x,y⟩ := row_pair_native xs v b acc tmp distinct apart p (fun dir => ((params.store dir).setVar _ _).setVar _ _)
    (left.copy rfl) (right.copy rfl)
  have power := (pair.frame_var "blockWidth" (by change "blockWidth"∉(rowPair ⟨"","","",""⟩ "" "").wvars; decide)).trans p.block
  have larger : 2^(k+1) ≤ logCapacity xs.length := Nat.pow_le_pow_right (by decide) small
  have next := Lax808846Proofs.Reasoning.Run.assign (x := "halfWidth") (read_scalar power (show 2^(k+1) < B by omega))
  exact ⟨_,((twice.seq base).seq (pair.seq next)).mono (by change (4+4)+(2*rowTime d xs.length+2) ≤ _; unfold buildStepTime; omega),
    by simp,x.copy rfl,y.copy rfl⟩
theorem build_index_native {B d : ℕ} (xs : List (BitMatrix d)) (b : RangeBanks) (acc tmp : String) (s : Env)
    (params : BuildInputs xs b acc tmp s) (lim : TableLimits B xs.length d)
    (distinct : ∀ dir, (makeScan b acc tmp dir).Distinct) (apart : b.left≠b.right)
    (logs : Window s "logs" (logCapacity xs.length) (fun i => i.val.log2)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (buildIndex b acc tmp) s t (buildTime d xs.length) ∧ RangeTables t xs b := by
  let n := xs.length
  let levels := n.log2+1
  have wide := lim.wide
  have lg := Nat.log2_le_self xs.length
  have side : xs.length < logCapacity xs.length := Nat.lt_log2_self
  have below : xs.length < B := by omega
  have count := evalB_get (read_scalar params.text below) (logs.get ⟨xs.length,side⟩) (lg.trans_lt below)
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "rangeLevels") (evalB_bin (op := .add) count (evalB_lit (show 1 < B by omega))
    (show xs.length.log2+1 < B by omega))
  let u := s.setVar "rangeLevels" levels
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "halfWidth") (evalB_lit (σ := u) (by omega : 1 < B))
  let v := u.setVar "halfWidth" 1
  let I k (z : Env) := z.vars "rangeLevel"=k ∧ z.vars "rangeLevels"=levels ∧ z.vars "halfWidth"=2^k ∧
    BuildInputs xs b acc tmp z ∧ BuiltRows false xs b.left k z ∧ BuiltRows true xs b.right k z
  have ready : BuildInputs xs b acc tmp v :=
    ⟨by simpa [v,u] using params.text,by simpa [v,u] using params.dim,by simpa [v,u] using params.cells,
     by simpa [v,u] using params.length,fun dir => ((params.store dir).setVar _ _).setVar _ _⟩
  have init : I 0 (v.setVar "rangeLevel" 0) := ⟨by simp,by simp [v,u],by simp [v],ready.setLevel 0,
    fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let dummy := buildBody ⟨"","","",""⟩ "" ""
  have item k (hk : k < levels) z (inv : I k z) :
      ∃ t, Lax808846Proofs.Reasoning.Run B (buildBody b acc tmp) z t (buildStepTime d n) ∧
        t.vars "rangeLevel"=k ∧ I (k+1) (t.setVar "rangeLevel" (k+1)) := by
    obtain ⟨ix,top,half,p,left,right⟩ := inv
    obtain ⟨t,run,next,leftDone,rightDone⟩ := one_level_native xs b acc tmp z p lim distinct apart ix half hk left right
    have var (x : String) (h : x∉dummy.wvars) := run.frame_var x h
    have no (dir : Bool) (a : String) (ha : a≠acc ∧ a≠tmp ∧ a≠b.left ∧ a≠b.right) :
        a∉(buildBody b acc tmp).warrs := by
      change a∉[acc,tmp,acc,acc,b.left,acc,tmp,acc,acc,b.right]; simp [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2]
    have keep : BuildInputs xs b acc tmp t := ⟨(var _ (by decide)).trans p.text,(var _ (by decide)).trans p.dim,
      (var _ (by decide)).trans p.cells,(var _ (by decide)).trans p.length,fun dir => (p.store dir).copy run
        (no dir b.unit ⟨(distinct false).ua,(distinct false).ut,(distinct false).uo,(distinct true).uo⟩)
        (no dir b.letters ⟨(distinct false).lu,(distinct false).lt',(distinct false).lo,(distinct true).lo⟩)⟩
    exact ⟨t,run,(var _ (by decide)).trans ix,by simp,by simpa using (var _ (by decide)).trans top,
      by simpa using next,keep.setLevel _,leftDone.copy rfl,rightDone.copy rfl⟩
  obtain ⟨t,run,last⟩ := for_range "rangeLevel" "rangeLevels" (buildBody b acc tmp) I (by dsimp [levels,n]; omega)
    (fun _ _ h => ⟨h.1,h.2.1⟩) item v init
  obtain ⟨_,_,_,endParams,left,right⟩ := last
  exact ⟨t,(set.seq (first.seq run)).mono (by change 5+(2+((buildStepTime d n+8)*levels+6)) ≤ _; unfold buildTime; dsimp [levels,n]; omega),
    (endParams.store false).identity,(endParams.store false).letter,left,right⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.PatternPreparation
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Functional
structure PatternNames (b : RangeBanks) (acc tmp nulls : String) : Prop where
  scans : ∀ dir, (makeScan b acc tmp dir).Distinct
  lr : b.left≠b.right
  lu : b.letters≠b.unit
  protectedBanks : ∀ a∈["returnWords","letters","logs"], a∉[nulls,b.letters,b.unit,b.left,b.right,acc,tmp]
  nullsFree : nulls∉[b.letters,b.unit,b.left,b.right,acc,tmp]
theorem indexed_pattern_native {B q off : ℕ} (r : Reg q) (w : Word q) (s : Env) (b : RangeBanks) (acc tmp nulls : String)
    (names : PatternNames b acc tmp nulls) (pattern : PatternAt s off r) (ptr : s.vars "patternPtr"=off) (textSize : s.vars "textSize"=w.length)
    (text : Window s "letters" w.length (fun i => w[i.val].val)) (logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2))
    (lim : TableLimits B w.length (positions r).length) (qFit : q < B) (packed : off+(patternWords r).length < B)
    (room : ∀ name, let d := (positions r).length; (w.length.log2+1)*w.length*(d*d)+d*d+d ≤ (s.arrs name).length) :
    let d := (positions r).length
    let row := w.map (BitMatrix.letterBits r)
    ∃ t, Lax808846Proofs.Reasoning.Run B (indexedPattern q b acc tmp nulls) s t (patternIndexTime d w.length) ∧
      RangeTables t row b ∧ Window t nulls d (fun i => (continuation r i).matchEpsilon.toNat) ∧
      t.vars "nextPatternPtr"=off+(patternWords r).length := by
  intro d row
  have rs : row.length=w.length := by simp [row]
  have wide := lim.wide
  have cap : (w.length.log2+1)*w.length*(d*d) < B := lim.space
  have roomD (a : String) : (w.length.log2+1)*w.length*(d*d)+d*d+d ≤ (s.arrs a).length := room a
  have one : 1 < B := by omega
  have nonzero : 0 < d := by simp [d,positions]
  have dpos : 0 < d*d := Nat.mul_pos nonzero nonzero
  have total : w.length*(d*d) ≤ (w.length.log2+1)*w.length*(d*d) := by
    apply Nat.mul_le_mul_right; rw [Nat.succ_mul]; omega
  have words : (patternWords r).length=1+d+q*(d*d) := pattern_words_length r
  have externalName (name : String) (h : name∈["returnWords","letters","logs"]) := names.protectedBanks name h
  have ret := externalName "returnWords" (by decide)
  have wordBank := externalName "letters" (by decide)
  have logBank := externalName "logs" (by decide)
  have nullFree := names.nullsFree
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ret wordBank logBank nullFree
  obtain ⟨u,header,dim,cells,length,base,next⟩ := read_header_native s r pattern ptr qFit packed lim.square
  have same (a : String) := header.frame_arr a (by change a∉([] : List String); simp)
  have ptr' := (header.frame_var "patternPtr" (by change "patternPtr"∉(readHeader 0).wvars; decide)).trans ptr
  obtain ⟨v,copy,eps⟩ := nullable_native u r nulls ret.1 (pattern.copy (same _)) dim ptr' packed
    (by rw [same]; have := roomD nulls; omega)
  have prep := header.seq copy
  have frames (name : String) (ne : name≠nulls) := prep.frame_arr name (by change name∉[nulls]; simp [ne])
  have vc (name : String) (h : name∉(copyNullable "").wvars) := copy.frame_var name h
  have tv := (prep.frame_var "textSize" (by change "textSize"∉(Com.seq (readHeader 0) (copyNullable "")).wvars; decide)).trans textSize
  have ready := pattern.copy (frames "returnWords" ret.1)
  obtain ⟨z,expand,size,letters⟩ := expand_native (d := d) (base := off+1+d) w (BitMatrix.letterBits r) v "returnWords" b.letters ret.2.1 wordBank.2.1
    ((vc _ (by decide)).trans cells) tv ((vc _ (by decide)).trans base) (text.copy (frames _ wordBank.1)) ready.edge dpos
    (by omega) lim.square (total.trans_lt cap) qFit (by rw [words] at packed; omega) one (by rw [array_length prep]; exact total.trans (by have := roomD b.letters; omega))
  have clear := Lax808846Proofs.Reasoning.Run.assign (x := "targetPtr") (evalB_lit (σ := z) (by omega : 0 < B))
  let a := z.setVar "targetPtr" 0
  have pre := prep.seq (expand.seq clear)
  have dim' := (expand.frame_var "dim" (by change "dim"∉(expandText "" "").wvars; decide)).trans ((vc _ (by decide)).trans dim)
  obtain ⟨g,unit,ident⟩ := identity_native (b := 0) (n := d) a b.unit (by simpa [a] using size) (by simpa [a] using dim') (by simp [a]) lim.dim
    (by simpa using lim.square) one (by rw [array_length pre]; have := roomD b.unit; omega)
  have built := pre.seq unit
  have keep (name : String) (h : name∉[nulls,b.letters,b.unit]) := built.frame_arr name h
  have caps (name : String) : (w.length.log2+1)*w.length*(d*d)+d*d+d ≤ (g.arrs name).length := by
    rw [array_length built]; exact room name
  have letter (i : Fin row.length) : Square g b.letters (i.val*(d*d)) row[i.val] := by
    let j : Fin w.length := ⟨i.val,by rw [←rs]; exact i.isLt⟩
    have eq : row[i.val]=BitMatrix.letterBits r w[j.val] := by simp [row,j]
    rw [eq]; exact (letters j).copy (unit.frame_arr _ (by change b.letters∉[b.unit]; simp [names.lu]))
  have inputs : BuildInputs row b acc tmp g := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [rs]; exact (built.frame_var "textSize" (by change "textSize"∉(((((readHeader 0).seq (copyNullable "")).seq
        ((expandText "" "").seq (.assign "targetPtr" (.lit 0)))).seq (identityCode ""))).wvars; decide)).trans textSize
    · exact (unit.frame_var _ (by change "dim"∉(identityCode "").wvars; decide)).trans (by simpa [a] using dim')
    · have prev := (expand.frame_var "cells" (by change "cells"∉(expandText "" "").wvars; decide)).trans ((vc _ (by decide)).trans cells)
      exact (unit.frame_var _ (by change "cells"∉(identityCode "").wvars; decide)).trans (by simpa [a] using prev)
    · exact (unit.frame_var _ (by change "length"∉(identityCode "").wvars; decide)).trans (by simpa [a] using size)
    · intro dir
      exact ⟨ident,letter,by change d*d ≤ (g.arrs acc).length; have := caps acc; omega,by change d*d ≤ (g.arrs tmp).length; have := caps tmp; omega,by change (row.length.log2+1)*row.length*(d*d) ≤ _; rw [rs]; have := caps (makeScan b acc tmp dir).out; omega⟩
  have logTable : Window g "logs" (logCapacity row.length) (fun i => i.val.log2) := by
    rw [rs]; exact logs.copy (keep _ (by simp [logBank.1,logBank.2.1,logBank.2.2.1]))
  obtain ⟨t,index,table⟩ := build_index_native row b acc tmp g inputs (by rw [rs]; exact lim) names.scans names.lr logTable
  have after := expand.seq (clear.seq (unit.seq index))
  have still := after.frame_arr nulls (by
    change nulls∉[b.letters,b.unit,acc,tmp,acc,acc,b.left,acc,tmp,acc,acc,b.right]; simp [nullFree.1,nullFree.2.1,nullFree.2.2.1,
      nullFree.2.2.2.1,nullFree.2.2.2.2.1,nullFree.2.2.2.2.2])
  have tail := copy.seq after
  have last := (tail.frame_var "nextPatternPtr" (by
    change "nextPatternPtr"∉((copyNullable "").seq ((expandText "" "").seq ((Com.assign "targetPtr" (.lit 0)).seq
      ((identityCode "").seq (buildIndex ⟨"","","",""⟩ "" ""))))).wvars; decide)).trans next
  exact ⟨t,(header.seq tail).mono (by simp only [patternIndexTime,rs,d,Lax808846Proofs.Imp.Expr.size]; omega),table,eps.copy still,last⟩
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
end MatrixRangeIndex
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.NativeRangeAccess
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
structure Indexed {q : ℕ} (s : Env) (r : Reg q) (w : Word q) (p : PatternPort) : Prop where
  width : s.vars p.width=(positions r).length
  ranges : RangeTables s (w.map (BitMatrix.letterBits r)) p.banks
  final : Window s p.nulls (positions r).length (fun i => (continuation r i).matchEpsilon.toNat)
def portBanks (p : PatternPort) := [p.banks.unit,p.banks.letters,p.banks.left,p.banks.right,p.nulls]
theorem Indexed.copy {q : ℕ} {s t : Env} {r : Reg q} {w : Word q} {p : PatternPort} (v : Indexed s r w p)
    (reg : t.vars p.width=s.vars p.width) (mem : ∀ x∈portBanks p,t.arrs x=s.arrs x) : Indexed t r w p :=
  ⟨reg.trans v.width,v.ranges.copy (fun x hx => mem x (by simp only [portBanks,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)),
   v.final.copy (mem _ (by simp [portBanks]))⟩
theorem direct_suffix {q : ℕ} (r : Reg q) (w : Word q) (i : ℕ) :
    (directIndex r w).fetch i w.length=(directIndex r w).fetch i (w.length-i) := by
  let row := w.map (BitMatrix.letterBits r)
  change ((row.drop i).take w.length).prod=((row.drop i).take (w.length-i)).prod
  have len : (row.drop i).length=w.length-i := by simp [row]
  rw [List.take_of_length_le (by rw [len]; omega),List.take_of_length_le (by rw [len])]
theorem fetch_native {B q a b : ℕ} (r : Reg q) (w : Word q) (p : PatternPort) (beginKey endKey dst : String) (s : Env)
    (index : Indexed s r w p) (text : s.vars "textSize"=w.length)
    (logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2)) (lim : TableLimits B w.length (positions r).length)
    (start : s.vars beginKey=a) (stop : s.vars endKey=b) (order : a ≤ b) (inside : b ≤ w.length)
    (wstart : p.width≠"rangeStart") (wstop : p.width≠"rangeStop") (endName : endKey≠"rangeStart")
    (other : dst∉portBanks p) (room : (positions r).length*(positions r).length ≤ (s.arrs dst).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (fetchInterval p beginKey endKey dst) s t (queryTime (positions r).length+12) ∧
      Square t dst 0 ((directIndex r w).fetch a (b-a)) := by
  let d := (positions r).length
  let row := w.map (BitMatrix.letterBits r)
  have wide := lim.wide
  have seg := Lax808846Proofs.Reasoning.Run.assign (x := "rangeStart") (read_scalar start (show a < B by omega))
  let u := s.setVar "rangeStart" a
  have endPt := Lax808846Proofs.Reasoning.Run.assign (x := "rangeStop") (read_scalar
    (show u.vars endKey=b by simpa [u,Env.setVar,endName] using stop) (show b < B by omega))
  let v := u.setVar "rangeStop" b
  have dim := Lax808846Proofs.Reasoning.Run.assign (x := "dim") (read_scalar
    (show v.vars p.width=d by simpa [v,u,d,Env.setVar,wstart,wstop] using index.width) lim.dim)
  let z := v.setVar "dim" d
  have rv := read_scalar (show z.vars "dim"=d by simp [z]) lim.dim
  have cells := Lax808846Proofs.Reasoning.Run.assign (x := "cells") (evalB_bin (op := .mul) rv rv lim.square)
  let c := z.setVar "cells" (d*d)
  have length := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar (show c.vars "cells"=d*d by simp [c]) lim.square)
  let g := c.setVar "length" (d*d)
  have rs : row.length=w.length := by simp [row]
  have space : RangeSpace B row.length d g := by
    rw [rs]; exact ⟨by simpa [g,c,z,v,u] using text,by simp [g,c,z],by simp [g,c],by simp [g],logs.copy rfl,
      by omega,lim.dim,lim.square,lim.space,lim.rows,by have := log_capacity_le w.length; omega,by omega⟩
  have safe : dst∉[p.banks.unit,p.banks.letters,p.banks.left,p.banks.right] := by
    simp only [portBanks,List.mem_cons,List.not_mem_nil,or_false,not_or] at other ⊢
    exact ⟨other.1,other.2.1,other.2.2.1,other.2.2.2.1⟩
  obtain ⟨t,go,ans⟩ := range_query_native row g p.banks dst (index.ranges.copy (fun _ _ => rfl)) space safe
    (by simp [g,c,z,v,u]) (by simp [g,c,z,v]) order (rs ▸ inside) room
  exact ⟨t,(seg.seq (endPt.seq ((dim.seq (cells.seq length)).seq go))).mono (by change 2+(2+(2+(4+2)+queryTime d)) ≤ queryTime d+12; omega),ans⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.PatternSlots
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Functional
theorem installation_arrays {q B K : ℕ} {s t : Env} {p : PatternPort} (run : Lax808846Proofs.Reasoning.Run B (installPort q p) s t K)
    (a : String) (free : a∉portBanks p) (h : a≠"rangeAcc") (h' : a≠"rangeScratch") : t.arrs a=s.arrs a := by
  simp only [portBanks,List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  exact run.frame_arr a (by
    change a∉[p.nulls,p.banks.letters,p.banks.unit,"rangeAcc","rangeScratch","rangeAcc","rangeAcc",p.banks.left,
      "rangeAcc","rangeScratch","rangeAcc","rangeAcc",p.banks.right]
    simp [h,h',free.1,free.2.1,free.2.2.1,free.2.2.2.1,free.2.2.2.2])
theorem install_native {B q off : ℕ} (r : Reg q) (w : Word q) (s : Env) (p : PatternPort)
    (names : PatternNames p.banks "rangeAcc" "rangeScratch" p.nulls) (reg : p.width≠"patternPtr") (nextReg : p.width≠"nextPatternPtr")
    (pattern : PatternAt s off r) (ptr : s.vars "patternPtr"=off) (textSize : s.vars "textSize"=w.length)
    (text : Window s "letters" w.length (fun i => w[i.val].val)) (logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2))
    (lim : TableLimits B w.length (positions r).length) (qFit : q < B) (packed : off+(patternWords r).length < B)
    (room : ∀ name, let d := (positions r).length; (w.length.log2+1)*w.length*(d*d)+d*d+d ≤ (s.arrs name).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (installPort q p) s t (installationTime (positions r).length w.length) ∧
      Indexed t r w p ∧ t.vars "patternPtr"=off+(patternWords r).length := by
  obtain ⟨u,run,tab,flags,next⟩ := indexed_pattern_native r w s p.banks "rangeAcc" "rangeScratch" p.nulls names pattern ptr textSize
    text logs lim qFit packed room
  let dummy := indexedPattern 0 ⟨"","","",""⟩ "" "" ""
  have src := (run.frame_var "patternPtr" (by change "patternPtr"∉dummy.wvars; decide)).trans ptr
  have keep := names.protectedBanks "returnWords" (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
  have data := run.frame_arr "returnWords" (by
    change "returnWords"∉[p.nulls,p.banks.letters,p.banks.unit,"rangeAcc","rangeScratch","rangeAcc","rangeAcc",p.banks.left,
      "rangeAcc","rangeScratch","rangeAcc","rangeAcc",p.banks.right]
    simp [keep.1,keep.2.1,keep.2.2.1,keep.2.2.2.1,keep.2.2.2.2.1])
  have set := Lax808846Proofs.Reasoning.Run.assign (x := p.width) (evalB_get (read_scalar src (show off < B by omega))
    (by rw [data]; exact pattern.header) lim.dim)
  let v := u.setVar p.width (positions r).length
  have advance := Lax808846Proofs.Reasoning.Run.assign (x := "patternPtr") (read_scalar
    (show v.vars "nextPatternPtr"=off+(patternWords r).length by simpa [v,Env.setVar,nextReg.symm] using next) packed)
  exact ⟨_,(run.seq (set.seq advance)).mono (by change _+(3+2) ≤ _; rfl),
    ⟨by simp [v,Env.setVar,reg],tab.copy (fun _ _ => rfl),flags.copy rfl⟩,by simp⟩
theorem pattern_inside {q : ℕ} {s : Env} {all : List ℕ} (data : Window s "returnWords" all.length (fun i => all[i.val]))
    (r : Reg q) (pre tail : List ℕ) (eq : all=pre++patternWords r++tail) : PatternAt s pre.length r := by
  have get := window_slice data pre (patternWords r) tail eq
  refine ⟨by simpa using get 0 _ (table_header r),?_,?_⟩
  · intro i; simpa only [Nat.add_assoc] using get _ _ (table_nullable r i)
  · intro a; constructor; intro i j
    simpa only [BitMatrix.letterBits,BitMatrix.bit_ofFn,Nat.add_assoc] using get _ _ (table_edge r a i j)
def selectedPorts := [xPort,yPort,zPort]
theorem port_names (p : PatternPort) (hit : p∈selectedPorts) : PatternNames p.banks "rangeAcc" "rangeScratch" p.nulls := by
  simp only [selectedPorts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl <;> constructor
  all_goals first | (intro dir; cases dir <;> constructor <;> decide) | decide
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.TriplePatternMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Functional
def independentPorts (p other : PatternPort) : Bool :=
  decide (p.width∉(installPort 0 other).wvars) &&
    (portBanks p).all (fun a => decide (a∉portBanks other ∧ a≠"rangeAcc" ∧ a≠"rangeScratch"))
theorem Indexed.after_install {q B K : ℕ} {s t : Env} {w : Word q} {r : Reg q} {p other : PatternPort}
    (idx : Indexed s r w p) (run : Lax808846Proofs.Reasoning.Run B (installPort q other) s t K) (free : independentPorts p other=true) :
    Indexed t r w p := by
  rw [independentPorts,Bool.and_eq_true] at free
  obtain ⟨v,m⟩ := free
  refine idx.copy (run.frame_var _ (show p.width∉(installPort 0 other).wvars from of_decide_eq_true v)) ?_
  intro a ha
  obtain ⟨a1,a2,a3⟩ := of_decide_eq_true (List.all_eq_true.mp m a ha)
  exact installation_arrays run a a1 a2 a3
structure TripleIndex {q : ℕ} (s : Env) (x y z : Reg q) (w : Word q) : Prop where
  first : Indexed s x w xPort
  middle : Indexed s y w yPort
  last : Indexed s z w zPort
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.WordSelection
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
namespace WordSelection
def eval (B : ℕ) (s : Env) : WordSelection → Option ℕ
  | .value e => e.evalB B s
  | .branch c l r => do
    let yes ← c.evalB B s
    if yes then l.eval B s else r.eval B s
def time : WordSelection → ℕ
  | .value e => 1+e.size
  | .branch c l r => 1+c.size+max l.time r.time
theorem written {B v : ℕ} (s : Env) (x : String) (e : WordSelection) (h : e.eval B s=some v) :
    Lax808846Proofs.Reasoning.Run B (write x e) s (s.setVar x v) e.time := by
  induction e with
  | value e => exact Lax808846Proofs.Reasoning.Run.assign h
  | branch c l r il ir =>
    cases check : c.evalB B s with
    | none => simp [eval,check] at h
    | some b =>
      cases b with
      | false =>
        have sub := ir (by simpa [eval,check] using h)
        exact (Lax808846Proofs.Reasoning.Run.ite_false check sub).mono (Nat.add_le_add_left (Nat.le_max_right ..) _)
      | true =>
        have sub := il (by simpa [eval,check] using h)
        exact (Lax808846Proofs.Reasoning.Run.ite_true check sub).mono (Nat.add_le_add_left (Nat.le_max_left ..) _)
end WordSelection
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.MaximalLocalPowers
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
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
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PrimitiveSquares
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
/-- A larger square beginning at the same position imposes its excess root
length as a period on the smaller root. -/
theorem square_excess_period {u v : List α} (small : u.length ≤ v.length)
    (prefixes : u++u <+: v++v) : u.HasPeriod (v.length-u.length) := by
  have per : (v++v).HasPeriod v.length := by
    simpa [copies_succ] using copies_period v 2
  have h := List.hasPeriod_iff_getElem?.mp (per.infix prefixes.isInfix)
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  have h₁ : i < u.length := by omega
  have h₂ : i < (u++u).length-v.length := by simp only [List.length_append]; omega
  have eq := h i h₂
  rw [List.getElem?_append_left h₁,List.getElem?_append_right (by omega : u.length ≤ i+v.length)] at eq
  simpa only [show i+v.length-u.length=i+(v.length-u.length) by omega] using eq
private theorem prefix_letter {u v : List α} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v[i]? = u[i]? := (List.prefix_iff_getElem?.mp h i hi).trans (List.getElem?_eq_getElem hi).symm
private theorem extend_period {u v : List α} {e g : ℕ} (huv : u <+: v)
    (pe : v.HasPeriod e) (pg : u.HasPeriod g) (he : e ≤ u.length) (ep : 0 < e)
    (gp : 0 < g) (dvd : g∣e) : v.HasPeriod g := by
  apply List.hasPeriod_iff_forall_getElem?_mod.mpr
  intro i hi
  have he' := (Nat.mod_lt i ep).trans_le he
  have hg' := (Nat.mod_lt i gp).trans_le ((Nat.le_of_dvd ep dvd).trans he)
  calc
    v[i]? = v[i%e]? := (pe.getElem?_mod e i v hi).symm
    _ = u[i%e]? := prefix_letter huv he'
    _ = u[i%g]? := by
      rw [←pg.getElem?_mod g (i%e) u he',Nat.mod_mod_of_dvd _ dvd]
    _ = v[i%g]? := (prefix_letter huv hg').symm
/-- Three squares with increasing root lengths and the same starting
position cannot all have their root lengths in a factor-of-two interval
when the shortest root is primitive. -/
theorem three_squares {u v w : List α} (prim : Primitive u)
    (huv : u++u <+: v++v) (hvw : v++v <+: w++w)
    (hm : u.length < v.length) (hl : v.length < w.length) : 2*u.length < w.length := by
  by_contra! short
  let d := v.length-u.length
  let e := w.length-v.length
  let g := d.gcd e
  have hd : 0 < d := by dsimp [d]; omega
  have he : 0 < e := by dsimp [e]; omega
  have lengths : d+e ≤ u.length := by dsimp [d,e]; omega
  have pd : u.HasPeriod d := square_excess_period hm.le huv
  have pe : v.HasPeriod e := square_excess_period hl.le hvw
  have pu : u <+: u++u := ⟨u,rfl⟩
  have pv : v <+: v++v := ⟨v,rfl⟩
  have uv : u <+: v := List.prefix_of_prefix_length_le (pu.trans huv) pv hm.le
  have vu₂ : v <+: u++u := List.prefix_of_prefix_length_le pv huv (by simp only [List.length_append]; omega)
  have pg : u.HasPeriod g := pd.gcd (pe.infix uv.isInfix) (by omega)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have vg := extend_period uv pe pg (by omega) he gp (Nat.gcd_dvd_right d e)
  have pn : (u++u).HasPeriod u.length := by simpa [copies_succ] using copies_period u 2
  have gd : g ≤ d := Nat.gcd_le_left _ hd
  have size : u.length+g-u.length.gcd g ≤ v.length := by dsimp [d] at gd; omega
  have common := (pn.infix vu₂.isInfix).gcd vg size
  have eq := prim.period_dvd (common.infix uv.isInfix) (Nat.gcd_dvd_left _ _)
  have bound := Nat.gcd_le_right u.length gp
  omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.SquareOccurrences
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
def SquareAt (w : List α) (i p : ℕ) : Prop :=
  ∃ root : List α, root.length = p ∧ Primitive root ∧ root++root <+: w.drop i
theorem SquareAt.length_pos {w : List α} {i p : ℕ} (h : SquareAt w i p) : 0 < p := by
  obtain ⟨u,rfl,hu,_⟩ := h
  exact List.length_pos_iff.mpr hu.1
theorem SquareAt.extent {w : List α} {i p : ℕ} (h : SquareAt w i p) : i+2*p ≤ w.length := by
  obtain ⟨u,rfl,hu,hp⟩ := h
  have k := hp.length_le
  have := List.length_pos_iff.mpr hu.1
  simp only [List.length_append,List.length_drop] at k
  omega
private theorem spaced {w : List α} {i p t r : ℕ} (hp : SquareAt w i p)
    (ht : SquareAt w i t) (hr : SquareAt w i r) (pt : p < t) (tr : t < r) : 2*p < r := by
  obtain ⟨u,rfl,hu,up⟩ := hp
  obtain ⟨v,rfl,_,vp⟩ := ht
  obtain ⟨z,rfl,_,zp⟩ := hr
  apply three_squares hu _ _ pt tr
  · apply List.prefix_of_prefix_length_le up vp
    simp only [List.length_append]; omega
  · apply List.prefix_of_prefix_length_le vp zp
    simp only [List.length_append]; omega
/-- At any starting position a dyadic interval contains at most two
distinct root lengths of primitive squares. -/
theorem square_bucket {w : List α} {i lo : ℕ} (T : Finset ℕ)
    (h : ∀ p∈T, SquareAt w i p ∧ lo ≤ p ∧ p ≤ 2*lo) : T.card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp bad
  obtain ⟨sa,al,au⟩ := h a ha
  obtain ⟨sb,bl,bu⟩ := h b hb
  obtain ⟨sc,cl,cu⟩ := h c hc
  have f (p t r : ℕ) (sp : SquareAt w i p) (st : SquareAt w i t) (sr : SquareAt w i r)
      (lp : lo ≤ p) (ru : r ≤ 2*lo) : ¬(p < t ∧ t < r) := by
    rintro ⟨lt₁,lt₂⟩
    have := spaced sp st sr lt₁ lt₂
    omega
  have := f a b c sa sb sc al cu
  have := f a c b sa sc sb al bu
  have := f b c a sb sc sa bl au
  have := f b a c sb sa sc bl cu
  have := f c a b sc sa sb cl bu
  have := f c b a sc sb sa cl au
  omega
/-- Primitive square occurrences are identified by their start and the
length of their primitive root. -/
noncomputable def squareLengths (w : List α) (i : ℕ) : Finset ℕ := by
  classical exact (Finset.range (w.length+1)).filter (SquareAt w i)
theorem mem_squareLengths {w : List α} {i p : ℕ} : p∈squareLengths w i ↔ SquareAt w i p := by
  classical
  simp only [squareLengths,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨by have := h.extent; omega,h⟩⟩
theorem squareLengths_card (w : List α) (i : ℕ) :
    (squareLengths w i).card ≤ 2*(w.length.log2+1) := by
  classical
  let levels := Finset.range (w.length.log2+1)
  have maps : (squareLengths w i : Set ℕ).MapsTo Nat.log2 levels := by
    intro p hp
    have atp := mem_squareLengths.mp hp
    have hlen := atp.extent
    apply Finset.mem_range.mpr
    apply (Nat.log2_lt atp.length_pos.ne').mpr
    exact lt_of_le_of_lt (by omega) (Nat.lt_log2_self (n := w.length))
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ levels, 2 := by
      apply Finset.sum_le_sum
      intro t _
      apply square_bucket (lo := 2^t)
      intro p hp
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
      have h := mem_squareLengths.mp hm
      have lower := Nat.log2_self_le (n := p) h.length_pos.ne'
      have upper := Nat.lt_log2_self (n := p)
      rw [he] at lower upper
      refine ⟨h,lower,?_⟩
      rw [pow_succ] at upper
      omega
    _ = _ := by simp [levels,Nat.mul_comm]
theorem total_squares (w : List α) :
    (∑ i ∈ Finset.range (w.length+1), (squareLengths w i).card) ≤
      2*(w.length+1)*(w.length.log2+1) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (w.length+1), 2*(w.length.log2+1) :=
      Finset.sum_le_sum (fun i _ => squareLengths_card w i)
    _ = _ := by simp; ring
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.MaximalPowerBudget
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
private theorem left_peeling_unique {root a b : List α} {i j : ℕ}
    (ma : ¬∃ v, a=v++root) (mb : ¬∃ v, b=v++root)
    (eq : a++copies i root = b++copies j root) : a=b ∧ i=j := by
  have strict {x y : List α} {h k : ℕ} (mx : ¬∃ v, x=v++root)
      (same : x++copies h root=y++copies k root) : ¬h < k := by
    intro lt
    let l := k-h-1
    have hk : k=(l+1)+h := by dsimp [l]; omega
    have he : x++copies h root = ((y++copies l root)++root)++copies h root := by
      simpa only [hk,copies_add (l+1) h,copies_add l 1,copies_one,List.append_assoc] using same
    exact mx ⟨_,List.append_cancel_right he⟩
  have hi := strict ma eq
  have hj := strict mb eq.symm
  have e : i=j := by omega
  exact ⟨List.append_cancel_right (e ▸ eq),e⟩
private theorem right_peeling_unique {root a b : List α} {i j : ℕ}
    (ma : ¬∃ v, a=root++v) (mb : ¬∃ v, b=root++v)
    (eq : copies i root++a = copies j root++b) : a=b ∧ i=j := by
  have strict {x y : List α} {h k : ℕ} (mx : ¬∃ v, x=root++v)
      (same : copies h root++x=copies k root++y) : ¬h < k := by
    intro lt
    let l := k-h-1
    have hk : k=h+(l+1) := by dsimp [l]; omega
    have he : copies h root++x=copies h root++(root++(copies l root++y)) := by
      simpa only [hk,copies_add h (l+1),copies_succ,List.append_assoc] using same
    exact mx ⟨_,List.append_cancel_left he⟩
  have hi := strict ma eq
  have hj := strict mb eq.symm
  have e : i=j := by omega
  exact ⟨List.append_cancel_left (e ▸ eq),e⟩
namespace LocalPower
def squareStart {w : List α} (P : LocalPower w) (j : ℕ) := P.leftPart.length+j*P.root.length
private theorem surrounding {w : List α} (P : LocalPower w) (j : ℕ) (hj : j+2 ≤ P.exponent) :
    w=(P.leftPart++copies j P.root)++((P.root++P.root)++(copies (P.exponent-(j+2)) P.root++P.rightPart)) := by
  calc
    w = P.leftPart++copies P.exponent P.root++P.rightPart := P.decomposition
    _ = _ := by
      conv_lhs => rw [show P.exponent=j+(2+(P.exponent-(j+2))) by omega,
        copies_add j (2+_),copies_add 2 _,copies_succ,copies_succ,copies_zero]
      simp [List.append_assoc]
theorem square_parts {w : List α} (P : LocalPower w) (j : ℕ) (hj : j+2 ≤ P.exponent) :
    w.take (P.squareStart j) = P.leftPart++copies j P.root ∧
    w.drop (P.squareStart j) = (P.root++P.root)++(copies (P.exponent-(j+2)) P.root++P.rightPart) := by
  have len : P.squareStart j=(P.leftPart++copies j P.root).length := by simp [squareStart]
  have eq := P.surrounding j hj
  constructor
  · exact (congrArg (List.take (P.squareStart j)) eq).trans (by rw [len,List.take_left])
  · exact (congrArg (List.drop (P.squareStart j)) eq).trans (by rw [len,List.drop_left])
theorem charged_square {w : List α} (P : LocalPower w) (j : ℕ) (hj : j+2 ≤ P.exponent) :
    SquareAt w (P.squareStart j) P.root.length := by
  refine ⟨P.root,rfl,P.primitive,?_⟩
  rw [(P.square_parts j hj).2]
  exact ⟨_,rfl⟩
/-- A primitive square has only one maximal extension at the same alignment.
The charge remembers just its position and root length. -/
theorem charge_injective {w : List α} (P Q : LocalPower w) {i j : ℕ}
    (hi : i+2 ≤ P.exponent) (hj : j+2 ≤ Q.exponent)
    (hs : P.squareStart i=Q.squareStart j) (hl : P.root.length=Q.root.length) :
    P=Q ∧ i=j := by
  obtain ⟨pl,pr⟩ := P.square_parts i hi
  obtain ⟨ql,qr⟩ := Q.square_parts j hj
  rw [hs] at pl pr
  have leq := pl.symm.trans ql
  have req := pr.symm.trans qr
  have r₁ : P.root <+: w.drop (Q.squareStart j) := by rw [pr,List.append_assoc]; exact ⟨_,rfl⟩
  have r₂ : Q.root <+: w.drop (Q.squareStart j) := by rw [qr,List.append_assoc]; exact ⟨_,rfl⟩
  have roots : P.root=Q.root := (List.prefix_iff_eq_take.mp r₁).trans (by
    rw [hl,←List.prefix_iff_eq_take.mp r₂])
  rw [roots] at leq req
  have ml := P.leftMax
  have mr := P.rightMax
  rw [roots] at ml mr
  obtain ⟨left,ij⟩ := left_peeling_unique ml Q.leftMax leq
  obtain ⟨right,rest⟩ := right_peeling_unique mr Q.rightMax (List.append_cancel_left req)
  have exponents : P.exponent=Q.exponent := by omega
  exact ⟨by cases P; cases Q; congr,ij⟩
end LocalPower
/-- The sum of all maximal exponents has the same near-linear bound as the
number of primitive square occurrences. Each power of exponent e charges its
e−1 consecutive squares, and each square is charged at most once. -/
theorem total_exponents {w : List α} (powers : Finset (LocalPower w)) :
    (∑ P ∈ powers, P.exponent) ≤ 4*(w.length+1)*(w.length.log2+1) := by
  classical
  let sources := powers.sigma (fun P => Finset.range (P.exponent-1))
  let targets := (Finset.range (w.length+1)).sigma (squareLengths w)
  let charge (a : Σ _ : LocalPower w, ℕ) : Σ _ : ℕ, ℕ := ⟨a.1.squareStart a.2,a.1.root.length⟩
  have maps : (sources : Set _).MapsTo charge targets := by
    rintro ⟨P,j⟩ hp
    have hj : j < P.exponent-1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have h := P.charged_square j (by omega)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by change P.squareStart j < w.length+1; have := h.extent; omega),mem_squareLengths.mpr h⟩
  have inj : (sources : Set _).InjOn charge := by
    rintro ⟨P,i⟩ hp ⟨Q,j⟩ hq he
    have hi : i < P.exponent-1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have hj : j < Q.exponent-1 := Finset.mem_range.mp (Finset.mem_sigma.mp hq).2
    have hpos := congrArg Sigma.fst he
    have hroot := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
    obtain ⟨rfl,rfl⟩ := P.charge_injective Q (i := i) (j := j) (by omega) (by omega) hpos hroot
    rfl
  have hc := Finset.card_le_card_of_injOn charge maps inj
  simp only [sources,targets,Finset.card_sigma,Finset.card_range] at hc
  have cost : (∑ P ∈ powers, P.exponent) ≤ ∑ P ∈ powers, 2*(P.exponent-1) := by
    apply Finset.sum_le_sum
    intro P _
    have := P.atLeastTwo
    omega
  rw [←Finset.mul_sum] at cost
  have bound := hc.trans (total_squares w)
  nlinarith
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.LocalPowerMatcher
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
/-- Read the exponent of one maximal local power in unary. The middle
automaton consumes one copy of the primitive root per d+1 input steps. -/
def localNFA (x y z : Reg q) (d : ℕ) (pre root post : Word q) :
    NFA Unit (LocalState x y z d) :=
  appendNFA (blockNFA (positionNFA x) pre root [])
    (appendNFA (dilate (blockNFA (positionNFA y) [] root []) d)
      (blockNFA (positionNFA z) [] root post))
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
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.CompactRecord
section
namespace BackreferenceMatching.Repetition
open Automata
variable {q : ℕ}
structure CompactBlocks (x y z : Reg q) where
  prefixX : Position x → Bool
  nullableX : Position x → Bool
  nullableY : Position y → Bool
  nullableRoot : Bool
  suffixZ : Position z → Bool
  emptyZ : Bool
  rootX : Position x → Position x → Bool
  rootY : Position y → Position y → Bool
  rootZ : Position z → Position z → Bool
  firstZ : Position z → Bool
namespace CompactBlocks
def start {x y z : Reg q} {d : ℕ} (b : CompactBlocks x y z) : LocalState x y z d → Bool
  | .inl i => b.prefixX i
  | .inr _ => false
def final {x y z : Reg q} {d : ℕ} (b : CompactBlocks x y z) : LocalState x y z d → Bool
  | .inl i => b.nullableX i && (b.nullableRoot && b.emptyZ)
  | .inr (.inl (p,i)) => (decide (p.val=0) && b.nullableY i) && b.emptyZ
  | .inr (.inr i) => b.suffixZ i
def gate {x y z : Reg q} (b : CompactBlocks x y z) (d : ℕ) : LocalState x y z d → PhaseFree x y z → Bool
  | .inl i,.inl j => b.rootX i j
  | .inl i,.inr (.inl j) => b.nullableX i && decide (j=startPosition y)
  | .inl i,.inr (.inr j) => b.nullableX i && (b.nullableRoot && b.firstZ j)
  | .inr (.inl (p,i)),.inl _ => false
  | .inr (.inl (p,i)),.inr (.inl j) => if p.val=d then b.rootY i j else decide (j=i)
  | .inr (.inl (p,i)),.inr (.inr j) => (decide (p.val=0) && b.nullableY i) && b.firstZ j
  | .inr (.inr i),.inr (.inr j) => b.rootZ i j
  | .inr (.inr _),_ => false
end CompactBlocks
private theorem one_cell {n : ℕ} (i j : Fin n) : (1 : BitMatrix n).bit i j=decide (i=j) :=
  BitMatrix.bit_ofFn .. 
private theorem identity_start (r : Reg q) (R T : BitMatrix (positions r).length) (j : Position r) :
    (blockBits r 1 R T).start j=decide (j=startPosition r) := by
  simp only [blockBits,one_cell]; by_cases h : j=startPosition r <;> simp [h,eq_comm]
private theorem identity_accept (r : Reg q) (P R : BitMatrix (positions r).length) (i : Position r) :
    (blockBits r P R 1).accept i=(continuation r i).matchEpsilon := by
  apply Bool.eq_iff_iff.mpr
  simp [blockBits,one_cell,List.any_eq_true]
private theorem identity_first (r : Reg q) (R T : BitMatrix (positions r).length) (j : Position r) :
    (blockBits r 1 R T).first j=R.bit (startPosition r) j := by
  apply Bool.eq_iff_iff.mpr
  simp [blockBits,one_cell,List.any_eq_true]
private theorem identity_empty (r : Reg q) (R T : BitMatrix (positions r).length) :
    (blockBits r 1 R T).empty=(blockBits r 1 R T).accept (startPosition r) := by
  apply Bool.eq_iff_iff.mpr
  simp [blockBits,one_cell,List.any_eq_true]
private theorem block_edge (r : Reg q) (P R T : BitMatrix (positions r).length) (i j : Position r) :
    (blockBits r P R T).edge i j=R.bit i j := rfl
def compact {x y z : Reg q} (P X : BitMatrix (positions x).length) (Y : BitMatrix (positions y).length)
    (Z T : BitMatrix (positions z).length) : CompactBlocks x y z :=
  let S := blockBits z 1 Z T
  ⟨P.bit (startPosition x),fun i => (continuation x i).matchEpsilon,fun i => (continuation y i).matchEpsilon,
    (continuation y (startPosition y)).matchEpsilon,S.accept,S.accept (startPosition z),X.bit,Y.bit,Z.bit,Z.bit (startPosition z)⟩
theorem compact_bits {x y z : Reg q} (P X : BitMatrix (positions x).length) (Y : BitMatrix (positions y).length)
    (Z T : BitMatrix (positions z).length) (d : ℕ) (positive : 0 < d) :
    let b := compact (x := x) (y := y) (z := z) P X Y Z T
    let U := (blockBits x P X 1).append (((blockBits y 1 Y 1).stretch d).append (blockBits z 1 Z T))
    (∀ s, U.start s=b.start (d := d) s) ∧ (∀ s, U.accept s=b.final (d := d) s) ∧
    ∀ s a, U.edge s (enterPhase d (nextPhase s) a)=b.gate d s a := by
  intro b U
  have zero (p : Fin (d+1)) : (p=phase d 0) ↔ p.val=0 := by
    constructor
    · rintro rfl; simp [phase]
    · intro h; apply Fin.ext; simpa [phase] using h
  have middle : (blockBits y 1 Y 1).empty=(continuation y (startPosition y)).matchEpsilon := by rw [identity_empty,identity_accept]
  constructor
  · intro s; rcases s with i | i <;> rfl
  constructor
  · intro s; rcases s with i | (⟨p,i⟩ | j) <;>
      simp only [U,b,UnaryBits.append,UnaryBits.stretch,CompactBlocks.final,compact,middle,identity_empty,identity_accept,zero]
  · intro s a
    rcases s with i | (⟨p,i⟩ | i) <;> rcases a with j | (j | j) <;>
      simp [U,b,UnaryBits.append,UnaryBits.stretch,CompactBlocks.gate,compact,enterPhase,nextPhase,
        identity_accept,identity_first,identity_start,middle,zero,positive.ne',block_edge]
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.StateCoordinates
section
namespace BackreferenceMatching.Repetition
variable {q : ℕ}
structure StateCoordinate where
  tag : ℕ
  pos : ℕ
  phase : ℕ
  deriving DecidableEq
def stateCoordinate {x y z : Reg q} {d : ℕ} : LocalState x y z d → StateCoordinate
  | .inl i => ⟨0,i.val,0⟩
  | .inr (.inl (p,i)) => ⟨1,i.val,p.val⟩
  | .inr (.inr i) => ⟨2,i.val,0⟩
def candidateCoordinate {x y z : Reg q} : PhaseFree x y z → StateCoordinate
  | .inl i => ⟨0,i.val,0⟩
  | .inr (.inl i) => ⟨1,i.val,0⟩
  | .inr (.inr i) => ⟨2,i.val,0⟩
def unpackState (sx sy d i : ℕ) : StateCoordinate :=
  if i < sx then ⟨0,i,0⟩ else if i < sx+(d+1)*sy then ⟨1,(i-sx)%sy,(i-sx)/sy⟩ else ⟨2,i-(sx+(d+1)*sy),0⟩
def unpackCandidate (sx sy j : ℕ) : StateCoordinate :=
  if j < sx then ⟨0,j,0⟩ else if j < sx+sy then ⟨1,j-sx,0⟩ else ⟨2,j-(sx+sy),0⟩
theorem read_state {x y z : Reg q} {d : ℕ} (s : LocalState x y z d) :
    unpackState (positions x).length (positions y).length d ((numberStates x y z d) s).val=stateCoordinate s := by
  let sx := (positions x).length
  let sy := (positions y).length
  rcases s with i | (⟨p,i⟩ | i)
  · change unpackState sx sy d i.val=_
    simp [unpackState,show i.val < sx from i.isLt,stateCoordinate]
  · change unpackState sx sy d (sx+(i.val+sy*p.val))=_
    have low : i.val+sy*p.val < (d+1)*sy := by
      have hi := Nat.mul_le_mul_right sy p.isLt
      rw [Nat.succ_mul] at hi
      have ij : i.val < sy := i.isLt
      rw [Nat.mul_comm sy p.val]; omega
    have pos : 0 < sy := by have := i.isLt; change i.val < sy at this; omega
    have il : i.val < sy := i.isLt
    simp [unpackState,stateCoordinate,low,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt il,Nat.mod_eq_of_lt il,il]
  · change unpackState sx sy d (sx+((d+1)*sy+i.val))=_
    simp [unpackState,stateCoordinate,Nat.add_assoc] <;> omega
theorem read_candidate {x y z : Reg q} (s : PhaseFree x y z) :
    unpackCandidate (positions x).length (positions y).length ((numberCandidates x y z) s).val=candidateCoordinate s := by
  let sx := (positions x).length
  let sy := (positions y).length
  rcases s with i | (i | i)
  · change unpackCandidate sx sy i.val=_
    simp [unpackCandidate,show i.val < sx from i.isLt,candidateCoordinate]
  · change unpackCandidate sx sy (sx+i.val)=_
    simp [unpackCandidate,show i.val < sy from i.isLt,candidateCoordinate]
  · change unpackCandidate sx sy (sx+(sy+i.val))=_
    simp [unpackCandidate,candidateCoordinate,Nat.add_assoc] <;> omega
def nextSlot (d : ℕ) (s : StateCoordinate) :=
  if s.tag=1 then (if s.phase=d then 0 else s.phase+1) else 1
def packDestination (sx sy d : ℕ) (s a : StateCoordinate) :=
  if a.tag=0 then a.pos else if a.tag=1 then sx+(a.pos+sy*nextSlot d s) else sx+((d+1)*sy+a.pos)
theorem packed_dest {x y z : Reg q} {d : ℕ} (positive : 0 < d) (s : LocalState x y z d) (a : PhaseFree x y z) :
    packDestination (positions x).length (positions y).length d (stateCoordinate s) (candidateCoordinate a)=
      ((numberStates x y z d) (enterPhase d (nextPhase s) a)).val := by
  have cyclic (p : Fin (d+1)) : (p.val+1)%(d+1)=(if p.val=d then 0 else p.val+1) := by
    by_cases last : p.val=d
    · simp [last]
    · rw [if_neg last,Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  have same : nextSlot d (stateCoordinate s)=(nextPhase s)%(d+1) := by
    rcases s with i | (⟨p,i⟩ | i)
    · exact (Nat.mod_eq_of_lt (show 1 < d+1 by omega)).symm
    · exact (cyclic p).symm
    · exact (Nat.mod_eq_of_lt (show 1 < d+1 by omega)).symm
  rcases a with j | (j | j)
  · rfl
  · change (positions x).length+(j.val+(positions y).length*nextSlot d (stateCoordinate s))=
      (positions x).length+(j.val+(positions y).length*((nextPhase s)%(d+1)))
    rw [same]
  · rfl
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.CoordinateMachine
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def coordNumber (sx sy finish i : ℕ) : StateCoordinate :=
  if i < sx then ⟨0,i,0⟩ else if i < finish then ⟨1,(i-sx)%sy,(i-sx)/sy⟩ else ⟨2,i-finish,0⟩
structure CoordInput (s : Env) (sx sy finish i : ℕ) : Prop where
  key : s.vars "coordinateKey"=i
  x : s.vars "widthX"=sx
  y : s.vars "widthY"=sy
  finish : s.vars "yBoundary"=finish
theorem CoordInput.set {s : Env} {sx sy fin i : ℕ} (c : CoordInput s sx sy fin i) (name : String) (v : ℕ)
    (h : name∉["coordinateKey","widthX","widthY","yBoundary"]) : CoordInput (s.setVar name v) sx sy fin i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact ⟨by simpa [Env.setVar,Ne.symm h.1] using c.key,by simpa [Env.setVar,Ne.symm h.2.1] using c.x,
    by simpa [Env.setVar,Ne.symm h.2.2.1] using c.y,by simpa [Env.setVar,Ne.symm h.2.2.2] using c.finish⟩
private theorem select_expr {B sx sy fin i a b c : ℕ} {s : Env} (p : CoordInput s sx sy fin i) (x y z : E)
    (small : i < B) (xf : sx < B) (endf : fin < B) (one : x.evalB B s=some a)
    (two : y.evalB B s=some b) (three : z.evalB B s=some c) :
    (coordCase x y z).eval B s=some (if i < sx then a else if i < fin then b else c) := by
  have first := evalB_condLt (read_scalar p.key small) (read_scalar p.x xf)
  have second := evalB_condLt (read_scalar p.key small) (read_scalar p.finish endf)
  by_cases h : i < sx
  · simpa [coordCase,WordSelection.eval,first,h] using one
  · by_cases j : i < fin
    · simpa [coordCase,WordSelection.eval,first,second,h,j] using two
    · simpa [coordCase,WordSelection.eval,first,second,h,j] using three
theorem coordinates_eval {B sx sy fin i : ℕ} (s : Env) (p : CoordInput s sx sy fin i) (xf : sx < B) (yf : sy < B)
    (endf : fin < B) (small : i < B) (two : 2 < B) :
    let coord := coordNumber sx sy fin i
    coordTag.eval B s=some coord.tag ∧ coordPos.eval B s=some coord.pos ∧ coordPhase.eval B s=some coord.phase := by
  intro u
  have key := read_scalar p.key small
  have x := read_scalar p.x xf
  have y := read_scalar p.y yf
  have off := evalB_bin (op := .sub) key x (show i-sx < B by omega)
  have div := evalB_bin (op := .div) off y ((Nat.div_le_self ..).trans_lt (by omega : i-sx < B))
  have mult := Nat.div_mul_le_self (i-sx) sy
  have block := evalB_bin (op := .mul) div y (show (i-sx)/sy*sy < B by omega)
  have rem := evalB_bin (op := .sub) off block (show i-sx-((i-sx)/sy*sy) < B by omega)
  have eq : i-sx-((i-sx)/sy*sy)=(i-sx)%sy := by have := Nat.div_add_mod' (i-sx) sy; omega
  simp only [Bop.apply_sub,Bop.apply_div,Bop.apply_mul,eq] at rem
  have tail := evalB_bin (op := .sub) key (read_scalar p.finish endf) (show i-fin < B by omega)
  have zero := evalB_lit (σ := s) (show 0 < B by omega)
  have tag := select_expr p _ _ _ small xf endf zero (evalB_lit (show 1 < B by omega)) (evalB_lit two)
  have pos := select_expr p _ _ _ small xf endf key rem tail
  have phase := select_expr p _ _ _ small xf endf zero div zero
  by_cases h : i < sx <;> by_cases j : i < fin <;>
    simpa only [u,coordNumber,coordTag,coordPos,coordPhase,relIndex,quotient,h,j,if_true,if_false,Bop.apply_sub,Bop.apply_div] using And.intro tag (And.intro pos phase)
theorem decode_native {B sx sy fin i : ℕ} (s : Env) (p : CoordInput s sx sy fin i)
    (xf : sx < B) (yf : sy < B) (endf : fin < B) (small : i < B) (two : 2 < B) :
    let c := coordNumber sx sy fin i
    ∃ t, Lax808846Proofs.Reasoning.Run B decodeCode s t 60 ∧ t.vars "decodedTag"=c.tag ∧
      t.vars "decodedPos"=c.pos ∧ t.vars "decodedPhase"=c.phase := by
  intro c
  have first := coordTag.written s "decodedTag" (coordinates_eval s p xf yf endf small two).1
  let u := s.setVar "decodedTag" c.tag
  have pu : CoordInput u sx sy fin i := p.set _ _ (by decide)
  have second := coordPos.written u "decodedPos" (coordinates_eval u pu xf yf endf small two).2.1
  let v := u.setVar "decodedPos" c.pos
  have pv : CoordInput v sx sy fin i := pu.set _ _ (by decide)
  have third := coordPhase.written v "decodedPhase" (coordinates_eval v pv xf yf endf small two).2.2
  exact ⟨_,(first.seq (second.seq third)).mono (by decide),by simp [v,u],by simp [v,c],by simp [c]⟩
theorem state_number (sx sy d i : ℕ) : coordNumber sx sy (sx+(d+1)*sy) i=unpackState sx sy d i := rfl
theorem candidate_number (sx sy i : ℕ) : coordNumber sx sy (sx+sy) i=unpackCandidate sx sy i := by
  by_cases a : i < sx
  · simp [coordNumber,unpackCandidate,a]
  · by_cases b : i < sx+sy
    · have below : i-sx < sy := by omega
      simp [coordNumber,unpackCandidate,a,b,Nat.mod_eq_of_lt below,Nat.div_eq_of_lt below]
    · simp [coordNumber,unpackCandidate,a,b]
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.CompactMemory
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Automata.MatrixRAM
variable {q : ℕ} {x y z : Reg q}
/-- Layout after retrieving the prefix, three root matrices, and the suffix
acceptance vector for one maximal repetition. -/
structure CompactMemory (s : Env) (b : CompactBlocks x y z) : Prop where
  pre : ∀ i, (s.arrs "prefixX")[i.val]?=some (b.prefixX i).toNat
  nullX : ∀ i, (s.arrs "nullX")[i.val]?=some (b.nullableX i).toNat
  nullY : ∀ i, (s.arrs "nullY")[i.val]?=some (b.nullableY i).toNat
  nullRoot : (s.arrs "nullY")[0]?=some b.nullableRoot.toNat
  suffixZ : ∀ i, (s.arrs "suffixZ")[i.val]?=some (b.suffixZ i).toNat
  emptyZ : (s.arrs "suffixZ")[0]?=some b.emptyZ.toNat
  xEdge : ∀ i j, (s.arrs "rootX")[i.val*(positions x).length+j.val]?=some (b.rootX i j).toNat
  yEdge : ∀ i j, (s.arrs "rootY")[i.val*(positions y).length+j.val]?=some (b.rootY i j).toNat
  zEdge : ∀ i j, (s.arrs "rootZ")[i.val*(positions z).length+j.val]?=some (b.rootZ i j).toNat
  firstZ : ∀ i, (s.arrs "rootZ")[i.val]?=some (b.firstZ i).toNat
def memoryBanks : List String := ["prefixX","nullX","nullY","suffixZ","rootX","rootY","rootZ"]
theorem CompactMemory.copy {s t : Env} {b : CompactBlocks x y z} (p : CompactMemory s b)
    (keep : ∀ name∈memoryBanks, t.arrs name=s.arrs name) : CompactMemory t b :=
  ⟨fun i => by rw [keep _ (by decide)]; exact p.pre i,fun i => by rw [keep _ (by decide)]; exact p.nullX i,
   fun i => by rw [keep _ (by decide)]; exact p.nullY i,by rw [keep _ (by decide)]; exact p.nullRoot,
   fun i => by rw [keep _ (by decide)]; exact p.suffixZ i,by rw [keep _ (by decide)]; exact p.emptyZ,
   fun i j => by rw [keep _ (by decide)]; exact p.xEdge i j,fun i j => by rw [keep _ (by decide)]; exact p.yEdge i j,
   fun i j => by rw [keep _ (by decide)]; exact p.zEdge i j,fun i => by rw [keep _ (by decide)]; exact p.firstZ i⟩
structure NamedCoord (s : Env) (tag pos phase : String) (v : StateCoordinate) : Prop where
  tagValue : s.vars tag=v.tag
  posValue : s.vars pos=v.pos
  phaseValue : s.vars phase=v.phase
abbrev SourceCoord (s : Env) := NamedCoord s "fromTag" "fromPos" "fromPhase"
abbrev TargetCoord (s : Env) := NamedCoord s "decodedTag" "decodedPos" "decodedPhase"
structure Sizes (B d : ℕ) (s : Env) (x y z : Reg q) : Prop where
  widthX : s.vars "widthX"=(positions x).length
  widthY : s.vars "widthY"=(positions y).length
  widthZ : s.vars "widthZ"=(positions z).length
  limit : s.vars "phaseLimit"=d
  xf : (positions x).length < B
  yf : (positions y).length < B
  zf : (positions z).length < B
  x2 : (positions x).length*(positions x).length < B
  y2 : (positions y).length*(positions y).length < B
  z2 : (positions z).length*(positions z).length < B
  df : d+1 < B
  two : 2 < B
theorem tag_zero {B : ℕ} {s : Env} {key : String} (a b c : WordSelection) (h : s.vars key=0) (two : 2 < B) :
    (tagChoice key a b c).eval B s=a.eval B s := by
  have first := evalB_condEq (read_scalar h (show 0 < B by omega)) (evalB_lit (show 0 < B by omega))
  simp [tagChoice,WordSelection.eval,first]
theorem tag_one {B : ℕ} {s : Env} {key : String} (a b c : WordSelection) (h : s.vars key=1) (two : 2 < B) :
    (tagChoice key a b c).eval B s=b.eval B s := by
  have one := read_scalar h (show 1 < B by omega)
  have first := evalB_condEq one (evalB_lit (show 0 < B by omega))
  have second := evalB_condEq one (evalB_lit (show 1 < B by omega))
  simp [tagChoice,WordSelection.eval,first,second]
theorem tag_two {B : ℕ} {s : Env} {key : String} (a b c : WordSelection) (h : s.vars key=2) (two : 2 < B) :
    (tagChoice key a b c).eval B s=c.eval B s := by
  have src := read_scalar h two
  have first := evalB_condEq src (evalB_lit (show 0 < B by omega))
  have second := evalB_condEq src (evalB_lit (show 1 < B by omega))
  simp [tagChoice,WordSelection.eval,first,second]
theorem read_vec {B n : ℕ} {s : Env} {key pos : String} (i : Fin n) (flag : Bool)
    (ptr : s.vars pos=i.val) (fits : n < B) (one : 1 < B) (data : (s.arrs key)[i.val]?=some flag.toNat) :
    (vec key pos).evalB B s=some flag.toNat := evalB_get (read_scalar ptr (i.isLt.trans fits)) data (bool_word _ one)
theorem read_head {B : ℕ} {s : Env} {key : String} (flag : Bool) (one : 1 < B) (data : (s.arrs key)[0]?=some flag.toNat) :
    (headBit key).evalB B s=some flag.toNat := evalB_get (evalB_lit (by omega)) data (bool_word _ one)
theorem read_matrix {B n : ℕ} {s : Env} {key dim : String} (i j : Fin n) (flag : Bool)
    (row : s.vars "fromPos"=i.val) (col : s.vars "decodedPos"=j.val) (stride : s.vars dim=n)
    (nf : n < B) (n2 : n*n < B) (one : 1 < B) (data : (s.arrs key)[i.val*n+j.val]?=some flag.toNat) :
    (mat key dim).evalB B s=some flag.toNat := by
  have bound := (pair_bound i j).trans n2
  have mul := evalB_bin (op := .mul) (read_scalar row (i.isLt.trans nf)) (read_scalar stride nf) (show i.val*n < B by omega)
  exact evalB_get (evalB_bin (op := .add) mul (read_scalar col (j.isLt.trans nf)) bound) data (bool_word _ one)
theorem bit_and {B : ℕ} {s : Env} {a b : E} {x y : Bool} (l : a.evalB B s=some x.toNat) (r : b.evalB B s=some y.toNat)
    (one : 1 < B) : (Lax808846Proofs.Imp.Expr.and a b).evalB B s=some (x && y).toNat := by
  simpa only [and_word] using evalB_bin (op := .and) l r (by rw [and_word]; exact bool_word _ one)
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.RecordCoordinateRead
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem decode_from {B sx sy fin i : ℕ} (s : Env) (key endKey : String) (endNE : endKey≠"coordinateKey")
    (read : s.vars key=i) (bound : s.vars endKey=fin) (x : s.vars "widthX"=sx) (y : s.vars "widthY"=sy)
    (xf : sx < B) (yf : sy < B) (endf : fin < B) (small : i < B) (two : 2 < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (decodeFrom key endKey) s t 64 ∧ TargetCoord t (coordNumber sx sy fin i) := by
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "coordinateKey") (read_scalar read small)
  let u := s.setVar "coordinateKey" i
  have next := Lax808846Proofs.Reasoning.Run.assign (x := "yBoundary") (read_scalar
    (show u.vars endKey=fin by simpa [u,Env.setVar,endNE] using bound) endf)
  let v := u.setVar "yBoundary" fin
  have p : CoordInput v sx sy fin i := ⟨by simp [v,u],by simpa [v,u] using x,by simpa [v,u] using y,by simp [v]⟩
  obtain ⟨t,code,tag,pos,phase⟩ := decode_native v p xf yf endf small two
  exact ⟨t,first.seq (next.seq code),tag,pos,phase⟩
theorem preserve_source {B : ℕ} (s : Env) (c : StateCoordinate) (p : TargetCoord s c)
    (tf : c.tag < B) (pf : c.pos < B) (phaseF : c.phase < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B preserveSource s t 6 ∧ SourceCoord t c := by
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "fromTag") (read_scalar p.tagValue tf)
  let u := s.setVar "fromTag" c.tag
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "fromPos") (read_scalar
    (show u.vars "decodedPos"=c.pos by simpa [u] using p.posValue) pf)
  let v := u.setVar "fromPos" c.pos
  have third := Lax808846Proofs.Reasoning.Run.assign (x := "fromPhase") (read_scalar
    (show v.vars "decodedPhase"=c.phase by simpa [v,u] using p.phaseValue) phaseF)
  exact ⟨_,first.seq (second.seq third),by simp [v,u],by simp [v],by simp⟩
variable {q d B : ℕ} {x y z : Reg q}
structure NetworkSize (B d : ℕ) (s : Env) (x y z : Reg q) : Prop extends Sizes B d s x y z where
  stateBound : s.vars "stateBoundary"=(positions x).length+(d+1)*(positions y).length
  plainBound : s.vars "plainBoundary"=(positions x).length+(positions y).length
  number : s.vars "length"=stateCount x y z d
  choices : s.vars "choiceCount"=candidateCount x y z
  edges : s.vars "edgeCount"=stateCount x y z d*candidateCount x y z
  numFit : stateCount x y z d < B
  plainFit : candidateCount x y z < B
  edgeFit : stateCount x y z d*candidateCount x y z < B
def networkRegisters := ["widthX","widthY","widthZ","phaseLimit","stateBoundary","plainBoundary","length","choiceCount","edgeCount"]
theorem NetworkSize.copy {s t : Env} (p : NetworkSize B d s x y z) (h : ∀ name∈networkRegisters,t.vars name=s.vars name) :
    NetworkSize B d t x y z :=
  ⟨⟨(h _ (by decide)).trans p.widthX,(h _ (by decide)).trans p.widthY,(h _ (by decide)).trans p.widthZ,
    (h _ (by decide)).trans p.limit,p.xf,p.yf,p.zf,p.x2,p.y2,p.z2,p.df,p.two⟩,
   (h _ (by decide)).trans p.stateBound,(h _ (by decide)).trans p.plainBound,(h _ (by decide)).trans p.number,
   (h _ (by decide)).trans p.choices,(h _ (by decide)).trans p.edges,p.numFit,p.plainFit,p.edgeFit⟩
theorem source_coordinates (s : Env) (key : String) (u : LocalState x y z d) (n : NetworkSize B d s x y z)
    (index : s.vars key=((numberStates x y z d) u).val) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (decodeSource key) s t 70 ∧ SourceCoord t (stateCoordinate u) := by
  have nf := n.numFit
  unfold stateCount at nf
  obtain ⟨v,go,info⟩ := decode_from s key "stateBoundary" (by decide) index n.stateBound n.widthX n.widthY n.xf n.yf
    (by omega) (((numberStates x y z d) u).isLt.trans n.numFit) n.two
  rw [state_number,read_state] at info
  have fit : (stateCoordinate u).tag < B ∧ (stateCoordinate u).pos < B ∧ (stateCoordinate u).phase < B := by
    have two := n.two
    rcases u with i | (⟨phase,i⟩|i)
    · exact ⟨by change 0 < B; omega,i.isLt.trans n.xf,by change 0 < B; omega⟩
    · exact ⟨by change 1 < B; omega,i.isLt.trans n.yf,phase.isLt.trans n.df⟩
    · exact ⟨two,i.isLt.trans n.zf,by change 0 < B; omega⟩
  obtain ⟨t,save,done⟩ := preserve_source v _ info fit.1 fit.2.1 fit.2.2
  exact ⟨t,go.seq save,done⟩
theorem target_coordinates (s : Env) (key : String) (v : PhaseFree x y z) (n : NetworkSize B d s x y z)
    (index : s.vars key=((numberCandidates x y z) v).val) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (decodeFrom key "plainBoundary") s t 64 ∧ TargetCoord t (candidateCoordinate v) := by
  have nf := n.plainFit
  unfold candidateCount at nf
  obtain ⟨t,go,info⟩ := decode_from s key "plainBoundary" (by decide) index n.plainBound n.widthX n.widthY n.xf n.yf
    (by omega) (((numberCandidates x y z) v).isLt.trans n.plainFit) n.two
  rw [candidate_number,read_candidate] at info
  exact ⟨t,go,info⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.NetworkLayoutMachine
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem network_layout_native {q B d : ℕ} (x y z : Reg q) (s : Env) (lim : NetworkLimits B d x y z)
    (count : s.vars "count"=d+1) (widthX : s.vars "widthX"=(positions x).length)
    (widthY : s.vars "widthY"=(positions y).length) (widthZ : s.vars "widthZ"=(positions z).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B setNetwork s t 28 ∧ NetworkSize B d t x y z := by
  let a := (positions x).length
  let b := (positions y).length
  let c := (positions z).length
  have df := lim.count
  have two := lim.two
  have plain : a+(b+c) < B := lim.candidates
  have full : a+((d+1)*b+c) < B := lim.states
  have phase := Lax808846Proofs.Reasoning.Run.assign (x := "phaseLimit") (evalB_bin (op := .sub)
    (read_scalar count df) (evalB_lit (show 1 < B by omega)) (show d+1-1 < B by omega))
  let u := s.setVar "phaseLimit" d
  have product := evalB_bin (op := .mul) (read_scalar (show u.vars "count"=d+1 by simpa [u] using count) df)
    (read_scalar (show u.vars "widthY"=b by simpa [b,u] using widthY) (show b < B by omega)) (show (d+1)*b < B by omega)
  have endY := Lax808846Proofs.Reasoning.Run.assign (x := "stateBoundary") (evalB_bin (op := .add)
    (read_scalar (show u.vars "widthX"=a by simpa [a,u] using widthX) (show a < B by omega)) product (show a+(d+1)*b < B by omega))
  let v := u.setVar "stateBoundary" (a+(d+1)*b)
  have endPlain := Lax808846Proofs.Reasoning.Run.assign (x := "plainBoundary") (evalB_bin (op := .add)
    (read_scalar (show v.vars "widthX"=a by simpa [v,a,u] using widthX) (show a < B by omega))
    (read_scalar (show v.vars "widthY"=b by simpa [v,b,u] using widthY) (show b < B by omega)) (show a+b < B by omega))
  let h := v.setVar "plainBoundary" (a+b)
  have number := evalB_bin (op := .add) (read_scalar (show h.vars "stateBoundary"=a+(d+1)*b by simp [h,v]) (show a+(d+1)*b < B by omega))
    (read_scalar (show h.vars "widthZ"=c by simpa [c,h,v,u] using widthZ) (show c < B by omega)) (show a+(d+1)*b+c < B by omega)
  let N := stateCount x y z d
  let K := candidateCount x y z
  have eq : a+(d+1)*b+c=N := Nat.add_assoc .. 
  simp only [Bop.apply_add,eq] at number
  have putN := Lax808846Proofs.Reasoning.Run.assign (x := "length") number
  let l := h.setVar "length" N
  have choices := evalB_bin (op := .add)
    (read_scalar (show l.vars "plainBoundary"=a+b by simp [l,h]) (show a+b < B by omega))
    (read_scalar (show l.vars "widthZ"=c by simpa [c,l,h,v,u] using widthZ) (show c < B by omega)) (show a+b+c < B by omega)
  have eqK : a+b+c=K := Nat.add_assoc ..
  simp only [Bop.apply_add,eqK] at choices
  have putK := Lax808846Proofs.Reasoning.Run.assign (x := "choiceCount") choices
  let f := l.setVar "choiceCount" K
  have edges := Lax808846Proofs.Reasoning.Run.assign (x := "edgeCount") (evalB_bin (op := .mul)
    (read_scalar (show f.vars "length"=N by simp [f,l]) lim.states) (read_scalar (show f.vars "choiceCount"=K by simp [f]) lim.candidates) lim.cells)
  let t := f.setVar "edgeCount" (N*K)
  have code := phase.seq (endY.seq (endPlain.seq (putN.seq (putK.seq edges))))
  refine ⟨t,code.mono (by decide),⟨?_,?_,?_,?_,?_,?_,lim.states,lim.candidates,lim.cells⟩⟩
  · exact ⟨by simpa [t,f,l,h,v,u] using widthX,by simpa [t,f,l,h,v,u] using widthY,by simpa [t,f,l,h,v,u] using widthZ,
      by simp [t,f,l,h,v,u],(by omega : a < B),(by omega : b < B),(by omega : c < B),lim.x2,lim.y2,lim.z2,lim.count,lim.two⟩
  · simp [t,f,l,h,v,a,b]
  · simp [t,f,l,h,a,b]
  · simp [t,f,l,N]
  · simp [t,f,K]
  · simp [t,N,K]
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.MatchContext
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
def coreRegs : List String := ["textSize","origin","count","widthX","widthY","widthZ"]
def coreBanks : List String := ["logs"]++portBanks xPort++portBanks yPort++portBanks zPort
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
structure MatchContext {q : ℕ} (C d : ℕ) (x y z : Reg q) (w : Word q) (s : Env) : Prop where
  index : TripleIndex s x y z w
  textSize : s.vars "textSize"=w.length
  origin : s.vars "origin"=0
  count : s.vars "count"=d+1
  logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2)
  room : ∀ name,C ≤ (s.arrs name).length
theorem MatchContext.copy {q C d : ℕ} {x y z : Reg q} {w : Word q} {s t : Env}
    (h : MatchContext C d x y z w s) (vars : ∀ a∈coreRegs,t.vars a=s.vars a) (arr : ∀ a∈coreBanks,t.arrs a=s.arrs a)
    (size : ∀ a,(t.arrs a).length=(s.arrs a).length) : MatchContext C d x y z w t :=
  ⟨⟨h.index.first.copy (vars _ (by decide)) (fun k hk => arr k (by simp [coreBanks,hk])),
    h.index.middle.copy (vars _ (by decide)) (fun k hk => arr k (by simp [coreBanks,hk])),
    h.index.last.copy (vars _ (by decide)) (fun k hk => arr k (by simp [coreBanks,hk]))⟩,
   (vars _ (by decide)).trans h.textSize,(vars _ (by decide)).trans h.origin,(vars _ (by decide)).trans h.count,
   h.logs.copy (arr _ (by decide)),fun a => by rw [size]; exact h.room a⟩
theorem MatchContext.frame {B K q C d : ℕ} {c : Com} {x y z : Reg q} {w : Word q} {s t : Env}
    (h : MatchContext C d x y z w s) (run : Lax808846Proofs.Reasoning.Run B c s t K) (ok : preserves c coreRegs coreBanks=true) :
    MatchContext C d x y z w t := h.copy (preserve_vars run ok) (preserve_arrays run ok) (array_length run)
theorem MatchContext.set {q C d : ℕ} {x y z : Reg q} {w : Word q} {s : Env}
    (h : MatchContext C d x y z w s) (name : String) (val : ℕ) (free : name∉coreRegs) :
    MatchContext C d x y z w (s.setVar name val) :=
  h.copy (fun key hit => by have diff : key≠name := fun e => free (e ▸ hit); simp [Env.setVar,diff]) (fun _ _ => rfl) (fun _ => rfl)
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.TerminalImageMachine
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def terminalAt {d : ℕ} (A : BitMatrix d) (final : Fin d → Bool) (i : Fin d) :=
  (List.finRange d).any (fun j => A.bit i j && final j)
theorem one_terminal {d B : ℕ} (s : Env) (matrix finals : String) (A : BitMatrix d) (final : Fin d → Bool)
    (i : Fin d) (row : s.vars "imageIndex"=i.val) (dim : s.vars "dim"=d) (table : Square s matrix 0 A)
    (last : Window s finals d (fun j => (final j).toNat)) (df : d < B) (cells : d*d < B) (one : 1 < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (anyCode "dim" (terminalBit matrix finals)) s t (21*d+8) ∧
      t.vars "accepted"=(terminalAt A final i).toNat := by
  obtain ⟨t,run,bit⟩ := any_native s "dim" (terminalBit matrix finals) (fun j => A.bit i j && final j)
    dim (by decide) (by decide) df one (fun j u ptr frame => by
      have fit := (pair_bound i j).trans cells
      have rowVal := read_scalar ((frame.vars _ (by decide) (by decide)).trans row) (i.isLt.trans df)
      have stride := read_scalar ((frame.vars _ (by decide) (by decide)).trans dim) df
      have jj := read_scalar ptr (j.isLt.trans df)
      have mul := evalB_bin (op := .mul) rowVal stride (show i.val*d < B by omega)
      have xy := evalB_bin (op := .add) mul jj fit
      have access := evalB_get xy (by rw [frame.arrs]; simpa only [Nat.zero_add,Bop.apply_add,Bop.apply_mul] using table.cell i j) (bool_word _ one)
      have accept := evalB_get jj (by rw [frame.arrs]; exact last.get j) (bool_word _ one)
      simpa only [terminalBit,and_word] using evalB_bin (op := .and) access accept (by rw [and_word]; exact bool_word _ one))
  refine ⟨t,run.mono ?_,bit⟩
  change (_+11)*d+8 ≤ _; have cost : (terminalBit matrix finals).size+11 ≤ 21 := by change (terminalBit "" "").size+11 ≤ 21; decide
  exact Nat.add_le_add_right (Nat.mul_le_mul_right d cost) _
theorem terminal_image_native {d B : ℕ} (s : Env) (matrix finals dst : String) (A : BitMatrix d) (final : Fin d → Bool)
    (mx : matrix≠dst) (fx : finals≠dst) (size : s.vars "dim"=d) (table : Square s matrix 0 A)
    (last : Window s finals d (fun j => (final j).toNat)) (df : d < B) (cells : d*d < B) (one : 1 < B) (room : d ≤ (s.arrs dst).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (imageCode matrix finals dst) s t ((21*d+19)*d+6) ∧
      Window t dst d (fun i => (terminalAt A final i).toNat) := by
  let I k (u : Env) := u.vars "imageIndex"=k ∧ u.vars "dim"=d ∧ u.arrs matrix=s.arrs matrix ∧
    u.arrs finals=s.arrs finals ∧ (u.arrs dst).length=(s.arrs dst).length ∧
    ∀ i : Fin d, i.val < k → (u.arrs dst)[i.val]?=some (terminalAt A final i).toNat
  have init : I 0 (s.setVar "imageIndex" 0) := ⟨by simp,by simpa using size,rfl,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have item k (hk : k < d) u (h : I k u) :
      ∃ z, Lax808846Proofs.Reasoning.Run B (imageBody matrix finals dst) u z (21*d+11) ∧
        z.vars "imageIndex"=k ∧ I (k+1) (z.setVar "imageIndex" (k+1)) := by
    obtain ⟨idx,n,ms,fs,len,old⟩ := h
    let i : Fin d := ⟨k,hk⟩
    obtain ⟨v,row,answer⟩ := one_terminal u matrix finals A final i idx n (table.copy ms) (last.copy fs) df cells one
    have kept (x : String) := row.frame_arr x (by change x∉([] : List String); simp)
    have atI := (row.frame_var "imageIndex" (by change "imageIndex"∉(anyCode "dim" (.lit 0)).wvars; decide)).trans idx
    have wrote := Lax808846Proofs.Reasoning.Run.store (a := dst) (read_scalar atI (hk.trans df)) (read_scalar answer (bool_word _ one))
      (show k < (v.arrs dst).length by rw [kept,len]; omega)
    let z := v.setArr dst k (terminalAt A final i).toNat
    have run := row.seq wrote
    refine ⟨z,run.mono (by change 21*d+8+3 ≤ _; omega),atI,by simp,?_,?_,?_,?_,?_⟩
    · simpa [z] using (row.frame_var "dim" (by change "dim"∉(anyCode "dim" (.lit 0)).wvars; decide)).trans n
    · exact (run.frame_arr _ (by change matrix∉[dst]; simp [mx])).trans ms
    · exact (run.frame_arr _ (by change finals∉[dst]; simp [fx])).trans fs
    · exact (array_length run dst).trans len
    · intro j before
      have eq : z.arrs dst=(u.arrs dst).set k (terminalAt A final i).toNat := by simp [z,Env.setArr,kept]
      change (z.arrs dst)[j.val]?=_
      rw [eq]
      by_cases same : j=i
      · subst j; exact List.getElem?_set_self (by change k < (u.arrs dst).length; rw [len]; omega)
      · have diff : k≠j.val := fun e => same (Fin.ext e.symm)
        rw [List.getElem?_set_ne diff]; exact old j (by omega)
  obtain ⟨t,run,all⟩ := for_range "imageIndex" "dim" (imageBody matrix finals dst) I df (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run,by rw [array_length run]; exact room,fun i => all.2.2.2.2.2 i i.isLt⟩
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.EmptySplitMachine
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
theorem interval_test {B q a b : ℕ} (r : Reg q) (w : Word q) (p : PatternPort) (ak bk : String) (s : Env)
    (idx : Indexed s r w p) (text : s.vars "textSize"=w.length) (logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2))
    (lim : TableLimits B w.length (positions r).length) (lhs : s.vars ak=a) (rhs : s.vars bk=b) (order : a ≤ b) (endOK : b ≤ w.length)
    (wa : p.width≠"rangeStart") (wb : p.width≠"rangeStop") (bkOK : bk≠"rangeStart")
    (apart : "splitMatrix"∉portBanks p) (keepW : p.width∉(fetchInterval p ak bk "splitMatrix").wvars)
    (free : p.width≠"imageIndex") (room : (positions r).length*(positions r).length ≤ (s.arrs "splitMatrix").length) :
    let d := (positions r).length
    ∃ t, Lax808846Proofs.Reasoning.Run B (testInterval p ak bk) s t (queryTime d+21*d+24) ∧
      t.vars "accepted"=(MatrixRangeIndex.accepts r ((directIndex r w).fetch a (b-a))).toNat := by
  intro d
  obtain ⟨u,fetch,matrix⟩ := fetch_native r w p ak bk "splitMatrix" s idx text logs lim lhs rhs order endOK wa wb bkOK apart room
  have wide := lim.wide
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "imageIndex") (evalB_lit (σ := u) (show 0 < B by omega))
  let v := u.setVar "imageIndex" 0
  have dim := Lax808846Proofs.Reasoning.Run.assign (x := "dim") (read_scalar
    (show v.vars p.width=d by simpa [v,Env.setVar,free,d] using (fetch.frame_var _ keepW).trans idx.width) lim.dim)
  let z := v.setVar "dim" d
  have nullNE : p.nulls≠"splitMatrix" := fun eq => apart (by simp [portBanks,eq])
  have keep := fetch.frame_arr p.nulls (by change p.nulls∉["splitMatrix","splitMatrix","splitMatrix"]; simp [nullNE])
  obtain ⟨t,run,result⟩ := one_terminal z "splitMatrix" p.nulls _ (fun i : Position r => (continuation r i).matchEpsilon) (startPosition r)
    (by simp [z,v,startPosition]) (by simp [z,d]) (matrix.copy rfl) (idx.final.copy keep) lim.dim lim.square (by omega)
  exact ⟨t,(fetch.seq (zero.seq (dim.seq run))).mono (by change queryTime d+12+(2+(2+(21*d+8))) ≤ _; omega),result⟩
def splitResult {q : ℕ} (x z : Reg q) (w : Word q) (i : ℕ) :=
  MatrixRangeIndex.accepts x ((directIndex x w).fetch 0 i) && MatrixRangeIndex.accepts z ((directIndex z w).fetch i w.length)
theorem split_native {q B C d i : ℕ} (x y z : Reg q) (w : Word q) (s : Env) (ctx : MatchContext C d x y z w s)
    (lim : MatchLimits B C d x y z w.length) (idx : s.vars "splitIndex"=i) (fit : i ≤ w.length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B splitBody s t (splitTime (positions x).length (positions z).length) ∧
      t.vars "accepted"=(splitResult x z w i).toNat := by
  have one : 1 < B := by have h := lim.net.two; omega
  obtain ⟨u,first,left⟩ := interval_test x w xPort "origin" "splitIndex" s ctx.index.first ctx.textSize ctx.logs lim.first
    ctx.origin idx (Nat.zero_le _) fit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lim.xRoom.trans (ctx.room _))
  simp only [Nat.sub_zero] at left
  have copy := Lax808846Proofs.Reasoning.Run.assign (x := "leftMatch") (read_scalar left (bool_word _ one))
  let v := u.setVar "leftMatch" (MatrixRangeIndex.accepts x ((directIndex x w).fetch 0 i)).toNat
  have pre := first.seq copy
  have ready := ctx.frame pre (by decide)
  obtain ⟨h,second,right⟩ := interval_test z w zPort "splitIndex" "textSize" v ready.index.last ready.textSize ready.logs lim.last
    ((pre.frame_var _ (by decide)).trans idx) ready.textSize fit le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lim.zRoom.trans (ready.room _))
  rw [←direct_suffix] at right
  have left' := (second.frame_var "leftMatch" (by decide)).trans (show v.vars "leftMatch"=(MatrixRangeIndex.accepts x ((directIndex x w).fetch 0 i)).toNat by simp [v])
  have both := evalB_bin (op := .and) (read_scalar left' (bool_word _ one)) (read_scalar right (bool_word _ one))
    (by rw [and_word]; exact bool_word _ one)
  rw [and_word] at both
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "accepted") both
  exact ⟨_,(first.seq (copy.seq (second.seq save))).mono (by unfold splitTime; change _+(2+(_+4)) ≤ _; omega),by simp [splitResult]⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.WeightedIteration
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
/-- A counted loop can charge each iteration its own proved bound. The
machine increments its counter once and reevaluates the guard once per item. -/
theorem weighted_from {B n : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (cost : ℕ → ℕ)
    (small : n < B) (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s → ∃ t, Lax808846Proofs.Reasoning.Run B body s t (cost k) ∧
      t.vars idx=k ∧ I (k+1) (t.setVar idx (k+1)))
    (k : ℕ) (fit : k ≤ n) (s : Env) (h : I k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (up idx lim body) s t
      ((∑ j ∈ Finset.Ico k n, (cost j+8))+4) ∧ I n t := by
  generalize length : n-k=d
  induction d generalizing k s with
  | zero =>
    have eq : k=n := by omega
    subst k
    obtain ⟨i,l⟩ := counter n s h
    have stop := evalB_condLt (read_scalar i small) (read_scalar l small)
    refine ⟨s,?_,h⟩
    simpa only [up,Finset.Ico_self,Finset.sum_empty,Nat.zero_add,Cond.size,Lax808846Proofs.Imp.Expr.size] using
      (Lax808846Proofs.Reasoning.Run.while_false (c := .seq body (next idx)) (stop.trans (congrArg some (by simp))))
  | succ d ih =>
    have lt : k < n := by omega
    obtain ⟨v,head,ix,step⟩ := item k lt s h
    have plus := advance (B := B) v idx k ix (by omega)
    obtain ⟨t,tail,last⟩ := ih (k+1) (by omega) (v.setVar idx (k+1)) step (by omega)
    obtain ⟨now,bound⟩ := counter k s h
    have cond := evalB_condLt (read_scalar now (lt.trans small)) (read_scalar bound small)
    have yes : (Cond.lt (.var idx) (.var lim)).evalB B s=some true := by simpa [lt] using cond
    obtain ⟨h₁,b₁,first⟩ := head.seq plus
    obtain ⟨h₂,b₂,rest⟩ := tail
    have finished := BigStepB.while_true yes first rest
    refine ⟨t,⟨_,?_,finished⟩,last⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot lt]
    change 1+3+h₁+h₂ ≤ _
    omega
theorem weighted_range {B n : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (cost : ℕ → ℕ)
    (small : n < B) (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s → ∃ t, Lax808846Proofs.Reasoning.Run B body s t (cost k) ∧
      t.vars idx=k ∧ I (k+1) (t.setVar idx (k+1))) (s : Env) (init : I 0 (s.setVar idx 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (forRange idx lim body) s t
      ((∑ j ∈ Finset.range n, (cost j+8))+6) ∧ I n t := by
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := idx) (evalB_lit (σ := s) (show 0 < B by omega))
  obtain ⟨t,run,last⟩ := weighted_from idx lim body I cost small counter item 0 (by omega) _ init
  have eq : Finset.Ico 0 n=Finset.range n := by ext j; simp
  exact ⟨t,(zero.seq run).mono (by rw [eq]; change 2+(_+4) ≤ _; omega),last⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.WeightedDisjunction
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
/-- Fold a finite family of Boolean answers while allowing each iteration its
own certified cost. A prior answer in the accumulator survives the loop. -/
theorem weighted_disjunction {B n : ℕ} (idx limit acc output : String) (body : Com) (P : Env → Prop) (s : Env)
    (start : Bool) (f : Fin n → Bool) (cost : ℕ → ℕ) (small : n < B) (one : 1 < B)
    (ci : idx≠acc) (li : limit≠idx) (la : limit≠acc) (keepI : idx∉body.wvars) (keepL : limit∉body.wvars) (keepA : acc∉body.wvars)
    (input : P s) (length : s.vars limit=n) (initial : s.vars acc=start.toNat)
    (set : ∀ u, P u → ∀ name, name=idx ∨ name=acc → ∀ v, P (u.setVar name v))
    (item : ∀ i : Fin n, ∀ u, P u → u.vars idx=i.val →
      ∃ t, Lax808846Proofs.Reasoning.Run B body u t (cost i.val) ∧ P t ∧ t.vars output=(f i).toNat) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (collectAnswer idx limit acc output body) s t
      ((∑ i ∈ Finset.range n,(cost i+12))+6) ∧ P t ∧ t.vars acc=(start || (List.finRange n).any f).toNat := by
  let I k (u : Env) := u.vars idx=k ∧ u.vars limit=n ∧ u.vars acc=(start || anyThrough f k).toNat ∧ P u
  have no : anyThrough f 0=false := by simp [anyThrough]
  have init : I 0 (s.setVar idx 0) :=
    ⟨by simp,by simpa [Env.setVar,li] using length,by simpa [Env.setVar,Ne.symm ci,no] using initial,set _ input _ (Or.inl rfl) _⟩
  have each k (hk : k < n) u (h : I k u) :
      ∃ v, Lax808846Proofs.Reasoning.Run B (.seq body (.assign acc (.or (.var acc) (.var output)))) u v (cost k+4) ∧
        v.vars idx=k ∧ I (k+1) (v.setVar idx (k+1)) := by
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨atK,size,mask,ctx⟩ := h
    obtain ⟨t,run,keep,flag⟩ := item i u ctx atK
    have before := (run.frame_var acc keepA).trans mask
    have append := evalB_bin (op := .or) (read_scalar before (bool_word _ one)) (read_scalar flag (bool_word _ one))
      (by rw [or_word]; exact bool_word _ one)
    rw [or_word] at append
    have save := Lax808846Proofs.Reasoning.Run.assign (x := acc) append
    let v := t.setVar acc ((start || anyThrough f k) || f i).toNat
    have ix : v.vars idx=k := by simpa [v,Env.setVar,ci] using (run.frame_var _ keepI).trans atK
    have eq : anyThrough f (k+1)=(anyThrough f k || f i) := any_succ f i
    refine ⟨v,run.seq save,ix,by simp,?_,?_,set _ (set _ keep _ (Or.inr rfl) _) _ (Or.inl rfl) _⟩
    · simpa [v,Env.setVar,la,li] using (run.frame_var _ keepL).trans size
    · simp [v,Env.setVar,Ne.symm ci,eq,Bool.or_assoc]
  obtain ⟨t,run,last⟩ := weighted_range idx limit (.seq body (.assign acc (.or (.var acc) (.var output)))) I
    (fun k => cost k+4) small (fun _ _ h => ⟨h.1,h.2.1⟩) each s init
  exact ⟨t,run,last.2.2.2,by simpa only [any_done] using last.2.2.1⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.EmptyRepeatMachine
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
theorem fin_any_range (f : ℕ → Bool) (n : ℕ) :
    (List.finRange n).any (fun i => f i.val)=(List.range n).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and,List.mem_range]
  constructor
  · rintro ⟨i,h⟩; exact ⟨i.val,i.isLt,h⟩
  · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,h⟩
theorem empty_native {B q C d : ℕ} (x y z : Reg q) (w : Word q) (s : Env) (ctx : MatchContext C d x y z w s)
    (limits : MatchLimits B C d x y z w.length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B emptyScan s t (emptyTime (positions x).length (positions z).length w.length) ∧
      t.vars "decision"=(MatrixRangeIndex.emptyRepeat x y z w (directIndex x w) (directIndex z w)).toNat := by
  let n := w.length
  let F := splitResult x z w
  let C0 := splitTime (positions x).length (positions z).length
  have wide := limits.first.wide
  have one : 1 < B := by omega
  have fits : n+1 < B := by dsimp [n]; omega
  have size := Lax808846Proofs.Reasoning.Run.assign (x := "splitCount") (evalB_bin (op := .add)
    (read_scalar ctx.textSize (by omega : w.length < B)) (evalB_lit one) fits)
  let u := s.setVar "splitCount" (n+1)
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "decision") (evalB_lit (σ := u) (by omega : 0 < B))
  let a := u.setVar "decision" 0
  have ready := ctx.frame (size.seq init) (by decide)
  obtain ⟨v,scan,done,answer⟩ := weighted_disjunction "splitIndex" "splitCount" "decision" "accepted" splitBody (MatchContext C d x y z w) a
    false (fun i : Fin (n+1) => F i.val) (fun _ => C0) fits one (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ready (by simp [a,u]) (by simp [a])
    (fun t h name cases v => by rcases cases with rfl|rfl <;> exact h.set _ _ (by decide))
    (fun i t h ix => by
      obtain ⟨v,run,value⟩ := split_native x y z w t h limits ix (by have := i.isLt; change i.val ≤ n; omega)
      exact ⟨v,run,h.frame run (by decide),value⟩)
  simp only [Bool.false_or,fin_any_range] at answer
  have head := done.index.middle.final.get (startPosition y)
  have null : (v.arrs "nullY")[0]?=some y.matchEpsilon.toNat := by
    simpa [yPort,continuation,startPosition,positions] using head
  have gate := evalB_bin (op := .and) (evalB_get (evalB_lit (σ := v) (show 0 < B by omega)) null (bool_word _ one))
    (read_scalar answer (bool_word _ one)) (by rw [and_word]; exact bool_word _ one)
  rw [and_word] at gate
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "decision") gate
  refine ⟨_,(size.seq (init.seq (scan.seq save))).mono ?_,by simp [MatrixRangeIndex.emptyRepeat,F,splitResult,n] <;> rfl⟩
  change 4+(2+(((∑ _j ∈ Finset.range (n+1),(C0+12))+6)+5)) ≤ (C0+12)*(n+1)+19
  simp [Nat.mul_comm] <;> omega
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.MinRows
section
namespace BackreferenceMatching.SubstringIndex
theorem padded_level_out {n : ℕ} (v : Fin n → ℕ) (k i : ℕ) (past : n ≤ i) :
    minLevel (padded v) k i=0 := by
  induction k generalizing i with
  | zero => simp [minLevel,padded,show ¬i < n by omega]
  | succ k ih => simp [minLevel,ih i past]
theorem padded_level_clamp {n : ℕ} (v : Fin n → ℕ) (k i : ℕ) :
    minLevel (padded v) k (min i n)=minLevel (padded v) k i := by
  by_cases small : i ≤ n
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega),padded_level_out _ _ _ (le_refl _),padded_level_out _ _ _ (by omega)]
theorem min_level_bound {n B : ℕ} (v : Fin n → ℕ) (pos : 0 < B) (fits : ∀ i, v i < B) (k i : ℕ) :
    minLevel (padded v) k i < B := by
  induction k generalizing i with
  | zero => unfold minLevel padded; split <;> solve | apply fits | exact pos
  | succ k ih => exact (min_le_left _ _).trans_lt (ih i)
theorem padded_query {n : ℕ} (v : ℕ → ℕ) {a b : ℕ} (nonempty : a < b) (inside : b ≤ n) :
    intervalMin (padded (fun i : Fin n => v i.val)) a b=intervalMin v a b := by
  let f := padded (fun i : Fin n => v i.val)
  have same (t : ℕ) : t ≤ intervalMin f a b ↔ t ≤ intervalMin v a b := by
    rw [interval_min_spec _ nonempty,interval_min_spec _ nonempty]
    have eq (i : ℕ) (j : i < b) : f i=v i := by simp [f,padded,j.trans_le inside]
    exact ⟨fun h i l r => by rw [←eq i r]; exact h i l r,fun h i l r => by rw [eq i r]; exact h i l r⟩
  exact le_antisymm ((same _).mp (le_refl _)) ((same _).mpr (le_refl _))
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.MinRowMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem minimum_row {B n : ℕ} (v : Fin n → ℕ) (bank : String) (ne : bank≠"minScratch") (k : ℕ) (s : Env)
    (len : s.vars "length"=n+1) (last : s.vars "lastPos"=n) (off : s.vars "rowStart"=k*(n+1)) (span : s.vars "span"=2^k)
    (nf : n+1 < B) (stride : n+2^k < B) (capacity : (k+1)*(n+1) < B) (fit : ∀ i, v i < B)
    (data : Rows s bank (fun a (i : Fin (n+1)) => minLevel (padded v) a i.val) (k+1))
    (room : n+1 ≤ (s.arrs "minScratch").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (computeMinRow bank) s t (30*(n+1)+6) ∧
      Window t "minScratch" (n+1) (fun i => minLevel (padded v) (k+1) i.val) := by
  let dest := "minScratch"
  let g := minLevel (padded v) k
  let pos := fun (i : Fin (n+1)) => (⟨min (i.val+2^k) n,by omega⟩ : Fin (n+1))
  have valBound (i : ℕ) : g i < B := min_level_bound v (by omega) fit k i
  rw [Nat.succ_mul] at capacity
  have idx := ReadAt.index (dst := dest) (s := s) nf
  have lastReg := ReadAt.scalar (B := B) (n := n+1) (dst := dest) "lastPos" n (by decide) last (by omega)
  have spanReg := ReadAt.scalar (B := B) (n := n+1) (dst := dest) "span" (2^k) (by decide) span (by omega)
  have base := ReadAt.scalar (B := B) (n := n+1) (dst := dest) "rowStart" (k*(n+1)) (by decide) off (by omega)
  have sum := ReadAt.bin .add idx spanReg (fun i => by change i.val+2^k < B; have := i.isLt; omega)
  have gap := ReadAt.bin .sub lastReg sum (fun i => by change n-(i.val+2^k) < B; omega)
  have clip := ReadAt.bin .sub lastReg gap (fun i => by change n-(n-(i.val+2^k)) < B; omega)
  have clipped : ReadAt B dest s rightCell (fun i => (pos i).val) := by
    intro i t p same
    exact (clip i t p same).trans (congrArg some (by change n-(n-(i.val+2^k))=min (i.val+2^k) n; omega))
  have leftAddr := ReadAt.bin .add base idx (fun i => by change k*(n+1)+i.val < B; have := i.isLt; omega)
  have rightAddr := ReadAt.bin .add base clipped (fun i => by change k*(n+1)+(pos i).val < B; have := (pos i).isLt; omega)
  have left := leftAddr.load ne (data k (by omega)) (fun i => valBound i.val)
  have right := rightAddr.load ne (fun i => data k (by omega) (pos i)) (fun i => valBound (pos i).val)
  have minus := ReadAt.bin .sub left right (fun i => by change g i.val-g (pos i).val < B; have := valBound i.val; omega)
  have lesser := ReadAt.bin .sub left minus (fun i => by change g i.val-(g i.val-g (pos i).val) < B; have := valBound i.val; omega)
  have read : ReadAt B dest s (smaller (rowCell bank (.var "index")) (rowCell bank rightCell))
      (fun i : Fin (n+1) => minLevel (padded v) (k+1) i.val) := by
    intro i t p same
    apply (lesser i t p same).trans
    apply congrArg some
    change g i.val-(g i.val-g (min (i.val+2^k) n))=min (g i.val) (g (i.val+2^k))
    rw [show g (min (i.val+2^k) n)=g (i.val+2^k) from padded_level_clamp v k (i.val+2^k)]
    omega
  exact map_native _ _ _ len nf room read
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.MinQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem minimum_query {B n R : ℕ} (v : ℕ → ℕ) (bank : String) (a b : ℕ) (ab : a < b) (fit : b ≤ n)
    (s : Env) (lo : s.vars "low"=a) (hi : s.vars "end"=b) (step : s.vars "stride"=n+1)
    (values : ∀ i, i < n → v i < B) (nf : n+1 < B) (rf : R < B) (bankFit : R*(n+1) < B)
    (kf : (b-a).log2 < R) (logEntry : (s.arrs "logs")[b-a]?=some (b-a).log2)
    (power : Window s "powers" R (fun t => 2^t.val))
    (archive : Rows s bank (fun k (i : Fin (n+1)) => minLevel (padded (fun j : Fin n => v j.val)) k i.val) R) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (selectMin bank) s t 30 ∧ t.vars "minimum"=intervalMin v a b := by
  let k := (b-a).log2
  let d := 2^k
  let g := minLevel (padded (fun j : Fin n => v j.val)) k
  have ds : d ≤ b-a := Nat.log2_self_le (by omega)
  have dpos : 0 < d := by dsimp [d]; positivity
  have lowBound (i : ℕ) : g i < B := min_level_bound _ (by omega) (fun j => values j.val j.isLt) k i
  have rk : k < R := kf
  have level := Lax808846Proofs.Reasoning.Run.assign (x := "rmqLevel") (evalB_get
    (evalB_bin (op := .sub) (read_scalar hi (by omega)) (read_scalar lo (by omega)) (show b-a < B by omega))
    logEntry (rk.trans rf))
  let t₁ := s.setVar "rmqLevel" k
  have k₁ : t₁.vars "rmqLevel"=k := by simp [t₁]
  have pow := Lax808846Proofs.Reasoning.Run.assign (x := "rmqWidth") (evalB_get (read_scalar k₁ (rk.trans rf))
    (show (t₁.arrs "powers")[k]?=some d from power.get ⟨k,rk⟩) (by omega))
  let t₂ := t₁.setVar "rmqWidth" d
  have room := (Nat.mul_le_mul_right (n+1) rk).trans_lt bankFit
  rw [Nat.succ_mul] at room
  have mul := Lax808846Proofs.Reasoning.Run.assign (x := "rmqBase") (evalB_bin (op := .mul)
    (read_scalar (show t₂.vars "rmqLevel"=k by simp [t₂,t₁]) (rk.trans rf))
    (read_scalar (show t₂.vars "stride"=n+1 by simpa [t₂,t₁] using step) nf) (show k*(n+1) < B by omega))
  let t₃ := t₂.setVar "rmqBase" (k*(n+1))
  have base₃ : t₃.vars "rmqBase"=k*(n+1) := by simp [t₃]
  have addr₁ := evalB_bin (op := .add) (read_scalar base₃ (by omega))
    (read_scalar (show t₃.vars "low"=a by simpa [t₃,t₂,t₁] using lo) (by omega)) (show k*(n+1)+a < B by omega)
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "leftVal")
    (evalB_get addr₁ (show (t₃.arrs bank)[k*(n+1)+a]?=some (g a) from archive k rk ⟨a,by omega⟩) (lowBound _))
  let t₄ := t₃.setVar "leftVal" (g a)
  have minus := evalB_bin (op := .sub)
    (read_scalar (show t₄.vars "end"=b by simpa [t₄,t₃,t₂,t₁] using hi) (by omega))
    (read_scalar (show t₄.vars "rmqWidth"=d by simp [t₄,t₃,t₂]) (by omega)) (show b-d < B by omega)
  have addr₂ := evalB_bin (op := .add) (read_scalar (show t₄.vars "rmqBase"=k*(n+1) by simp [t₄,t₃]) (by omega))
    minus (show k*(n+1)+(b-d) < B by omega)
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "rightVal") (evalB_get addr₂
    (show (t₄.arrs bank)[k*(n+1)+(b-d)]?=some (g (b-d)) from archive k rk ⟨b-d,by omega⟩) (lowBound _))
  let t₅ := t₄.setVar "rightVal" (g (b-d))
  have x := read_scalar (show t₅.vars "leftVal"=g a by simp [t₅,t₄]) (lowBound _)
  have y := read_scalar (show t₅.vars "rightVal"=g (b-d) by simp [t₅]) (lowBound _)
  have sub := evalB_bin (op := .sub) x y (show g a-g (b-d) < B by have := lowBound a; omega)
  have out := Lax808846Proofs.Reasoning.Run.assign (x := "minimum") (evalB_bin (op := .sub) x sub
    (show g a-(g a-g (b-d)) < B by have := lowBound a; omega))
  refine ⟨_,level.seq (pow.seq (mul.seq (first.seq (second.seq out)))),?_⟩
  change (t₅.setVar "minimum" (g a-(g a-g (b-d)))).vars "minimum"=_
  change g a-(g a-g (b-d))=intervalMin v a b
  rw [←padded_query v (n := n) ab fit]
  change g a-(g a-g (b-d))=min (g a) (g (b-d))
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
structure QuerySpace (B n : ℕ) (s : Env) : Prop where
  length : s.vars "length"=n
  stride : s.vars "stride"=n+1
  logs : Window s "logs" (n+1) (fun i => i.val.log2)
  powers : Window s "powers" (n.log2+1) (fun i => 2^i.val)
  fits : n+1 < B
  levels : n.log2+1 < B
  rows : (n.log2+1)*(n+1) < B
theorem QuerySpace.copy {B n : ℕ} {s t : Env} (p : QuerySpace B n s) (l : t.vars "length"=s.vars "length")
    (stride : t.vars "stride"=s.vars "stride") (logs : t.arrs "logs"=s.arrs "logs") (pow : t.arrs "powers"=s.arrs "powers") :
    QuerySpace B n t := ⟨l.trans p.length,stride.trans p.stride,p.logs.copy logs,p.powers.copy pow,p.fits,p.levels,p.rows⟩
private theorem read_pair {q B : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (i j : ℕ)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (nf : w.length+1 < B)
    (iv : s.vars "queryI"=i) (jv : s.vars "queryJ"=j) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (fetchPair names.ranks) s t 6 ∧
      t.vars "rankA"=rankOfStart w i ∧ t.vars "rankB"=rankOfStart w j := by
  have lf := (rank_fits w i).trans_lt (show w.length < B by omega)
  have rf := (rank_fits w j).trans_lt (show w.length < B by omega)
  have left := Lax808846Proofs.Reasoning.Run.assign (x := "rankA") (evalB_get (read_scalar iv (by omega))
    (tables.rank.get ⟨i,by omega⟩) lf)
  let a := s.setVar "rankA" (rankOfStart w i)
  have right := Lax808846Proofs.Reasoning.Run.assign (x := "rankB")
    (evalB_get (read_scalar (show a.vars "queryJ"=j by simpa [a] using jv) (by omega))
      (show (a.arrs names.ranks)[j]?=some (rankOfStart w j) from tables.rank.get ⟨j,by omega⟩) rf)
  exact ⟨_,left.seq right,by simp [a],by simp⟩
private theorem ordered_endpoints {B x y : ℕ} (s : Env) (a : s.vars "rankA"=x) (b : s.vars "rankB"=y)
    (xf : x < B) (yf : y < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B endpoints s t 12 ∧ t.vars "low"=min x y ∧ t.vars "end"=max x y := by
  have u := read_scalar a xf
  have v := read_scalar b yf
  have sub := evalB_bin (op := .sub) u v (show x-y < B by omega)
  have low := Lax808846Proofs.Reasoning.Run.assign (x := "low")
    (evalB_bin (op := .sub) u sub (show x-(x-y) < B by omega))
  let t := s.setVar "low" (x-(x-y))
  have u' := read_scalar (show t.vars "rankA"=x by simpa [t] using a) xf
  have v' := read_scalar (show t.vars "rankB"=y by simpa [t] using b) yf
  have gap := evalB_bin (op := .sub) v' u' (show y-x < B by omega)
  have high := Lax808846Proofs.Reasoning.Run.assign (x := "end")
    (evalB_bin (op := .add) u' gap (show x+(y-x) < B by omega))
  exact ⟨_,low.seq high,by simp [t]; omega,by simp; omega⟩
theorem lce_native {B q : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (i j : ℕ)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (iv : s.vars "queryI"=i) (jv : s.vars "queryJ"=j)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (lceLookup names) s t 52 ∧ t.vars "minimum"=rankLCE w i j := by
  let a := rankOfStart w i
  let b := rankOfStart w j
  have bound := space.fits
  have af := rank_fits w i
  have bf := rank_fits w j
  obtain ⟨u,pair,ra,rb⟩ := read_pair w s names i j hi hj bound iv jv tables
  have cond := evalB_condEq (read_scalar (B := B) ra (by omega)) (read_scalar rb (by omega))
  let test := Cond.eq (.var "rankA") (.var "rankB")
  change test.evalB B u=some (a==b) at cond
  by_cases equal : a=b
  · have length := (pair.frame_var "length" (by change "length"∉(fetchPair "x").wvars; decide)).trans space.length
    have idx := (pair.frame_var "queryI" (by change "queryI"∉(fetchPair "x").wvars; decide)).trans iv
    have sub := Lax808846Proofs.Reasoning.Run.assign (x := "minimum") (evalB_bin (op := .sub)
      (read_scalar length (by omega)) (read_scalar idx (by omega)) (show w.length-i < B by omega))
    have run := Lax808846Proofs.Reasoning.Run.ite_true (b := test) (d := .seq endpoints (selectMin names.heights))
      (cond.trans (congrArg some (by simp [equal]))) sub
    refine ⟨_,(pair.seq run).mono (by decide),?_⟩
    change (u.setVar "minimum" (w.length-i)).vars "minimum"=(if a=b then _ else _)
    simp [equal]
  · have lt : min a b < max a b := by omega
    have within : max a b ≤ w.length := by change max (rankOfStart w i) (rankOfStart w j) ≤ _; omega
    obtain ⟨v,ends,l,h⟩ := ordered_endpoints (B := B) u ra rb (af.trans_lt (by omega)) (bf.trans_lt (by omega))
    have before := pair.seq ends
    have stride := (before.frame_var "stride" (by change "stride"∉(Com.seq (fetchPair "x") endpoints).wvars; decide)).trans space.stride
    let lo := min a b
    let top := max a b
    have range : top-lo ≤ w.length := by dsimp [top,lo]; omega
    have logSmall : (top-lo).log2 < w.length.log2+1 := by
      apply (Nat.log2_lt (by dsimp [top,lo]; omega : top-lo≠0)).mpr
      exact range.trans_lt Nat.lt_log2_self
    have useLog : (v.arrs "logs")[top-lo]?=some (top-lo).log2 := by
      rw [before.frame_arr "logs" (by change "logs"∉([] : List String); decide)]
      exact space.logs.get ⟨_,by omega⟩
    have memory := tables.heightMin.copy (before.frame_arr names.heights (by change _∉([] : List String); simp))
    obtain ⟨t,minimum,out⟩ := minimum_query (heightAt w) names.heights lo top lt within v l h stride
      (fun x _ => by have sz := ((heights_ok w x _).mp (le_refl _)).1; omega) bound space.levels space.rows logSmall useLog
      (space.powers.copy (before.frame_arr _ (by change "powers"∉([] : List String); decide))) memory
    have answer := Lax808846Proofs.Reasoning.Run.ite_false (b := test) (c := .assign "minimum" (.sub (.var "length") (.var "queryI")))
      (cond.trans (congrArg some (by simp [equal]))) (ends.seq minimum)
    refine ⟨t,pair.seq answer,?_⟩
    change t.vars "minimum"=(if a=b then _ else intervalMin _ lo top)
    rwa [if_neg equal]
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.PowerUniqueness
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
private theorem disjoint_groups {X Y : Type} (f : X → List Y) {xs : List X} (unique : xs.Nodup)
    (items : ∀ x∈xs, (f x).Nodup) (separate : ∀ a b y, y∈f a → y∈f b → a=b) : (xs.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨items,unique.imp ?_⟩
  intro a b ne
  apply List.disjoint_left.mpr
  intro y ha hb
  exact ne (separate a b y ha hb)
private theorem probe_location {w : List α} (D : PowerIndex w) {p b : ℕ} {r : PowerRecord}
    (mem : r∈probeRecords D p b) : r.period=p ∧ ∃ A : AgreementBand w p,
      b=gridAfter A.lo p ∧ A.lo ≤ r.start ∧ r.start+p ≤ A.hi := by
  dsimp only [probeRecords] at mem
  split at mem
  · rename_i yes
    obtain ⟨fit,canon,wide,_⟩ := yes
    let A := bandAt (D.left_ok p b fit) (D.right_ok p b fit)
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨lo,_,last⟩ := (mem_alignments A.lo A.hi p i wide).mp hit
    exact ⟨rfl,A,canon,lo,last⟩
  · simp at mem
private theorem probe_nodup {w : List α} (D : PowerIndex w) (p b : ℕ) : (probeRecords D p b).Nodup := by
  dsimp only [probeRecords]
  split
  · apply List.Nodup.map (fun _ _ eq => congrArg PowerRecord.start eq)
    apply List.Nodup.map (fun _ _ eq => Nat.add_left_cancel eq)
    exact List.nodup_range
  · exact List.nodup_nil
theorem records_nodup {w : List α} (D : PowerIndex w) : (records D).Nodup := by
  apply disjoint_groups _ List.nodup_range
  · intro u _
    apply disjoint_groups _ List.nodup_range (fun z _ => probe_nodup D (u+1) (z*(u+1)))
    intro x y r hx hy
    obtain ⟨_,A,ax,al,ar⟩ := probe_location D hx
    obtain ⟨_,B,bx,bl,br⟩ := probe_location D hy
    have same := A.unique B (b := r.start) ⟨al,by omega⟩ ⟨bl,by omega⟩
    have eq : x*(u+1)=y*(u+1) := ax.trans ((congrArg (fun n => gridAfter n (u+1)) same.1).trans bx.symm)
    exact Nat.eq_of_mul_eq_mul_right (by omega) eq
  · intro x y r hx hy
    obtain ⟨i,_,u⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,_,v⟩ := List.mem_flatMap.mp hy
    have p := (probe_location D u).1
    have q := (probe_location D v).1
    omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.RecordBudget
section
namespace BackreferenceMatching.Repetition
private theorem lift_records {α : Type} {w : List α} (rs : List PowerRecord)
    (ok : ∀ r∈rs, ∃ P : LocalPower w, P.record=r) :
    ∃ ps : List (LocalPower w), ps.map LocalPower.record=rs := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨P,eq⟩ := ok r (by simp)
    obtain ⟨ps,h⟩ := ih (fun t ht => ok t (by simp [ht]))
    exact ⟨P::ps,by simp [eq,h]⟩
private theorem list_to_set_sum {X : Type} [DecidableEq X] (f : X → ℕ) (xs : List X) (distinct : xs.Nodup) :
    (xs.map f).sum=∑ x∈xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    simp [ih tail,fresh]
/-- The actual scan visits each candidate once, with total unary input
length bounded by the primitive-square charging argument. -/
theorem record_exponents {α : Type} {w : List α} (D : PowerIndex w) :
    ((records D).map PowerRecord.exponent).sum ≤ 4*(w.length+1)*(w.length.log2+1) := by
  classical
  obtain ⟨ps,same⟩ := lift_records (records D) (fun r h => (all_records D r).mp h)
  have distinct := records_nodup D
  rw [←same] at distinct ⊢
  have unique : ps.Nodup := List.Nodup.of_map _ distinct
  have eq : ((ps.map LocalPower.record).map PowerRecord.exponent).sum=(ps.map LocalPower.exponent).sum := by
    simp [List.map_map,Function.comp_def,LocalPower.record]
  rw [eq,list_to_set_sum _ _ unique]
  exact total_exponents ps.toFinset
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.RecordArgumentMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
theorem record_inside {X : Type} {w : List X} {r : PowerRecord}
    (represented : ∃ P : LocalPower w, P.record=r) : 2 ≤ r.exponent ∧ r.start+r.period*r.exponent ≤ w.length := by
  obtain ⟨P,rfl⟩ := represented
  have eq := congrArg List.length P.decomposition
  simp only [List.length_append,copies_length] at eq
  exact ⟨P.atLeastTwo,by change P.leftPart.length+P.root.length*P.exponent ≤ _; rw [Nat.mul_comm]; omega⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordBufferMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def recordBanks : List String := ["savedStart","savedPeriod","savedExponent"]
theorem RecordBuffer.frame {xs : List PowerRecord} {s t : Env} (h : RecordBuffer s xs)
    (len : t.vars "numRecords"=s.vars "numRecords") (arr : ∀ x, x∈recordBanks → t.arrs x=s.arrs x) : RecordBuffer t xs := by
  refine ⟨len.trans h.count,?_⟩
  intro i r hr
  have eq : recordCell t i=recordCell s i := by
    simp only [recordCell,arr "savedStart" (by decide),arr "savedPeriod" (by decide),arr "savedExponent" (by decide)]
  exact eq.trans (h.cell i r hr)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordLocations
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure ValidLocation (n : ℕ) (r : PowerRecord) : Prop where
  period : 0 < r.period
  copies : 2 ≤ r.exponent
  bound : r.start+r.exponent*r.period ≤ n
theorem generated_location {A : Type} {w : List A} (D : PowerIndex w) {r : PowerRecord} (hit : r∈records D) :
    ValidLocation w.length r := by
  obtain ⟨P,rfl⟩ := (all_records D r).mp hit
  have size := congrArg List.length P.decomposition
  simp only [List.length_append,copies_length] at size
  exact ⟨List.length_pos_iff.mpr P.primitive.1,P.atLeastTwo,by change P.leftPart.length+P.exponent*P.root.length ≤ w.length; omega⟩
theorem ValidLocation.root_bound {n : ℕ} {r : PowerRecord} (h : ValidLocation n r) : r.start+r.period ≤ n := by
  have p := Nat.mul_le_mul_right r.period (show 1 ≤ r.exponent by have := h.copies; omega)
  simp only [Nat.one_mul] at p
  have := h.bound; omega
theorem ValidLocation.exponent_bound {n : ℕ} {r : PowerRecord} (h : ValidLocation n r) : r.exponent ≤ n := by
  have e := Nat.mul_le_mul_left r.exponent h.period
  simp only [Nat.mul_one] at e
  have := h.bound; omega
theorem record_entries {s : Env} {i : ℕ} {r : PowerRecord} (val : recordCell s i=some r) :
    (s.arrs "savedStart")[i]?=some r.start ∧ (s.arrs "savedPeriod")[i]?=some r.period ∧ (s.arrs "savedExponent")[i]?=some r.exponent := by
  cases ha : (s.arrs "savedStart")[i]? with
  | none => simp [recordCell,ha] at val
  | some a =>
    cases hp : (s.arrs "savedPeriod")[i]? with
    | none => simp [recordCell,ha,hp] at val
    | some p =>
      cases he : (s.arrs "savedExponent")[i]? with
      | none => simp [recordCell,ha,hp,he] at val
      | some e =>
        simp only [recordCell,ha,hp,he,Option.bind_some,Option.pure_def,Option.some.injEq] at val
        cases val; exact ⟨rfl,rfl,rfl⟩
structure RecordPositions (s : Env) (r : PowerRecord) : Prop where
  start : s.vars "recordStart"=r.start
  rootEnd : s.vars "rootEnd"=r.start+r.period
  finish : s.vars "recordEnd"=r.start+r.exponent*r.period
  exponent : s.vars "exponent"=r.exponent
def locationRegs := ["recordStart","rootEnd","recordEnd","exponent"]
theorem RecordPositions.copy {r : PowerRecord} {s t : Env} (p : RecordPositions s r)
    (eq : ∀ x∈locationRegs,t.vars x=s.vars x) : RecordPositions t r :=
  ⟨(eq _ (by decide)).trans p.start,(eq _ (by decide)).trans p.rootEnd,(eq _ (by decide)).trans p.finish,(eq _ (by decide)).trans p.exponent⟩
theorem location_native {B n i : ℕ} (s : Env) (r : PowerRecord) (valid : ValidLocation n r) (small : n < B)
    (cell : recordCell s i=some r) (counter : s.vars "recordIndex"=i) (ifit : i < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B loadLocation s t 20 ∧ RecordPositions t r := by
  have root := valid.root_bound
  have stop := valid.bound
  have exp := valid.exponent_bound
  obtain ⟨first,period,power⟩ := record_entries cell
  have start := Lax808846Proofs.Reasoning.Run.assign (x := "recordStart") (evalB_get (read_scalar counter ifit) first (show r.start < B by omega))
  let a := s.setVar "recordStart" r.start
  have putP := Lax808846Proofs.Reasoning.Run.assign (x := "period") (evalB_get
    (read_scalar (show a.vars "recordIndex"=i by simpa [a] using counter) ifit)
    (show (a.arrs "savedPeriod")[i]?=some r.period from period) (show r.period < B by omega))
  let b := a.setVar "period" r.period
  have putE := Lax808846Proofs.Reasoning.Run.assign (x := "exponent") (evalB_get
    (read_scalar (show b.vars "recordIndex"=i by simpa [b,a] using counter) ifit)
    (show (b.arrs "savedExponent")[i]?=some r.exponent from power) (show r.exponent < B by omega))
  let c := b.setVar "exponent" r.exponent
  have endOne := Lax808846Proofs.Reasoning.Run.assign (x := "rootEnd") (evalB_bin (op := .add)
    (read_scalar (show c.vars "recordStart"=r.start by simp [c,b,a]) (show r.start < B by omega))
    (read_scalar (show c.vars "period"=r.period by simp [c,b]) (show r.period < B by omega)) (root.trans_lt small))
  let v := c.setVar "rootEnd" (r.start+r.period)
  have span := evalB_bin (op := .mul)
    (read_scalar (show v.vars "exponent"=r.exponent by simp [v,c]) (show r.exponent < B by omega))
    (read_scalar (show v.vars "period"=r.period by simp [v,c,b]) (show r.period < B by omega)) (show r.exponent*r.period < B by omega)
  have endAll := Lax808846Proofs.Reasoning.Run.assign (x := "recordEnd") (evalB_bin (op := .add)
    (read_scalar (show v.vars "recordStart"=r.start by simp [v,c,b,a]) (show r.start < B by omega)) span (stop.trans_lt small))
  exact ⟨_,(start.seq (putP.seq (putE.seq (endOne.seq endAll)))).mono (by decide),
    by simp [v,c,b,a],by simp [v],by simp,by simp [v,c]⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.RecordQueries
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
variable {q : ℕ}
structure RecordMatrices (s : Env) (x y z : Reg q) (w : Word q) (r : PowerRecord) : Prop where
  beforeX : Square s "prefixX" 0 ((directIndex x w).fetch 0 r.start)
  rootX : Square s "rootX" 0 ((directIndex x w).fetch r.start r.period)
  rootY : Square s "rootY" 0 ((directIndex y w).fetch r.start r.period)
  rootZ : Square s "rootZ" 0 ((directIndex z w).fetch r.start r.period)
  afterZ : Square s "suffixMatrix" 0 ((directIndex z w).fetch (r.start+r.exponent*r.period) w.length)
theorem record_queries_native {B C d : ℕ} (x y z : Reg q) (w : Word q) (r : PowerRecord) (s : Env)
    (context : MatchContext C d x y z w s) (bounds : MatchLimits B C d x y z w.length) (places : RecordPositions s r) (valid : ValidLocation w.length r) :
    ∃ t, Lax808846Proofs.Reasoning.Run B recordQueries s t (queryCost (positions x).length (positions y).length (positions z).length) ∧
      RecordMatrices t x y z w r := by
  have hi := valid.root_bound
  obtain ⟨sP,runP,squareP⟩ := fetch_native x w xPort "origin" "recordStart" "prefixX" s
    context.index.first context.textSize context.logs bounds.first context.origin places.start
    (Nat.zero_le _) (by omega) (by decide) (by decide) (by decide) (by decide) (bounds.xRoom.trans (context.room _))
  have ctxP := context.frame runP (by decide)
  have locP := places.copy (preserve_vars runP (regs := locationRegs) (banks := []) (by decide))
  obtain ⟨sX,runX,squareX⟩ := fetch_native x w xPort "recordStart" "rootEnd" "rootX" sP
    ctxP.index.first ctxP.textSize ctxP.logs bounds.first locP.start locP.rootEnd
    (Nat.le_add_right ..) valid.root_bound (by decide) (by decide) (by decide) (by decide) (bounds.xRoom.trans (ctxP.room _))
  have ctxX := ctxP.frame runX (by decide)
  have locX := locP.copy (preserve_vars runX (regs := locationRegs) (banks := []) (by decide))
  obtain ⟨sY,runY,squareY⟩ := fetch_native y w yPort "recordStart" "rootEnd" "rootY" sX
    ctxX.index.middle ctxX.textSize ctxX.logs bounds.middle locX.start locX.rootEnd
    (Nat.le_add_right ..) valid.root_bound (by decide) (by decide) (by decide) (by decide) (bounds.yRoom.trans (ctxX.room _))
  have ctxY := ctxX.frame runY (by decide)
  have locY := locX.copy (preserve_vars runY (regs := locationRegs) (banks := []) (by decide))
  obtain ⟨sZ,runZ,squareZ⟩ := fetch_native z w zPort "recordStart" "rootEnd" "rootZ" sY
    ctxY.index.last ctxY.textSize ctxY.logs bounds.last locY.start locY.rootEnd
    (Nat.le_add_right ..) valid.root_bound (by decide) (by decide) (by decide) (by decide) (bounds.zRoom.trans (ctxY.room _))
  have ctxZ := ctxY.frame runZ (by decide)
  have locZ := locY.copy (preserve_vars runZ (regs := locationRegs) (banks := []) (by decide))
  obtain ⟨sT,runT,squareT⟩ := fetch_native z w zPort "recordEnd" "textSize" "suffixMatrix" sZ
    ctxZ.index.last ctxZ.textSize ctxZ.logs bounds.last locZ.finish ctxZ.textSize
    (valid.bound) le_rfl (by decide) (by decide) (by decide) (by decide) (bounds.zRoom.trans (ctxZ.room _))
  have tailZ := runZ.seq runT
  have tailY := runY.seq tailZ
  have tailX := runX.seq tailY
  have tail := runP.seq tailX
  refine ⟨sT,tail.mono (by unfold queryCost; omega),?_,?_,?_,?_,?_⟩
  · simpa only [Nat.sub_zero] using squareP.copy (tailX.frame_arr "prefixX" (by decide))
  · simpa only [Nat.add_sub_cancel_left] using squareX.copy (tailY.frame_arr "rootX" (by decide))
  · simpa only [Nat.add_sub_cancel_left] using squareY.copy (tailZ.frame_arr "rootY" (by decide))
  · simpa only [Nat.add_sub_cancel_left] using squareZ.copy (runT.frame_arr "rootZ" (by decide))
  · rw [direct_suffix]; exact squareT
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.DestinationMachine
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
variable {q B d : ℕ} {x y z : Reg q} {s : Env}
theorem slot_bound (u : LocalState x y z d) (positive : 0 < d) : nextSlot d (stateCoordinate u) ≤ d := by
  rcases u with i | (⟨p,i⟩|i)
  · change 1 ≤ d; omega
  · have fit := p.isLt; by_cases last : p.val=d <;> simp [nextSlot,stateCoordinate,last] <;> omega
  · change 1 ≤ d; omega
theorem slot_eval (u : LocalState x y z d) (src : SourceCoord s (stateCoordinate u)) (n : Sizes B d s x y z) :
    slotChoice.eval B s=some (nextSlot d (stateCoordinate u)) := by
  have two := n.two
  have df := n.df
  rcases u with i | (⟨p,i⟩|i)
  · rw [slotChoice,tag_zero _ _ _ src.tagValue two]; exact evalB_lit (by change 1 < B; omega)
  · rw [slotChoice,tag_one _ _ _ src.tagValue two]
    have v := read_scalar (show s.vars "fromPhase"=p.val from src.phaseValue) (p.isLt.trans df)
    have test := evalB_condEq v (read_scalar n.limit (show d < B by omega))
    by_cases last : p.val=d
    · simpa [WordSelection.eval,test,beq_iff_eq.mpr last,nextSlot,stateCoordinate,last] using evalB_lit (σ := s) (by omega : 0 < B)
    · have add := evalB_bin (op := .add) v (evalB_lit (show 1 < B by omega)) (show p.val+1 < B by have h := p.isLt; omega)
      simpa [WordSelection.eval,test,beq_eq_false_iff_ne.mpr last,nextSlot,stateCoordinate,last] using add
  · rw [slotChoice,tag_two _ _ _ src.tagValue two]; exact evalB_lit (by change 1 < B; omega)
theorem destination_native (u : LocalState x y z d) (v : PhaseFree x y z) (positive : 0 < d) (s : Env)
    (src : SourceCoord s (stateCoordinate u)) (tgt : TargetCoord s (candidateCoordinate v)) (n : NetworkSize B d s x y z) :
    ∃ t, Lax808846Proofs.Reasoning.Run B destinationCode s t 42 ∧
      t.vars "destinationNo"=((numberStates x y z d) (enterPhase d (nextPhase u) v)).val := by
  let slot := nextSlot d (stateCoordinate u)
  have next := slotChoice.written s "slotNumber" (slot_eval u src n.toSizes)
  let t := s.setVar "slotNumber" slot
  have two := n.two
  have df := n.df
  have sl : slot < B := (slot_bound u positive).trans_lt (by omega)
  have target : TargetCoord t (candidateCoordinate v) :=
    ⟨by simpa [t] using tgt.tagValue,by simpa [t] using tgt.posValue,by simpa [t] using tgt.phaseValue⟩
  let sx := (positions x).length
  let sy := (positions y).length
  have packed : packDestination sx sy d (stateCoordinate u) (candidateCoordinate v) < B := by
    rw [packed_dest positive]; exact ((numberStates x y z d) _).isLt.trans n.numFit
  have choice : destChoice.eval B t=some (packDestination sx sy d (stateCoordinate u) (candidateCoordinate v)) := by
    rcases v with j | (j | j)
    · rw [destChoice,tag_zero _ _ _ target.tagValue two]
      exact read_scalar target.posValue (j.isLt.trans n.xf)
    · rw [destChoice,tag_one _ _ _ target.tagValue two]
      change sx+(j.val+sy*slot) < B at packed
      have mul := evalB_bin (op := .mul) (read_scalar (show t.vars "widthY"=sy by simpa [sy,t] using n.widthY) n.yf)
        (read_scalar (show t.vars "slotNumber"=slot by simp [t]) sl) (show sy*slot < B by omega)
      have offset := evalB_bin (op := .add) (read_scalar target.posValue (j.isLt.trans n.yf)) mul (show j.val+sy*slot < B by omega)
      exact evalB_bin (op := .add) (read_scalar (show t.vars "widthX"=sx by simpa [sx,t] using n.widthX) n.xf) offset packed
    · rw [destChoice,tag_two _ _ _ target.tagValue two]
      change sx+((d+1)*sy+j.val) < B at packed
      have base := read_scalar (show t.vars "stateBoundary"=sx+(d+1)*sy by simpa [t,sx,sy] using n.stateBound)
        (show sx+(d+1)*sy < B by omega)
      simpa [WordSelection.eval,packDestination,candidateCoordinate,Nat.add_assoc] using evalB_bin (op := .add) base
        (read_scalar (show t.vars "decodedPos"=j.val from target.posValue) (j.isLt.trans n.zf)) (show sx+(d+1)*sy+j.val < B by omega)
  have out := destChoice.written t "destinationNo" choice
  exact ⟨_,(next.seq out).mono (by decide),by simp only [Env.setVar,if_pos rfl]; exact packed_dest positive u v⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.CompactFlags
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Automata.MatrixRAM
variable {q B d : ℕ} {x y z : Reg q} {s : Env}
theorem read_zero_test {v : ℕ} {name : String} (key : s.vars name=v) (small : v < B) (one : 1 < B) :
    (isZero name).evalB B s=some (decide (v=0)).toNat := equal_bit (read_scalar key small) (evalB_lit (by omega)) one
theorem flags_eval (b : CompactBlocks x y z) (mem : CompactMemory s b) (sizes : Sizes B d s x y z)
    (u : LocalState x y z d) (src : SourceCoord s (stateCoordinate u)) :
    startChoice.eval B s=some (b.start u).toNat ∧ finalChoice.eval B s=some (b.final u).toNat := by
  have two := sizes.two
  have one : 1 < B := by omega
  have null := read_head b.nullableRoot one mem.nullRoot
  have empty := read_head b.emptyZ one mem.emptyZ
  rcases u with i | (⟨p,i⟩ | i)
  · simp only [startChoice,finalChoice,tag_zero _ _ _ src.tagValue two,WordSelection.eval,CompactBlocks.start,CompactBlocks.final]
    exact ⟨read_vec i _ src.posValue sizes.xf one (mem.pre i),
      bit_and (read_vec i _ src.posValue sizes.xf one (mem.nullX i)) (bit_and null empty one) one⟩
  · simp only [startChoice,finalChoice,tag_one _ _ _ src.tagValue two,falseBit,WordSelection.eval,CompactBlocks.start,CompactBlocks.final]
    exact ⟨evalB_lit (by omega),bit_and (bit_and (read_zero_test src.phaseValue (p.isLt.trans sizes.df) one)
      (read_vec i _ src.posValue sizes.yf one (mem.nullY i)) one) empty one⟩
  · simp only [startChoice,finalChoice,tag_two _ _ _ src.tagValue two,falseBit,WordSelection.eval,CompactBlocks.start,CompactBlocks.final]
    exact ⟨evalB_lit (by omega),read_vec i _ src.posValue sizes.zf one (mem.suffixZ i)⟩
theorem gate_eval (b : CompactBlocks x y z) (mem : CompactMemory s b) (sizes : Sizes B d s x y z)
    (u : LocalState x y z d) (v : PhaseFree x y z) (src : SourceCoord s (stateCoordinate u))
    (dst : TargetCoord s (candidateCoordinate v)) : gateChoice.eval B s=some (b.gate d u v).toNat := by
  have two := sizes.two
  have one : 1 < B := by omega
  rcases u with i | (⟨p,i⟩ | i)
  · rw [gateChoice,tag_zero _ _ _ src.tagValue two]
    have nx := read_vec i _ src.posValue sizes.xf one (mem.nullX i)
    rcases v with j | (j | j)
    · rw [xTargets,tag_zero _ _ _ dst.tagValue two]
      exact read_matrix i j _ src.posValue dst.posValue sizes.widthX sizes.xf sizes.x2 one (mem.xEdge i j)
    · rw [xTargets,tag_one _ _ _ dst.tagValue two]
      have eq : j.val=0 ↔ j=startPosition y := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      simpa only [CompactBlocks.gate,WordSelection.eval,candidateCoordinate,eq] using bit_and nx (read_zero_test dst.posValue (j.isLt.trans sizes.yf) one) one
    · rw [xTargets,tag_two _ _ _ dst.tagValue two]
      exact bit_and nx (bit_and (read_head b.nullableRoot one mem.nullRoot)
        (read_vec j _ dst.posValue sizes.zf one (mem.firstZ j)) one) one
  · rw [gateChoice,tag_one _ _ _ src.tagValue two]
    rcases v with j | (j | j)
    · rw [yTargets,tag_zero _ _ _ dst.tagValue two]; exact evalB_lit (by omega : 0 < B)
    · rw [yTargets,tag_one _ _ _ dst.tagValue two]
      have phase := read_scalar (show s.vars "fromPhase"=p.val from src.phaseValue) (p.isLt.trans sizes.df)
      have test := evalB_condEq phase (read_scalar sizes.limit (show d < B by have h := sizes.df; omega))
      by_cases last : p.val=d
      · simpa [WordSelection.eval,test,CompactBlocks.gate,last] using
          read_matrix i j _ src.posValue dst.posValue sizes.widthY sizes.yf sizes.y2 one (mem.yEdge i j)
      · have equal := equal_bit (read_scalar (show s.vars "decodedPos"=j.val from dst.posValue) (j.isLt.trans sizes.yf))
          (read_scalar (show s.vars "fromPos"=i.val from src.posValue) (i.isLt.trans sizes.yf)) one
        simpa [WordSelection.eval,test,beq_eq_false_iff_ne.mpr last,CompactBlocks.gate,last,samePos,Fin.val_inj] using equal
    · rw [yTargets,tag_two _ _ _ dst.tagValue two]
      exact bit_and (bit_and (read_zero_test src.phaseValue (p.isLt.trans sizes.df) one)
        (read_vec i _ src.posValue sizes.yf one (mem.nullY i)) one) (read_vec j _ dst.posValue sizes.zf one (mem.firstZ j)) one
  · rw [gateChoice,tag_two _ _ _ src.tagValue two]
    rcases v with j | (j | j)
    · rw [zTargets,tag_zero _ _ _ dst.tagValue two]; exact evalB_lit (by omega : 0 < B)
    · rw [zTargets,tag_one _ _ _ dst.tagValue two]; exact evalB_lit (by omega : 0 < B)
    · rw [zTargets,tag_two _ _ _ dst.tagValue two]
      exact read_matrix i j _ src.posValue dst.posValue sizes.widthZ sizes.zf sizes.z2 one (mem.zEdge i j)
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.RecordEdgeCoordinates
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def stableRegisters (code : Com) := networkRegisters.all (fun n => decide (n∉code.wvars))
theorem stable_mem {c : Com} (keep : stableRegisters c=true) : ∀ x∈networkRegisters,x∉c.wvars :=
  fun x h => of_decide_eq_true (List.all_eq_true.mp keep x h)
theorem NetworkSize.frame {q B d K : ℕ} {s t : Env} {c : Com} {x y z : Reg q} (n : NetworkSize B d s x y z)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : stableRegisters c=true) : NetworkSize B d t x y z :=
  n.copy (fun name h => run.frame_var name (stable_mem safe name h))
theorem numbered_pair {n k : ℕ} (i : Fin n) (j : Fin k) : (finProdFinEquiv (i,j)).val=i.val*k+j.val := by
  change j.val+k*i.val=i.val*k+j.val; ring
theorem flat_coordinates {B n k : ℕ} (s : Env) (u : Fin (n*k)) (index : s.vars "itemIndex"=u.val)
    (cols : s.vars "choiceCount"=k) (nf : n < B) (kf : k < B) (total : n*k < B) :
    let ij := finProdFinEquiv.symm u
    ∃ t, Lax808846Proofs.Reasoning.Run B flatCode s t 10 ∧ t.vars "sourceNo"=ij.1.val ∧ t.vars "candidateNo"=ij.2.val := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
  have count := (finProdFinEquiv (i,j)).isLt.trans total
  rw [numbered_pair] at index count
  have h := j.isLt
  have nz : 0 < k := by omega
  have div : (i.val*k+j.val)/k=i.val := by rw [Nat.mul_comm i.val k,Nat.mul_add_div nz]; simp [Nat.div_eq_of_lt h]
  have first := evalB_bin (op := .div) (read_scalar index count) (read_scalar cols kf) (show (i.val*k+j.val)/k < B by rw [div]; exact i.isLt.trans nf)
  simp only [Bop.apply_div,div] at first
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "sourceNo") first
  let v := s.setVar "sourceNo" i.val
  have base := evalB_bin (op := .mul) (read_scalar (show v.vars "sourceNo"=i.val by simp [v]) (i.isLt.trans nf))
    (read_scalar (show v.vars "choiceCount"=k by simpa [v] using cols) kf) (show i.val*k < B by omega)
  have rem := Lax808846Proofs.Reasoning.Run.assign (x := "candidateNo") (evalB_bin (op := .sub)
    (read_scalar (show v.vars "itemIndex"=i.val*k+j.val by simpa [v] using index) count) base (show i.val*k+j.val-i.val*k < B by omega))
  exact ⟨_,set.seq rem,by simp [v],by simp⟩
variable {q B d : ℕ} {x y z : Reg q}
theorem decode_pair_native (s : Env) (n : NetworkSize B d s x y z)
    (u : Fin (stateCount x y z d*candidateCount x y z)) (index : s.vars "itemIndex"=u.val) :
    let pair := finProdFinEquiv.symm u
    let a := (numberStates x y z d).symm pair.1
    let b := (numberCandidates x y z).symm pair.2
    ∃ t, Lax808846Proofs.Reasoning.Run B decodePair s t 144 ∧ SourceCoord t (stateCoordinate a) ∧ TargetCoord t (candidateCoordinate b) := by
  intro pair a b
  obtain ⟨v,split,src,dst⟩ := flat_coordinates s u index n.choices n.numFit n.plainFit n.edgeFit
  have ns := n.frame split (by decide)
  obtain ⟨h,readA,aa⟩ := source_coordinates v "sourceNo" a ns (by simpa [a,pair] using src)
  have nh := ns.frame readA (by decide)
  obtain ⟨t,readB,bb⟩ := target_coordinates h "candidateNo" b nh
    (by simpa [b,pair] using (readA.frame_var "candidateNo" (by decide)).trans dst)
  exact ⟨t,split.seq (readA.seq readB),
    ⟨(readB.frame_var _ (by decide)).trans aa.tagValue,(readB.frame_var _ (by decide)).trans aa.posValue,
      (readB.frame_var _ (by decide)).trans aa.phaseValue⟩,bb⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.ComputedTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
structure MapFrame (s t : Env) (regs : List String) (dst : String) : Prop where
  scalar : ∀ x∈regs, t.vars x=s.vars x
  array : ∀ x, x≠dst → t.arrs x=s.arrs x
/-- Tabulate a bounded scalar subprogram. All source arrays survive each
iteration, and the scalar inputs listed in regs remain available throughout. -/
theorem computed_map {B n C : ℕ} (s : Env) (kernel : Com) (dst limit value : String) (regs : List String) (f : Fin n → ℕ)
    (count : s.vars limit=n) (small : n < B) (space : n ≤ (s.arrs dst).length)
    (noIndex : "itemIndex"∉regs) (includes : limit∈regs) (kept : ∀ x∈regs,x∉kernel.wvars)
    (indexKept : "itemIndex"∉kernel.wvars) (arrays : kernel.warrs=[])
    (fits : ∀ i, f i < B) (entry : ∀ i : Fin n, ∀ u : Env, u.vars "itemIndex"=i.val → MapFrame s u regs dst →
      ∃ v, Lax808846Proofs.Reasoning.Run B kernel u v C ∧ v.vars value=f i) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (computedMap kernel dst limit value) s t ((C+11)*n+6) ∧ Window t dst n f := by
  let I k (u : Env) := u.vars "itemIndex"=k ∧ MapFrame s u regs dst ∧ (u.arrs dst).length=(s.arrs dst).length ∧
    ∀ i : Fin n, i.val < k → (u.arrs dst)[i.val]?=some (f i)
  have init : I 0 (s.setVar "itemIndex" 0) := ⟨by simp,⟨fun x hx => by
    have ne : x≠"itemIndex" := fun e => noIndex (e ▸ hx)
    simp [Env.setVar,ne],fun _ _ => rfl⟩,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have item k (lt : k < n) u (h : I k u) :
      ∃ v, Lax808846Proofs.Reasoning.Run B (mapBody kernel dst value) u v (C+3) ∧ v.vars "itemIndex"=k ∧ I (k+1) (v.setVar "itemIndex" (k+1)) := by
    obtain ⟨idx,frame,len,old⟩ := h
    let i : Fin n := ⟨k,lt⟩
    obtain ⟨v,go,result⟩ := entry i u idx frame
    have key := (go.frame_var _ indexKept).trans idx
    have put := Lax808846Proofs.Reasoning.Run.store (a := dst) (read_scalar key (lt.trans small)) (read_scalar result (fits i))
      (show k < (v.arrs dst).length by rw [array_length go,len]; omega)
    let z := v.setArr dst k (f i)
    have run := go.seq put
    refine ⟨z,run,key,by simp,⟨?_,?_⟩,(array_length run dst).trans len,?_⟩
    · intro x hx
      have eq : x≠"itemIndex" := fun e => noIndex (e ▸ hx)
      simpa only [Env.setVar,if_neg eq,z,Env.setArr] using (go.frame_var x (kept x hx)).trans (frame.scalar x hx)
    · intro x ne
      have untouched := go.frame_arr x (by rw [arrays]; simp)
      simpa [z,Env.setArr,ne] using untouched.trans (frame.array x ne)
    · intro j before
      have data : z.arrs dst=(u.arrs dst).set k (f i) := by
        simp [z,Env.setArr,go.frame_arr dst (by rw [arrays]; simp)]
      change (z.arrs dst)[j.val]?=_
      rw [data]
      by_cases eq : j=i
      · subst j; exact List.getElem?_set_self (by change k < (u.arrs dst).length; rw [len]; omega)
      · have diff : k≠j.val := fun e => eq (Fin.ext e.symm)
        rw [List.getElem?_set_ne diff]; exact old j (by omega)
  obtain ⟨t,run,last⟩ := for_range "itemIndex" limit (mapBody kernel dst value) I small
    (fun _ _ h => ⟨h.1,(h.2.1.scalar limit includes).trans count⟩) item s init
  exact ⟨t,run,by rw [array_length run]; exact space,fun i => last.2.2.2 i i.isLt⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.RecordColumns
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q B d : ℕ} {x y z : Reg q}
def stateWord (final : Bool) (b : CompactBlocks x y z) (i : Fin (stateCount x y z d)) :=
  let u := (numberStates x y z d).symm i
  (if final then b.final u else b.start u).toNat
def edgeWord (destination : Bool) (b : CompactBlocks x y z) (i : Fin (stateCount x y z d*candidateCount x y z)) :=
  let pair := finProdFinEquiv.symm i
  let u := (numberStates x y z d).symm pair.1
  let v := (numberCandidates x y z).symm pair.2
  if destination then ((numberStates x y z d) (enterPhase d (nextPhase u) v)).val else (b.gate d u v).toNat
theorem state_kernel_native (final : Bool) (b : CompactBlocks x y z) (s : Env) (n : NetworkSize B d s x y z)
    (mem : CompactMemory s b) (i : Fin (stateCount x y z d)) (index : s.vars "itemIndex"=i.val) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (stateKernel final) s t 110 ∧ t.vars "emitWord"=stateWord final b i := by
  let u := (numberStates x y z d).symm i
  obtain ⟨a,decode,src⟩ := source_coordinates s "itemIndex" u n (by simpa [u] using index)
  have values := flags_eval b (mem.copy (fun name _ => decode.frame_arr _ (by change name∉([] : List String); simp)))
    (n.frame decode (by decide)).toSizes u src
  cases final with
  | false =>
    have emit := startChoice.written a "emitWord" values.1
    exact ⟨_,(decode.seq emit).mono (by decide),by simp [stateWord,u]⟩
  | true =>
    have emit := finalChoice.written a "emitWord" values.2
    exact ⟨_,(decode.seq emit).mono (by decide),by simp [stateWord,u]⟩
theorem MemoryFromFrame {s t : Env} {dst : String} (b : CompactBlocks x y z) (mem : CompactMemory s b)
    (frame : MapFrame s t networkRegisters dst) (separate : dst∉memoryBanks) : CompactMemory t b :=
  mem.copy (fun name h => frame.array name (fun e => separate (e ▸ h)))
theorem state_column_native (final : Bool) (b : CompactBlocks x y z) (s : Env) (n : NetworkSize B d s x y z)
    (mem : CompactMemory s b) (room : stateCount x y z d ≤ (s.arrs (stateBank final)).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (stateProgram final) s t (121*stateCount x y z d+6) ∧
      Window t (stateBank final) (stateCount x y z d) (stateWord final b) := by
  apply computed_map s (stateKernel final) (stateBank final) "length" "emitWord" networkRegisters _
    n.number n.numFit room (by decide) (by decide) (stable_mem (by cases final <;> decide))
    (by cases final <;> decide) (by cases final <;> decide)
  · intro i; exact bool_word _ (by have h := n.two; omega)
  · intro i t idx frame; exact state_kernel_native final b t (n.copy frame.scalar) (MemoryFromFrame b mem frame (by cases final <;> decide)) i idx
theorem edge_kernel_native (destination : Bool) (b : CompactBlocks x y z) (s : Env) (n : NetworkSize B d s x y z)
    (positive : 0 < d) (mem : CompactMemory s b) (i : Fin (stateCount x y z d*candidateCount x y z)) (idx : s.vars "itemIndex"=i.val) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (edgeKernel destination) s t 200 ∧ t.vars (edgeField destination)=edgeWord destination b i := by
  let pair := finProdFinEquiv.symm i
  let u := (numberStates x y z d).symm pair.1
  let v := (numberCandidates x y z).symm pair.2
  obtain ⟨a,decode,src,dst⟩ := decode_pair_native s n i idx
  have after := n.frame decode (by decide)
  cases destination with
  | true =>
    obtain ⟨t,place,out⟩ := destination_native u v positive a src dst after
    exact ⟨t,(decode.seq place).mono (by decide),out⟩
  | false =>
    have test := gate_eval b (mem.copy (fun name _ => decode.frame_arr _ (by change name∉([] : List String); simp))) after.toSizes u v src dst
    have emit := gateChoice.written a "edgeOn" test
    exact ⟨_,(decode.seq emit).mono (by decide),by simp [edgeField,edgeWord,u,v,pair]⟩
theorem edge_column_native (destination : Bool) (b : CompactBlocks x y z) (s : Env) (n : NetworkSize B d s x y z)
    (positive : 0 < d) (mem : CompactMemory s b) (room : stateCount x y z d*candidateCount x y z ≤ (s.arrs (edgeBank destination)).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (edgeProgram destination) s t (211*(stateCount x y z d*candidateCount x y z)+6) ∧
      Window t (edgeBank destination) (stateCount x y z d*candidateCount x y z) (edgeWord destination b) := by
  apply computed_map s (edgeKernel destination) (edgeBank destination) "edgeCount" (edgeField destination) networkRegisters _
    n.edges n.edgeFit room (by decide) (by decide) (stable_mem (by cases destination <;> decide))
    (by cases destination <;> decide) (by cases destination <;> decide)
  · intro i; cases destination with
    | false => exact bool_word _ (by have h := n.two; omega)
    | true => exact ((numberStates x y z d) _).isLt.trans n.numFit
  · intro i t idx frame; exact edge_kernel_native destination b t (n.copy frame.scalar) positive
      (MemoryFromFrame b mem frame (by cases destination <;> decide)) i idx
theorem source_column_native (s : Env) (n : NetworkSize B d s x y z)
    (room : stateCount x y z d*candidateCount x y z ≤ (s.arrs "source").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B sourceProgram s t (21*(stateCount x y z d*candidateCount x y z)+6) ∧
      Window t "source" (stateCount x y z d*candidateCount x y z) (fun i => (finProdFinEquiv.symm i).1.val) := by
  apply computed_map s flatCode "source" "edgeCount" "sourceNo" networkRegisters _ n.edges n.edgeFit room
    (by decide) (by decide) (stable_mem (by decide)) (by decide) (by decide)
  · intro i; exact (finProdFinEquiv.symm i).1.isLt.trans n.numFit
  · intro i t idx frame
    obtain ⟨u,run,src,_⟩ := flat_coordinates t i idx ((frame.scalar "choiceCount" (by decide)).trans n.choices) n.numFit n.plainFit n.edgeFit
    exact ⟨u,run,src⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.FrontierScatter
section
namespace BackreferenceMatching.Repetition.FrontierRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.SubstringIndex.RadixMachine
def frontier {n m : ℕ} (start : Fin n → Bool) (dest : Fin m → Fin n) (flag : Fin m → Bool) : ℕ → Fin n → Bool
  | 0 => start
  | k+1 => if h : k < m then
    let i : Fin m := ⟨k,h⟩
    let prev := frontier start dest flag k
    Function.update prev (dest i) (prev (dest i) || flag i)
    else frontier start dest flag k
theorem frontier_at {n m : ℕ} (start : Fin n → Bool) (dest : Fin m → Fin n) (flag : Fin m → Bool) (k : ℕ) (j : Fin n) :
    frontier start dest flag k j=true ↔ start j=true ∨ ∃ i : Fin m, i.val < k ∧ dest i=j ∧ flag i=true := by
  induction k with
  | zero => simp [frontier]
  | succ k ih =>
    by_cases inside : k < m
    · let i : Fin m := ⟨k,inside⟩
      have add : frontier start dest flag (k+1) j=true ↔
          frontier start dest flag k j=true ∨ (dest i=j ∧ flag i=true) := by
        rw [frontier,dif_pos inside]
        by_cases target : j=dest i
        · subst j; rw [Function.update_self]; simp [i]
        · rw [Function.update_of_ne target]; simp [Ne.symm target]
      rw [add,ih]
      constructor
      · rintro ((yes|⟨x,lt,eq,h⟩)|⟨eq,h⟩)
        · exact Or.inl yes
        · exact Or.inr ⟨x,by omega,eq,h⟩
        · exact Or.inr ⟨i,by change k < k+1; omega,eq,h⟩
      · rintro (yes|⟨x,lt,eq,h⟩)
        · exact Or.inl (Or.inl yes)
        · by_cases same : x=i
          · subst x; exact Or.inr ⟨eq,h⟩
          · have ne : x.val≠k := fun g => same (Fin.ext g)
            exact Or.inl (Or.inr ⟨x,by omega,eq,h⟩)
    · rw [frontier,dif_neg inside,ih]
      exact or_congr Iff.rfl (exists_congr (fun i => and_congr_left (fun _ => by have := i.isLt; omega)))
private theorem bit_and (a b : Bool) : Bop.and.apply a.toNat b.toNat=(a && b).toNat := by cases a <;> cases b <;> rfl
private theorem bit_or (a b : Bool) : Bop.or.apply a.toNat b.toNat=(a || b).toNat := by cases a <;> cases b <;> rfl
private theorem bit_fit (a : Bool) {B : ℕ} (one : 1 < B) : a.toNat < B := by cases a <;> simp <;> omega
theorem scatter_native {B n m : ℕ} (active start : Fin n → Bool) (src dest : Fin m → Fin n) (edge : Fin m → Bool)
    (s : Env) (nf : n < B) (mf : m < B) (one : 1 < B) (edges : s.vars "edgeCount"=m)
    (a : Window s "active" n (fun i => (active i).toNat)) (init : Window s "marked" n (fun i => (start i).toNat))
    (sources : Window s "source" m (fun i => (src i).val)) (targets : Window s "destination" m (fun i => (dest i).val))
    (arcs : Window s "enabled" m (fun i => (edge i).toNat)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B scatterCode s t (22*m+6) ∧
      Window t "marked" n (fun j => (frontier start dest (fun i => active (src i) && edge i) m j).toNat) := by
  let flags := fun i => active (src i) && edge i
  let f := frontier start dest flags
  let I k (u : Env) := u.vars "edgeIndex"=k ∧ u.vars "edgeCount"=m ∧
    Window u "active" n (fun i => (active i).toNat) ∧ Window u "source" m (fun i => (src i).val) ∧
    Window u "destination" m (fun i => (dest i).val) ∧ Window u "enabled" m (fun i => (edge i).toNat) ∧
    Window u "marked" n (fun j => (f k j).toNat)
  have base : I 0 (s.setVar "edgeIndex" 0) := ⟨by simp,by simpa using edges,a.setVar ..,sources.setVar ..,
    targets.setVar ..,arcs.setVar ..,init.setVar ..⟩
  have item k (lt : k < m) u (inv : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B scatterBody u t 14 ∧ t.vars "edgeIndex"=k ∧ I (k+1) (t.setVar "edgeIndex" (k+1)) := by
    let i : Fin m := ⟨k,lt⟩
    let j := dest i
    obtain ⟨idx,lim,oldA,fromCell,toCell,gates,marked⟩ := inv
    have ix := read_scalar idx (lt.trans mf)
    have readSrc := evalB_get ix (fromCell.get i) ((src i).isLt.trans nf)
    have readDst := evalB_get ix (toCell.get i) (j.isLt.trans nf)
    have input := evalB_get readSrc (oldA.get (src i)) (bit_fit _ one)
    have enabled := evalB_get ix (gates.get i) (bit_fit _ one)
    have prior := evalB_get readDst (marked.get j) (bit_fit _ one)
    have live := evalB_bin (op := .and) input enabled (by rw [bit_and]; exact bit_fit _ one)
    rw [bit_and] at live
    have union := evalB_bin (op := .or) prior live (by rw [bit_or]; exact bit_fit _ one)
    rw [bit_or] at union
    let v := (f k j || flags i).toNat
    let t := u.setArr "marked" j.val v
    have run : Lax808846Proofs.Reasoning.Run B scatterBody u t 14 :=
      (Lax808846Proofs.Reasoning.Run.store readDst union (j.isLt.trans_le marked.size)).mono (by decide)
    have next (x : Fin n) : Function.update (fun x => (f k x).toNat) j v x=(f (k+1) x).toNat := by
      change Function.update (fun y => (f k y).toNat) j v x=(frontier start dest flags (k+1) x).toNat
      rw [frontier,dif_pos lt]
      by_cases pos : x=j
      · subst x; simp [j,v,f,i]
      · simp [Function.update_of_ne pos,j,i,f] at pos ⊢
    exact ⟨t,run,idx,by simp,by simpa [t] using lim,(oldA.other _ _ (by decide)).setVar ..,
      (fromCell.other _ _ (by decide)).setVar ..,(toCell.other _ _ (by decide)).setVar ..,
      (gates.other _ _ (by decide)).setVar ..,((marked.write j v).map next).setVar ..⟩
  obtain ⟨t,run,done⟩ := for_range "edgeIndex" "edgeCount" scatterBody I mf (fun _ _ h => ⟨h.1,h.2.1⟩) item s base
  exact ⟨t,run,done.2.2.2.2.2.2⟩
end BackreferenceMatching.Repetition.FrontierRAM
end

-- BackreferenceMatching.FrontierMachine
section
namespace BackreferenceMatching.Repetition.FrontierRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
abbrev Bits {n : ℕ} (s : Env) (a : String) (f : Fin n → Bool) := Window s a n (fun i => (f i).toNat)
structure EdgeTables {n m : ℕ} (s : Env) (src dst : Fin m → Fin n) (on : Fin m → Bool) : Prop where
  sources : Window s "source" m (fun i => (src i).val)
  targets : Window s "destination" m (fun i => (dst i).val)
  enabled : Bits s "enabled" on
theorem EdgeTables.keep {n m : ℕ} {s t : Env} {src dst : Fin m → Fin n} {on : Fin m → Bool}
    (p : EdgeTables s src dst on) (frame : ∀ x, x∈["source","destination","enabled"] → t.arrs x=s.arrs x) :
    EdgeTables t src dst on :=
  ⟨p.sources.copy (frame _ (by decide)),p.targets.copy (frame _ (by decide)),p.enabled.copy (frame _ (by decide))⟩
def advanceBits {n m : ℕ} (src dst : Fin m → Fin n) (on : Fin m → Bool) (a : Fin n → Bool) :=
  frontier (fun _ => false) dst (fun i => a (src i) && on i) m
theorem advance_iff {n m : ℕ} (src dst : Fin m → Fin n) (on : Fin m → Bool) (a : Fin n → Bool) (j : Fin n) :
    advanceBits src dst on a j=true ↔ ∃ i, dst i=j ∧ a (src i)=true ∧ on i=true := by
  rw [advanceBits,frontier_at]
  simp [Fin.isLt]
private theorem bitFits (x : Bool) {B : ℕ} (one : 1 < B) : x.toNat < B := by cases x <;> simp <;> omega
theorem advance_native {n m B : ℕ} (s : Env) (src dst : Fin m → Fin n) (on : Fin m → Bool) (a : Fin n → Bool)
    (active : Bits s "active" a) (tables : EdgeTables s src dst on) (size : s.vars "length"=n)
    (edges : s.vars "edgeCount"=m) (nf : n < B) (mf : m < B) (one : 1 < B) (room : n ≤ (s.arrs "marked").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B advanceCode s t (23*n+22*m+18) ∧ Bits t "active" (advanceBits src dst on a) := by
  obtain ⟨u,reset,empty⟩ := map_native "marked" (fun _ => 0) (.lit 0) size nf room (ReadAt.lit 0 (by omega))
  have tab := tables.keep (fun x h => reset.frame_arr x (by change x∉["marked"]; intro eq; simp at eq; subst x; simp at h))
  obtain ⟨v,scatter,marked⟩ := scatter_native a (fun _ => false) src dst on u nf mf one
    ((reset.frame_var "edgeCount" (by decide)).trans edges) (active.copy (reset.frame_arr _ (by decide)))
    empty tab.sources tab.targets tab.enabled
  have prep := reset.seq scatter
  obtain ⟨t,copy,result⟩ := copy_range (dstName := "active") (by decide) marked (fun i => bitFits _ one)
    ((prep.frame_var "length" (by decide)).trans size) nf (by rw [array_length prep]; exact active.size)
  exact ⟨t,(reset.seq (scatter.seq copy)).mono (by change 11*n+6+(22*m+6+(12*n+6)) ≤ _; omega),result⟩
theorem repeat_native {n m B : ℕ} (s : Env) (src dst : Fin m → Fin n) (on : Fin m → Bool) (a : Fin n → Bool)
    (k : ℕ) (iters : s.vars "exponent"=k) (kf : k < B) (active : Bits s "active" a) (tabs : EdgeTables s src dst on)
    (size : s.vars "length"=n) (edges : s.vars "edgeCount"=m) (nf : n < B) (mf : m < B) (one : 1 < B)
    (room : n ≤ (s.arrs "marked").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B repeatCode s t ((23*n+22*m+26)*k+6) ∧
      Bits t "active" ((advanceBits src dst on)^[k] a) := by
  let step := advanceBits src dst on
  let I j (v : Env) := v.vars "round"=j ∧ v.vars "exponent"=k ∧ v.vars "length"=n ∧ v.vars "edgeCount"=m ∧
    n ≤ (v.arrs "marked").length ∧ EdgeTables v src dst on ∧ Bits v "active" (step^[j] a)
  have init : I 0 (s.setVar "round" 0) :=
    ⟨by simp,by simpa using iters,by simpa using size,by simpa using edges,room,tabs.keep (fun _ _ => rfl),active.setVar ..⟩
  have item j (lt : j < k) v (h : I j v) :
      ∃ t, Lax808846Proofs.Reasoning.Run B advanceCode v t (23*n+22*m+18) ∧ t.vars "round"=j ∧ I (j+1) (t.setVar "round" (j+1)) := by
    obtain ⟨pos,bound,len,count,mem,tab,valid⟩ := h
    obtain ⟨t,run,next⟩ := advance_native v src dst on _ valid tab len count nf mf one mem
    have preserved := tab.keep (fun x hx => run.frame_arr x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> decide))
    refine ⟨t,run,(run.frame_var _ (by decide)).trans pos,by simp,?_,?_,?_,?_,preserved.keep (fun _ _ => rfl),?_⟩
    · simpa using (run.frame_var _ (by decide)).trans bound
    · simpa using (run.frame_var _ (by decide)).trans len
    · simpa using (run.frame_var _ (by decide)).trans count
    · change n ≤ (t.arrs "marked").length; rwa [array_length run]
    · rw [Function.iterate_succ_apply']; exact next.setVar ..
  obtain ⟨t,run,h⟩ := for_range "round" "exponent" advanceCode I kf (fun _ _ v => ⟨v.1,v.2.1⟩) item s init
  exact ⟨t,run,h.2.2.2.2.2.2⟩
end BackreferenceMatching.Repetition.FrontierRAM
end

-- BackreferenceMatching.RecordFrontierMachine
section
namespace BackreferenceMatching.Repetition.FrontierRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def sourceOf {n k : ℕ} (x : Fin (n*k)) : Fin n := (finProdFinEquiv.symm x).1
def targetOf {n k : ℕ} (dest : Fin n → Fin k → Fin n) (x : Fin (n*k)) :=
  dest (sourceOf x) (finProdFinEquiv.symm x).2
def edgeOf {n k : ℕ} (dest : Fin n → Fin k → Fin n) (edge : Fin n → Fin n → Bool) (x : Fin (n*k)) :=
  edge (sourceOf x) (targetOf dest x)
theorem sparse_step {n k : ℕ} (dest : Fin n → Fin k → Fin n) (edge : Fin n → Fin n → Bool)
    (cover : ∀ i j, edge i j=true → ∃ a, dest i a=j) (active : Vector Bool n) (j : Fin n) :
    advanceBits (@sourceOf n k) (targetOf dest) (edgeOf dest edge) (fun i => active[i.val]) j=
      (SparseUnary.scan active dest edge)[j.val] := by
  apply Bool.eq_iff_iff.mpr
  rw [advance_iff,SparseUnary.scan_spec _ _ _ cover]
  constructor
  · rintro ⟨x,eq,yes,on⟩
    exact ⟨sourceOf x,yes,by simpa only [edgeOf,eq] using on⟩
  · rintro ⟨i,yes,on⟩
    obtain ⟨t,h⟩ := cover i j on
    refine ⟨finProdFinEquiv (i,t),?_,?_,?_⟩ <;> simp [sourceOf,targetOf,edgeOf,h,yes,on]
theorem machine_native {S : Type} {n k B : ℕ} (s : Env) (U : UnaryBits S) (E : S≃Fin n)
    (dest : Fin n → Fin k → Fin n) (m : ℕ)
    (cover : ∀ i j, U.edge (E.symm i) (E.symm j)=true → ∃ a, dest i a=j)
    (size : s.vars "length"=n) (edges : s.vars "edgeCount"=n*k) (exp : s.vars "exponent"=m)
    (nf : n < B) (mf : n*k < B) (ef : m < B) (one : 1 < B) (room : n ≤ (s.arrs "marked").length)
    (start : Bits s "active" (fun i => U.start (E.symm i))) (stop : Bits s "final" (fun i => U.accept (E.symm i)))
    (tables : EdgeTables s (@sourceOf n k) (targetOf dest) (edgeOf dest (fun i j => U.edge (E.symm i) (E.symm j)))) :
    ∃ t, Lax808846Proofs.Reasoning.Run B runMachine s t ((23*n+22*(n*k)+26)*m+16*n+14) ∧
      t.vars "accepted"=(SparseUnary.evaluate U E dest m).toNat := by
  let edge := fun i j => U.edge (E.symm i) (E.symm j)
  let g := advanceBits (@sourceOf n k) (targetOf dest) (edgeOf dest edge)
  let init := fun i => U.start (E.symm i)
  let v := Vector.ofFn init
  obtain ⟨u,scan,last⟩ := repeat_native s (@sourceOf n k) (targetOf dest) (edgeOf dest edge) init m exp ef start tables size edges nf mf one room
  have endFlags := stop.copy (scan.frame_arr "final" (by decide))
  let f := fun i : Fin n => ((g^[m] init) i) && U.accept (E.symm i)
  have length := (scan.frame_var "length" (by decide)).trans size
  obtain ⟨t,check,ans⟩ := any_native u "length" readFinal f length (by decide) (by decide) nf one (fun i a index frame => by
    have j := read_scalar index (i.isLt.trans nf)
    have live := evalB_get j (by rw [frame.arrs "active"]; exact last.get i) (bool_word _ one)
    have acc := evalB_get j (by rw [frame.arrs "final"]; exact endFlags.get i) (bool_word _ one)
    have yes := evalB_bin (op := .and) live acc (by rw [and_word]; exact bool_word _ one)
    simpa only [and_word,readFinal,f,g,init] using yes)
  have agree (r : ℕ) : g^[r] init=fun i => ((fun a => SparseUnary.scan a dest edge)^[r] v)[i.val] := by
    induction r with
    | zero => funext i; simp [v]
    | succ r ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      funext j; exact sparse_step dest edge cover _ j
  refine ⟨t,(scan.seq check).mono (by change _+(16*n+8) ≤ _; omega),?_⟩
  rw [ans]
  congr 1
  change (List.finRange n).any (fun i => (g^[m] init) i && U.accept (E.symm i))=_
  rw [agree]; rfl
end BackreferenceMatching.Repetition.FrontierRAM
end

-- BackreferenceMatching.CompactNetworkMachine
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine FrontierRAM
variable {q B d : ℕ} {x y z : Reg q}
def stableMemory (c : Com) := memoryBanks.all (fun bank => decide (bank∉c.warrs))
theorem CompactMemory.after {s t : Env} {b : CompactBlocks x y z} {c : Com} {K : ℕ} (h : CompactMemory s b)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (ok : stableMemory c=true) : CompactMemory t b :=
  h.copy (fun bank hit => run.frame_arr bank (of_decide_eq_true (List.all_eq_true.mp ok bank hit)))
structure CompactColumns (b : CompactBlocks x y z) (d : ℕ) (s : Env) : Prop where
  active : Window s "active" (stateCount x y z d) (stateWord false b)
  final : Window s "final" (stateCount x y z d) (stateWord true b)
  src : Window s "source" (stateCount x y z d*candidateCount x y z) (fun i => (finProdFinEquiv.symm i).1.val)
  dest : Window s "destination" (stateCount x y z d*candidateCount x y z) (edgeWord true b)
  bits : Window s "enabled" (stateCount x y z d*candidateCount x y z) (edgeWord false b)
theorem network_native (b : CompactBlocks x y z) (s : Env) (sizes : NetworkSize B d s x y z) (positive : 0 < d)
    (mem : CompactMemory s b) (space : ∀ name, stateCount x y z d+stateCount x y z d*candidateCount x y z ≤ (s.arrs name).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B networkCode s t (networkTime (stateCount x y z d) (stateCount x y z d*candidateCount x y z)) ∧
      CompactColumns b d t := by
  let n := stateCount x y z d
  let m := n*candidateCount x y z
  have room (a : String) : n ≤ (s.arrs a).length ∧ m ≤ (s.arrs a).length := by have h : n+m ≤ _ := space a; omega
  obtain ⟨a,active,first⟩ := state_column_native false b s sizes mem (room _).1
  obtain ⟨f,last,finals⟩ := state_column_native true b a (sizes.frame active (by decide)) (mem.after active (by decide))
    (by rw [array_length active]; exact (room _).1)
  have states := active.seq last
  obtain ⟨u,sources,src⟩ := source_column_native f (sizes.frame states (by decide)) (by rw [array_length states]; exact (room _).2)
  have prep := states.seq sources
  obtain ⟨v,targets,dst⟩ := edge_column_native true b u (sizes.frame prep (by decide)) positive (mem.after prep (by decide))
    (by rw [array_length prep]; exact (room _).2)
  have before := prep.seq targets
  obtain ⟨t,enabled,flag⟩ := edge_column_native false b v (sizes.frame before (by decide)) positive (mem.after before (by decide))
    (by rw [array_length before]; exact (room _).2)
  have lastTwo := targets.seq enabled
  have edges := sources.seq lastTwo
  have tail := last.seq edges
  exact ⟨t,(active.seq tail).mono (by unfold networkTime; omega),
    first.copy (tail.frame_arr _ (by decide)),finals.copy (edges.frame_arr _ (by decide)),src.copy (lastTwo.frame_arr _ (by decide)),
    dst.copy (enabled.frame_arr _ (by decide)),flag⟩
theorem window_values {s : Env} {name : String} {n : ℕ} {f g : Fin n → ℕ} (v : Window s name n f) (eq : ∀ i, f i=g i) :
    Window s name n g := ⟨v.size,fun i => (v.get i).trans (congrArg some (eq i))⟩
theorem compact_machine {B : ℕ} (s : Env) (b : CompactBlocks x y z) (U : UnaryBits (LocalState x y z d))
    (sizes : NetworkSize B d s x y z) (memory : CompactMemory s b) (positive : 0 < d) (e : ℕ)
    (exp : s.vars "exponent"=e) (ef : e < B) (space : ∀ a, stateCount x y z d+stateCount x y z d*candidateCount x y z ≤ (s.arrs a).length)
    (initial : ∀ u, U.start u=b.start u) (final : ∀ u, U.accept u=b.final u)
    (gates : ∀ u v, U.edge u (enterPhase d (nextPhase u) v)=b.gate d u v)
    (cover : ∀ i j, U.edge ((numberStates x y z d).symm i) ((numberStates x y z d).symm j)=true → ∃ v, recordDest x y z d i v=j) :
    let n := stateCount x y z d
    let m := n*candidateCount x y z
    ∃ t, Lax808846Proofs.Reasoning.Run B (.seq networkCode runMachine) s t (networkTime n m+((23*n+22*m+26)*e+16*n+14)) ∧
      t.vars "accepted"=(SparseUnary.evaluate U (numberStates x y z d) (recordDest x y z d) e).toNat := by
  intro n m
  let E := numberStates x y z d
  let F := numberCandidates x y z
  let dest := recordDest x y z d
  obtain ⟨v,mk,cols⟩ := network_native b s sizes positive memory space
  have sz := sizes.frame mk (by decide)
  have active := window_values cols.active (g := fun i => (U.start (E.symm i)).toNat) (fun i => congrArg Bool.toNat (initial _).symm)
  have finish := window_values cols.final (g := fun i => (U.accept (E.symm i)).toNat) (fun i => congrArg Bool.toNat (final _).symm)
  have table : EdgeTables v (@sourceOf n (candidateCount x y z)) (targetOf dest) (edgeOf dest (fun i j => U.edge (E.symm i) (E.symm j))) := by
    refine ⟨cols.src,cols.dest,window_values cols.bits ?_⟩
    intro i
    let pair := finProdFinEquiv.symm i
    let a := E.symm pair.1
    let v := F.symm pair.2
    change (b.gate d a v).toNat=(U.edge a (E.symm (E (enterPhase d (nextPhase a) v)))).toNat
    rw [E.symm_apply_apply,gates]
  obtain ⟨t,scan,result⟩ := machine_native v U E dest e cover sz.number sz.edges ((mk.frame_var _ (by decide)).trans exp)
    sz.numFit sz.edgeFit ef (by have h := sz.two; omega) (by rw [array_length mk]; have h : n+m ≤ _ := space "marked"; omega) active finish table
  exact ⟨t,mk.seq scan,result⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.EvaluateRecord
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM FrontierRAM
variable {q : ℕ}
def recordBlocks (x y z : Reg q) (w : Word q) (r : PowerRecord) : CompactBlocks x y z :=
  compact ((directIndex x w).fetch 0 r.start) ((directIndex x w).fetch r.start r.period)
    ((directIndex y w).fetch r.start r.period) ((directIndex z w).fetch r.start r.period)
    ((directIndex z w).fetch (r.start+r.exponent*r.period) w.length)
theorem suffix_memory_native {B C d : ℕ} (x y z : Reg q) (w : Word q) (r : PowerRecord) (s : Env)
    (ctx : MatchContext C d x y z w s) (bounds : MatchLimits B C d x y z w.length) (data : RecordMatrices s x y z w r) :
    let dz := (positions z).length
    ∃ t, Lax808846Proofs.Reasoning.Run B makeSuffix s t ((21*dz+19)*dz+8) ∧ CompactMemory t (recordBlocks x y z w r) := by
  intro dz
  let T := (directIndex z w).fetch (r.start+r.exponent*r.period) w.length
  let bits := recordBlocks x y z w r
  let f := fun i : Position z => (continuation z i).matchEpsilon
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "dim") (read_scalar ctx.index.last.width bounds.last.dim)
  let a := s.setVar "dim" dz
  have positive : 0 < dz := by simp [dz,positions]
  have fit : dz ≤ dz*dz := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left dz positive
  have two := bounds.net.two
  obtain ⟨t,scan,flags⟩ := terminal_image_native a "suffixMatrix" "nullZ" "suffixZ" T f (by decide) (by decide)
    (by simp [a,dz]) (data.afterZ.copy rfl) (ctx.index.last.final.copy rfl) bounds.last.dim bounds.last.square (by omega)
    (fit.trans (bounds.zRoom.trans (ctx.room _)))
  have run := set.seq scan
  have keep (name : String) (h : name≠"suffixZ") := run.frame_arr name (by change name∉["suffixZ"]; simp [h])
  have suffix (i : Position z) : bits.suffixZ i=terminalAt T f i := by simp [bits,recordBlocks,compact,blockBits,terminalAt,T,f]
  have empty : bits.emptyZ=terminalAt T f (startPosition z) := suffix _
  refine ⟨t,run.mono (by change 2+((21*dz+19)*dz+6) ≤ _; omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; rw [keep _ (by decide)]
    simpa only [recordBlocks,compact,startPosition,Nat.zero_mul,Nat.zero_add] using data.beforeX.cell (startPosition x) i
  · intro i; rw [keep _ (by decide)]; exact ctx.index.first.final.get i
  · intro i; rw [keep _ (by decide)]; exact ctx.index.middle.final.get i
  · rw [keep _ (by decide)]; exact ctx.index.middle.final.get (startPosition y)
  · intro i; change _=some (bits.suffixZ i).toNat; rw [suffix]; exact flags.get i
  · change _=some bits.emptyZ.toNat; rw [empty]; exact flags.get (startPosition z)
  · intro i j; rw [keep _ (by decide)]; simpa only [recordBlocks,compact,Nat.zero_add] using data.rootX.cell i j
  · intro i j; rw [keep _ (by decide)]; simpa only [recordBlocks,compact,Nat.zero_add] using data.rootY.cell i j
  · intro i j; rw [keep _ (by decide)]; simpa only [recordBlocks,compact,Nat.zero_add] using data.rootZ.cell i j
  · intro i; rw [keep _ (by decide)]
    simpa only [recordBlocks,compact,startPosition,Nat.zero_mul,Nat.zero_add] using data.rootZ.cell (startPosition z) i
theorem evaluate_record_native {B C d : ℕ} (x y z : Reg q) (w : Word q) (r : PowerRecord) (s : Env)
    (ctx : MatchContext C d x y z w s) (bounds : MatchLimits B C d x y z w.length) (pos : RecordPositions s r)
    (valid : ValidLocation w.length r) (positive : 0 < d) :
    let N := stateCount x y z d
    let K := candidateCount x y z
    ∃ t, Lax808846Proofs.Reasoning.Run B evaluateRecord s t (evaluateTime (positions x).length (positions y).length (positions z).length N K r.exponent) ∧
      t.vars "accepted"=(runRecord x y z d w r (directIndex x w) (directIndex y w) (directIndex z w)).toNat := by
  intro N K
  let X := directIndex x w
  let Y := directIndex y w
  let Z := directIndex z w
  let U := localBits x y z d w r X Y Z
  let bit := recordBlocks x y z w r
  let E := numberStates x y z d
  let F := numberCandidates x y z
  obtain ⟨a,tables,read⟩ := record_queries_native x y z w r s ctx bounds pos valid
  have ac := ctx.frame tables (by decide)
  obtain ⟨u,post,memory⟩ := suffix_memory_native x y z w r a ac bounds read
  have pre := tables.seq post
  have uc := ctx.frame pre (by decide)
  obtain ⟨v,layout,net⟩ := network_layout_native x y z u bounds.net uc.count uc.index.first.width uc.index.middle.width uc.index.last.width
  have ready := pre.seq layout
  have info := pos.copy (preserve_vars ready (regs := locationRegs) (banks := []) (by decide))
  have memory' := memory.after layout (by decide)
  have law := compact_bits (x := x) (y := y) (z := z) (X.fetch 0 r.start) (X.fetch r.start r.period)
    (Y.fetch r.start r.period) (Z.fetch r.start r.period) (Z.fetch (r.start+r.exponent*r.period) w.length) d positive
  have model := local_bits_correct x y z d w r X Y Z
  have cover (i j : Fin N) (edge : U.edge (E.symm i) (E.symm j)=true) : ∃ k, recordDest x y z d i k=j := by
    obtain ⟨k,h⟩ := step_one_phase _ _ _ _ _ _ _ (E.symm i) (E.symm j) ((model.move _ _).mp edge)
    refine ⟨F k,?_⟩
    change E (enterPhase d _ (F.symm (F k)))=j; rw [F.symm_apply_apply,h,E.apply_symm_apply]
  have bound := bounds.first.wide
  obtain ⟨t,matchRun,out⟩ := compact_machine v bit U net memory' positive r.exponent info.exponent
    (valid.exponent_bound.trans_lt (by omega)) (fun k => by rw [array_length ready]; exact bounds.stateRoom.trans (ctx.room k))
    law.1 law.2.1 law.2.2 cover
  exact ⟨t,(tables.seq (post.seq (layout.seq matchRun))).mono (by dsimp only [evaluateTime,N,K]; omega),out⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.RenameArrays
section
namespace BackreferenceMatching.ArrayRAM.Rename
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
def env (p : Equiv.Perm String) (s : Env) : Env := {s with arrs := fun x => s.arrs (p.symm x)}
variable (p : Equiv.Perm String)
@[simp] theorem env_inverse (s : Env) : env p (env p.symm s)=s := by cases s; simp [env]
@[simp] theorem expr_size (e : Lax808846Proofs.Imp.Expr) : (expr p e).size=e.size := by
  induction e <;> simp_all [expr,Lax808846Proofs.Imp.Expr.size]
@[simp] theorem cond_size (b : Cond) : (cond p b).size=b.size := by cases b <;> simp [cond,Cond.size]
@[simp] theorem expr_value (B : ℕ) (s : Env) (e : Lax808846Proofs.Imp.Expr) :
    (expr p e).evalB B (env p s)=e.evalB B s := by
  induction e <;> simp_all [expr,Lax808846Proofs.Imp.Expr.evalB,env]
@[simp] theorem cond_value (B : ℕ) (s : Env) (b : Cond) :
    (cond p b).evalB B (env p s)=b.evalB B s := by cases b <;> simp [cond,Cond.evalB]
theorem env_store (s : Env) (x : String) (i v : ℕ) :
    (env p s).setArr (p x) i v=env p (s.setArr x i v) := by
  simp only [env,Env.setArr]
  congr 1
  funext y
  by_cases h : y=p x
  · subst y; simp
  · have ne : p.symm y≠x := fun eq => h (by simpa using congrArg p eq)
    simp [h,ne]
/-- Private names for one instance of an array algorithm can be changed
statically. The native command and its exact cost are transported together. -/
theorem transport {B k : ℕ} {c : Com} {s t : Env} (h : BigStepB B c s t k) :
    BigStepB B (code p c) (env p s) (env p t) k := by
  induction h with
  | skip => exact .skip
  | assign h =>
    simpa only [code,expr_size,env,Env.setVar] using BigStepB.assign (x := _) ((expr_value p _ _ _).trans h)
  | store hi hv fit =>
    simpa only [code,expr_size,env_store] using BigStepB.store (a := p _)
      ((expr_value p _ _ _).trans hi) ((expr_value p _ _ _).trans hv) (by simpa [env] using fit)
  | seq _ _ l r => exact .seq l r
  | ite_true h _ ih =>
    simpa only [code,cond_size] using BigStepB.ite_true (d := code p _) ((cond_value p _ _ _).trans h) ih
  | ite_false h _ ih =>
    simpa only [code,cond_size] using BigStepB.ite_false (c := code p _) ((cond_value p _ _ _).trans h) ih
  | while_true h _ _ one more =>
    simpa only [code,cond_size] using BigStepB.while_true ((cond_value p _ _ _).trans h) one more
  | while_false h =>
    simpa only [code,cond_size] using BigStepB.while_false (c := code p _) ((cond_value p _ _ _).trans h)
  | read h => exact .read h
  | write h =>
    simpa only [code,expr_size,env] using BigStepB.write ((expr_value p _ _ _).trans h)
theorem run {B k : ℕ} {c : Com} {s t : Env} (h : Lax808846Proofs.Reasoning.Run B c (env p.symm s) t k) :
    Lax808846Proofs.Reasoning.Run B (code p c) s (env p t) k := by
  obtain ⟨j,lt,head⟩ := h
  exact ⟨j,lt,by simpa only [env_inverse] using transport p head⟩
end BackreferenceMatching.ArrayRAM.Rename
end

-- BackreferenceMatching.DoublingKeys
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem sentinel_native {B n : ℕ} (v : Fin n → ℕ) (s : Env) (nf : n < B) (len : s.vars "length"=n)
    (src : Window s "numbered" n v) (space : n < (s.arrs "numbered").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B setSentinel s t 3 ∧
      Window t "numbered" (n+1) (fun i => rankAt v i.val) := by
  let t := s.setArr "numbered" n 0
  have run := Lax808846Proofs.Reasoning.Run.store (a := "numbered") (read_scalar len nf) (evalB_lit (by omega : 0 < B)) space
  refine ⟨t,run,by rw [array_length run]; exact space,?_⟩
  intro i
  have arr : t.arrs "numbered"=(s.arrs "numbered").set n 0 := by simp [t,Env.setArr]
  rw [arr]
  by_cases last : i.val=n
  · rw [last,List.getElem?_set_self space]; simp [rankAt]
  · have lt : i.val < n := by have := i.isLt; omega
    rw [List.getElem?_set_ne (Ne.symm last)]
    simpa only [rankAt,dif_pos lt] using src.get ⟨i.val,lt⟩
theorem keys_native {B n u m : ℕ} (v : Fin n → ℕ) (bound : ∀ i, v i < u) (s : Env)
    (nf : n < B) (uf : u < B) (sumfit : n+m < B) (packedFit : u*u < B)
    (len : s.vars "length"=n) (span : s.vars "span"=m) (radix : s.vars "radix"=u)
    (src : Window s "numbered" n v) (extra : n < (s.arrs "numbered").length)
    (room : ∀ k, k∈["high","low","packed"] → n ≤ (s.arrs k).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B keyCode s t (47*n+21) ∧
      Window t "high" n v ∧ Window t "low" n (fun i => rankAt v (i.val+m)) ∧
      Window t "packed" n (fun i => v i*u+rankAt v (i.val+m)) := by
  obtain ⟨a,zero,long⟩ := sentinel_native v s nf len src extra
  have short : Window a "numbered" n v := ⟨by rw [array_length zero]; exact src.size,fun i => by
    simpa only [rankAt,dif_pos i.isLt] using long.get ⟨i.val,by have := i.isLt; omega⟩⟩
  obtain ⟨b,copy,upper⟩ := copy_range (dstName := "high") (by decide) short (fun i => (bound i).trans uf)
    ((zero.frame_var "length" (by decide)).trans len) nf (by rw [array_length zero]; exact room _ (by simp))
  have init := zero.seq copy
  let index := fun i : Fin n => (⟨min (i.val+m) n,by omega⟩ : Fin (n+1))
  have L := ReadAt.scalar (B := B) (n := n) (dst := "low") "length" n (by decide) ((init.frame_var "length" (by decide)).trans len) nf
  have M := ReadAt.scalar (B := B) (n := n) (dst := "low") "span" m (by decide) ((init.frame_var "span" (by decide)).trans span) (by omega)
  have off := ReadAt.bin .add (ReadAt.index nf) M (fun i => by change i.val+m < B; have := i.isLt; omega)
  have clip : ReadAt B "low" b clippedOffset (fun i => (index i).val) := by
    have rw₁ := ReadAt.bin .sub L off (fun i => by change n-(i.val+m) < B; omega)
    have rw₂ := ReadAt.bin .sub L rw₁ (fun i => by change n-(n-(i.val+m)) < B; omega)
    intro i t k unchanged
    have eq := rw₂ i t k unchanged
    change _=some (n-(n-(i.val+m))) at eq
    exact eq.trans (congrArg some (by change n-(n-(i.val+m))=min (i.val+m) n; omega))
  have same (i : Fin n) : rankAt v (index i).val=rankAt v (i.val+m) := by
    by_cases fits : i.val+m < n
    · simp [index,Nat.min_eq_left fits.le]
    · simp [index,Nat.min_eq_right (by omega : n ≤ i.val+m),rankAt,fits]
  have lowFit (i : Fin n) : rankAt v (i.val+m) < u := by
    unfold rankAt; split
    · apply bound
    · have h := bound i; omega
  have lowRead := clip.get (idx := index) (long.copy (copy.frame_arr _ (by decide))) (by decide)
    (fun i => by rw [same]; exact (lowFit i).trans uf)
  obtain ⟨c,lower,low⟩ := map_native "low" _ _ ((init.frame_var "length" (by decide)).trans len) nf
    (by rw [array_length init]; exact room _ (by simp)) lowRead
  let ks := fun i : Fin n => rankAt v (i.val+m)
  have lw := low.map same
  have prev := init.seq lower
  have hi := upper.copy (lower.frame_arr _ (by decide))
  have dig := ReadAt.scalar (B := B) (n := n) (dst := "packed") "radix" u (by decide) ((prev.frame_var "radix" (by decide)).trans radix) uf
  have left := (ReadAt.index (dst := "packed") nf).get (idx := id) hi (by decide) (fun i => (bound i).trans uf)
  have right := (ReadAt.index (dst := "packed") nf).get (idx := id) lw (by decide) (fun i => (lowFit i).trans uf)
  have fits (i : Fin n) : v i*u+ks i < u*u := by
    have sep := Nat.mul_le_mul_right u (bound i)
    rw [Nat.succ_mul] at sep
    have digit : ks i < u := lowFit i
    omega
  have times := ReadAt.bin .mul left dig (fun i => by change v i*u < B; have := fits i; omega)
  have packed := ReadAt.bin .add times right (fun i => (fits i).trans packedFit)
  obtain ⟨t,write,tab⟩ := map_native "packed" _ _ ((prev.frame_var "length" (by decide)).trans len) nf
    (by rw [array_length prev]; exact room _ (by simp)) packed
  refine ⟨t,(zero.seq (copy.seq (lower.seq write))).mono ?_,hi.copy (write.frame_arr _ (by decide)),
    lw.copy (write.frame_arr _ (by decide)),tab⟩
  change 3+(12*n+6+(18*n+6+(17*n+6))) ≤ _
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPass
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem clear_native (B u : ℕ) (s : Env) (small : u < B) (len : s.vars "radix"=u) (space : u ≤ (s.arrs "hist").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B clearCode s t (11*u+6) ∧ Window t "hist" u (fun _ => 0) := by
  let I (k : ℕ) (v : Env) := v.vars "index"=k ∧ v.vars "radix"=u ∧ u ≤ (v.arrs "hist").length ∧
    ∀ j, j < k → (v.arrs "hist")[j]?=some 0
  have initial : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,space,fun _ h => by omega⟩
  have item (k : ℕ) (hk : k < u) (v : Env) (inv : I k v) :
      ∃ z, Lax808846Proofs.Reasoning.Run B clearBody v z 3 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let z := v.setArr "hist" k 0
    have ix := hk.trans_le inv.2.2.1
    have write := Lax808846Proofs.Reasoning.Run.store (a := "hist") (read_scalar inv.1 (hk.trans small))
      (evalB_lit (by omega : 0 < B)) ix
    refine ⟨z,write,inv.1,by simp,by simpa [z] using inv.2.1,by simpa [z,Env.setArr] using inv.2.2.1,?_⟩
    intro j hj
    change (z.arrs "hist")[j]?=some 0
    have arr : z.arrs "hist"=(v.arrs "hist").set k 0 := by simp [z,Env.setArr]
    rw [arr]
    by_cases eq : k=j
    · subst j; exact List.getElem?_set_self ix
    · rw [List.getElem?_set_ne eq]; exact inv.2.2.2 j (by omega)
  obtain ⟨t,run,last⟩ := for_range "index" "radix" clearBody I small (fun _ _ h => ⟨h.1,h.2.1⟩) item s initial
  exact ⟨t,run,last.2.2.1,fun j => last.2.2.2 j.val j.isLt⟩
/-- One stable counting-sort pass, including clearing all reusable buckets.
The bound is independent of both the key distribution and the payload. -/
theorem stable_native {B n u : ℕ} (key payload : Fin n → ℕ) (keys : ∀ i, key i < u) (values : ∀ i, payload i < B)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n) (radix : s.vars "radix"=u)
    (tags : Window s "tag" n key) (data : Window s "payload" n payload)
    (hist : u ≤ (s.arrs "hist").length) (space : n ≤ (s.arrs "sorted").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B stablePass s t (39*n+29*u+26) ∧
      ∀ i : Fin n, (t.arrs "sorted")[destination key i]?=some (payload i) := by
  obtain ⟨a,clear,zero⟩ := clear_native B u s uf radix hist
  have atag := tags.copy (clear.frame_arr "tag" (by decide))
  obtain ⟨b,count,buckets⟩ := count_native key keys nf uf a ((clear.frame_var "length" (by decide)).trans len) atag zero
  have limit := ((count.frame_var "radix" (by decide)).trans (clear.frame_var "radix" (by decide))).trans radix
  obtain ⟨c,offset,starts⟩ := offsets_native key nf uf b limit buckets
  have size := ((offset.frame_var "length" (by decide)).trans ((count.frame_var "length" (by decide)).trans (clear.frame_var "length" (by decide)))).trans len
  have tag := (offset.frame_arr "tag" (by decide)).trans (count.frame_arr "tag" (by decide))
  have src := (offset.frame_arr "payload" (by decide)).trans ((count.frame_arr "payload" (by decide)).trans (clear.frame_arr "payload" (by decide)))
  have dst := (offset.frame_arr "sorted" (by decide)).trans ((count.frame_arr "sorted" (by decide)).trans (clear.frame_arr "sorted" (by decide)))
  obtain ⟨t,put,result⟩ := place_native key payload keys values nf uf c size (atag.copy tag) (data.copy src)
    (by rw [dst]; exact space) starts
  exact ⟨t,(clear.seq (count.seq (offset.seq put))).mono (by omega),result⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPairs
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
def scatterPerm {n : ℕ} (key : Fin n → ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (scatterIndex key) (scatter_bijective key)
/-- Position of each input after sorting by low digit and then stably by high digit. -/
def pairPerm {n : ℕ} (hi lo : Fin n → ℕ) : Fin n ≃ Fin n :=
  (scatterPerm lo).trans (scatterPerm fun j => hi ((scatterPerm lo).symm j))
theorem pair_perm_lt {n : ℕ} (hi lo : Fin n → ℕ) (i j : Fin n) :
    pairPerm hi lo i < pairPerm hi lo j ↔
      hi i < hi j ∨ (hi i=hi j ∧ (lo i < lo j ∨ (lo i=lo j ∧ i < j))) := by
  let first := scatterPerm lo
  let digit := fun k => hi (first.symm k)
  change destination digit (first i) < destination digit (first j) ↔ _
  rw [destination_lt]
  have sorted : (first i).val < (first j).val ↔ lo i < lo j ∨ (lo i=lo j ∧ i < j) := destination_lt lo i j
  simp only [digit,Equiv.symm_apply_apply,sorted]
theorem sorted_pair {n : ℕ} (hi lo : Fin n → ℕ) (u : ℕ) (bound : ∀ i, lo i < u) :
    Monotone fun k => let src := (pairPerm hi lo).symm k; hi src*u+lo src := by
  intro i j ij
  let E := pairPerm hi lo
  let a := E.symm i
  let b := E.symm j
  change hi a*u+lo a ≤ hi b*u+lo b
  by_contra! bad
  have cmp := (packed_lt u _ _ _ _ (bound b) (bound a)).mp bad
  have lt : E b < E a := (pair_perm_lt hi lo b a).mpr (cmp.imp_right fun h => ⟨h.1,Or.inl h.2⟩)
  have ii : E a=i := E.apply_symm_apply i
  have jj : E b=j := E.apply_symm_apply j
  rw [ii,jj] at lt
  exact (not_lt_of_ge ij) lt
theorem ordinal_permute {n : ℕ} (v : Fin n → ℕ) (E : Fin n ≃ Fin n) (i : Fin n) :
    ordinal (fun k => v (E k)) i=ordinal v (E i) := by
  unfold ordinal
  congr 1
  apply Finset.card_bij (fun j _ => E j)
  · intro a ha; simpa using ha
  · intro a _ b _ eq; exact E.injective eq
  · intro b hb; exact ⟨E.symm b,by simpa using hb,E.apply_symm_apply b⟩
/-- On a sorted array a new key gets its current position plus one.
Subsequent occurrences of the same key keep the preceding ordinal. -/
theorem sorted_ordinal_at {n : ℕ} (v : Fin n → ℕ) (sorted : Monotone v) (i : Fin n)
    (boundary : ∀ j : Fin n, j.val+1=i.val → v j≠v i) : ordinal v i=i.val+1 := by
  have characterize (j : Fin n) : v j < v i ↔ j < i := by
    constructor
    · exact fun h => lt_of_not_ge (fun bad => (not_lt_of_ge (sorted bad)) h)
    · intro lt
      let prev : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      have pv : prev.val+1=i.val := by have : j.val < i.val := lt; dsimp [prev]; omega
      have strict : v prev < v i := lt_of_le_of_ne (sorted (by change i.val-1 ≤ i.val; omega)) (boundary prev pv)
      exact lt_of_le_of_lt (sorted (show j ≤ prev by change j.val ≤ i.val-1; have : j.val < i.val := lt; omega)) strict
  have rules : Finset.univ.filter (fun j => v j < v i)=Finset.Iio i := by
    ext j; simp [characterize]
  simp [ordinal,rules]
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RadixPairMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
noncomputable section
theorem stable_window {B n u : ℕ} (key payload : Fin n → ℕ) (keys : ∀ i, key i < u) (values : ∀ i, payload i < B)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n) (radix : s.vars "radix"=u)
    (tags : Window s "tag" n key) (data : Window s "payload" n payload)
    (hist : u ≤ (s.arrs "hist").length) (space : n ≤ (s.arrs "sorted").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B stablePass s t (39*n+29*u+26) ∧
      Window t "sorted" n (fun j => payload ((scatterPerm key).symm j)) := by
  obtain ⟨t,run,ans⟩ := stable_native key payload keys values nf uf s len radix tags data hist space
  refine ⟨t,run,by rw [array_length run]; exact space,?_⟩
  intro j
  have inv := congrArg Fin.val ((scatterPerm key).apply_symm_apply j)
  change destination key ((scatterPerm key).symm j)=j.val at inv
  simpa only [inv] using ans ((scatterPerm key).symm j)
/-- Stable low and high passes return all source indices in order, including
indices whose key pair ties. Both passes pay for their histogram resets. -/
theorem pairs_native {B n u : ℕ} (hi lo : Fin n → ℕ) (high : ∀ i, hi i < u) (low : ∀ i, lo i < u)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n) (radix : s.vars "radix"=u)
    (H : Window s "high" n hi) (L : Window s "low" n lo)
    (hist : u ≤ (s.arrs "hist").length) (room : ∀ k, k∈["tag","payload","sorted"] → n ≤ (s.arrs k).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B sortPairs s t (126*n+58*u+76) ∧
      Window t "sorted" n (fun j => ((pairPerm hi lo).symm j).val) := by
  obtain ⟨a,r₁,tags⟩ := copy_range (dstName := "tag") (by decide) L (fun i => (low i).trans uf)
    len nf (room _ (by simp))
  have lena := (r₁.frame_var "length" (by decide)).trans len
  obtain ⟨b,r₂,ids⟩ := map_native "payload" Fin.val (.var "index") lena nf
    (by rw [array_length r₁]; exact room _ (by simp)) (ReadAt.index nf)
  have init := r₁.seq r₂
  obtain ⟨c,r₃,first⟩ := stable_window lo Fin.val low (fun i => i.isLt.trans nf) nf uf b
    ((init.frame_var "length" (by decide)).trans len) ((init.frame_var "radix" (by decide)).trans radix)
    (tags.copy (r₂.frame_arr _ (by decide))) ids
    (by rw [array_length init]; exact hist) (by rw [array_length init]; exact room _ (by simp))
  let E := scatterPerm lo
  let digit := fun i => hi (E.symm i)
  have upto := init.seq r₃
  have lenc := (upto.frame_var "length" (by decide)).trans len
  have orig := H.copy (upto.frame_arr "high" (by decide))
  have ref : ReadAt B "tag" c (.get "sorted" (.var "index")) (fun i => (E.symm i).val) :=
    (ReadAt.index nf).get (idx := id) first (by decide) (fun i => (E.symm i).isLt.trans nf)
  obtain ⟨d,r₄,tag₂⟩ := map_native "tag" digit _ lenc nf
    (by rw [array_length upto]; exact room _ (by simp)) (ref.get (idx := E.symm) orig (by decide) (fun i => (high _).trans uf))
  have phase := upto.seq r₄
  obtain ⟨e,r₅,src⟩ := copy_range (dstName := "payload") (by decide) (first.copy (r₄.frame_arr _ (by decide)))
    (fun i => (E.symm i).isLt.trans nf) ((phase.frame_var "length" (by decide)).trans len) nf
    (by rw [array_length phase]; exact room _ (by simp))
  have both := phase.seq r₅
  obtain ⟨f,r₆,result⟩ := stable_window digit (fun i => (E.symm i).val) (fun i => high _) (fun i => (E.symm i).isLt.trans nf)
    nf uf e ((both.frame_var "length" (by decide)).trans len) ((both.frame_var "radix" (by decide)).trans radix)
    (tag₂.copy (r₅.frame_arr _ (by decide))) src
    (by rw [array_length both]; exact hist) (by rw [array_length both]; exact room _ (by simp))
  refine ⟨f,(r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq r₆))))).mono ?_,result⟩
  change 12*n+6+(11*n+6+(39*n+29*u+26+(13*n+6+(12*n+6+(39*n+29*u+26))))) ≤ _
  omega
end
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.OrdinalScan
section
namespace BackreferenceMatching.SubstringIndex
def preceding {n : ℕ} (v : Fin n → ℕ) (initial k : ℕ) :=
  if h : 0 < k ∧ k ≤ n then v ⟨k-1,by omega⟩ else initial
@[simp] theorem preceding_zero {n : ℕ} (v : Fin n → ℕ) (initial : ℕ) : preceding v initial 0=initial := by
  simp [preceding]
@[simp] theorem preceding_next {n : ℕ} (v : Fin n → ℕ) (initial : ℕ) (i : Fin n) :
    preceding v initial (i.val+1)=v i := by
  have h : 0 < i.val+1 ∧ i.val+1 ≤ n := ⟨by omega,i.isLt⟩
  simp [preceding,h]
theorem preceding_bounded {n B : ℕ} (v : Fin n → ℕ) (initial k : ℕ)
    (h : initial < B) (all : ∀ i, v i < B) : preceding v initial k < B := by
  unfold preceding; split <;> solve | apply all | exact h
theorem ordinal_scan {n : ℕ} (v : Fin n → ℕ) (ordered : Monotone v) (i : Fin n) :
    (if v i=preceding v 0 i.val then preceding (ordinal v) 1 i.val else i.val+1)=ordinal v i := by
  by_cases zero : i.val=0
  · have atZero := sorted_ordinal_at v ordered i (fun j eq _ => by omega)
    rw [zero,preceding_zero,preceding_zero] at *
    simp [atZero]
  · let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    have succ : j.val+1=i.val := by change i.val-1+1=i.val; omega
    rw [←succ,preceding_next,preceding_next,succ]
    by_cases eq : v i=v j
    · rw [if_pos eq]; exact ordinal_eq v j i eq.symm
    · rw [if_neg eq]; symm
      exact sorted_ordinal_at v ordered i (fun k h => by
        have same : k=j := Fin.ext (by change k.val=i.val-1; omega)
        simpa only [same] using Ne.symm eq)
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RankLabelMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem choose_name {B k token prev name : ℕ} (s : Env) (one : 1 < B) (fit : k+1 < B)
    (word : token < B) (prior : prev < B) (idx : s.vars "index"=k) (cur : s.vars "token"=token)
    (old : s.vars "lastKey"=prev) (nameAt : s.vars "name"=name) :
    ∃ t, Lax808846Proofs.Reasoning.Run B chosenName s t 8 ∧ t.vars "name"=(if token=prev then name else k+1) := by
  have cond := evalB_condEq (read_scalar cur word) (read_scalar old prior)
  by_cases eq : token=prev
  · refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_true (d := .assign "name" (.add (.var "index") (.lit 1)))
      (by simpa [eq] using cond) Lax808846Proofs.Reasoning.Run.skip).mono (by decide),by simpa [eq] using nameAt⟩
  · have update := Lax808846Proofs.Reasoning.Run.assign (x := "name")
      (evalB_bin (op := .add) (read_scalar idx (by omega)) (evalB_lit one) fit)
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_false (c := .skip) (by simpa [eq] using cond) update,by simp [eq]⟩
theorem labels_native {B n : ℕ} (key : Fin n → ℕ) (E : Fin n ≃ Fin n) (sorted : Monotone fun i => key (E i))
    (nf : n < B) (one : 1 < B) (fits : ∀ i, key i < B) (s : Env) (len : s.vars "length"=n)
    (words : Window s "packed" n key) (order : Window s "sorted" n (fun i => (E i).val))
    (room : n ≤ (s.arrs "numbered").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B labelCode s t (26*n+10) ∧ Window t "numbered" n (ordinal key) := by
  let v := fun i => key (E i)
  let I (k : ℕ) (u : Env) := u.vars "index"=k ∧ u.vars "length"=n ∧
    u.vars "name"=preceding (ordinal v) 1 k ∧ u.vars "lastKey"=preceding v 0 k ∧
    Window u "packed" n key ∧ Window u "sorted" n (fun i => (E i).val) ∧ n ≤ (u.arrs "numbered").length ∧
    ∀ j : Fin n, j.val < k → (u.arrs "numbered")[(E j).val]?=some (ordinal v j)
  let base := (s.setVar "lastKey" 0).setVar "name" 1
  have initial : I 0 (base.setVar "index" 0) := ⟨by simp,by simpa [base] using len,
    by simp [base],by simp [base],words.setVar .. |>.setVar .. |>.setVar ..,
    order.setVar .. |>.setVar .. |>.setVar ..,room,fun _ lt => by omega⟩
  have item k (inside : k < n) u (h : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B labelBody u t 18 ∧ t.vars "index"=k ∧ I (k+1) (t.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,inside⟩
    obtain ⟨idx,length,nam,old,packed,perm,space,done⟩ := h
    have small := (E i).isLt.trans nf
    have position := evalB_get (read_scalar idx (inside.trans nf)) (perm.get i) small
    have load := Lax808846Proofs.Reasoning.Run.assign (x := "token") (evalB_get position (packed.get (E i)) (fits _))
    let a := u.setVar "token" (v i)
    obtain ⟨b,pick,newValue⟩ := choose_name (token := v i) a one (show k+1 < B by omega) (fits _)
      (preceding_bounded v 0 k (by omega) (fun j => fits _)) (by simpa [a] using idx)
      (by simp [a]) (by simpa [a] using old) (by simpa [a] using nam)
    have label : b.vars "name"=ordinal v i := newValue.trans (ordinal_scan v sorted i)
    have both := load.seq pick
    have idxb := (both.frame_var "index" (by decide)).trans idx
    have tok : b.vars "token"=v i := (pick.frame_var _ (by decide)).trans (by simp [a])
    have dest : (b.arrs "sorted")[k]?=some (E i).val := by rw [both.frame_arr _ (by decide)]; exact perm.get i
    let c := b.setArr "numbered" (E i).val (ordinal v i)
    have addr := evalB_get (read_scalar idxb (inside.trans nf)) dest small
    have bound : (E i).val < (b.arrs "numbered").length := by rw [array_length both]; exact (E i).isLt.trans_le space
    have store := Lax808846Proofs.Reasoning.Run.store (a := "numbered") addr (read_scalar label ((ordinal_bound v i).trans_lt nf)) bound
    have finish := Lax808846Proofs.Reasoning.Run.assign (x := "lastKey") (read_scalar (show c.vars "token"=v i from tok) (fits _))
    let t := c.setVar "lastKey" (v i)
    have run : Lax808846Proofs.Reasoning.Run B labelBody u t 18 := load.seq (pick.seq (store.seq finish))
    have num : t.arrs "numbered"=(u.arrs "numbered").set (E i).val (ordinal v i) := by
      simp [t,c,Env.setArr,both.frame_arr "numbered" (by decide)]
    refine ⟨t,run,(run.frame_var "index" (by decide)).trans idx,by simp,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using (run.frame_var "length" (by decide)).trans length
    · change t.vars "name"=preceding (ordinal v) 1 (i.val+1)
      simpa [t,c] using label
    · change t.vars "lastKey"=preceding v 0 (i.val+1)
      simp [t]
    · exact (packed.copy (run.frame_arr _ (by decide))).setVar .. 
    · exact (perm.copy (run.frame_arr _ (by decide))).setVar ..
    · change n ≤ (t.arrs "numbered").length; rwa [array_length run]
    · intro j lt
      change (t.arrs "numbered")[(E j).val]?=_
      rw [num]
      by_cases eq : i=j
      · subst j; exact List.getElem?_set_self ((E i).isLt.trans_le space)
      · have dif : (E i).val≠(E j).val := fun e => eq (E.injective (Fin.ext e))
        rw [List.getElem?_set_ne dif]
        exact done _ (by have ne : j.val≠k := fun e => eq (Fin.ext e.symm); omega)
  obtain ⟨t,loop,final⟩ := for_range "index" "length" labelBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item base initial
  have r₁ := Lax808846Proofs.Reasoning.Run.assign (x := "lastKey") (evalB_lit (σ := s) (by omega : 0 < B))
  have r₂ := Lax808846Proofs.Reasoning.Run.assign (x := "name") (evalB_lit (σ := s.setVar "lastKey" 0) one)
  have run := r₁.seq (r₂.seq loop)
  refine ⟨t,run.mono (by change 2+(2+(26*n+6)) ≤ _; omega),by rw [array_length run]; exact room,?_⟩
  intro i
  have got := final.2.2.2.2.2.2.2 (E.symm i) (E.symm i).isLt
  rw [ordinal_permute key E,E.apply_symm_apply] at got
  exact got
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixRankMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- The bounded machine computes one full row of prefix ranks from the preceding row. -/
theorem double_native {B q : ℕ} (w : List (Fin q)) (k : ℕ) (s : Env)
    (nf : w.length < B) (sumfit : w.length+2^k < B) (uf : radixBase w < B) (packfit : radixBase w*radixBase w < B)
    (one : 1 < B) (len : s.vars "length"=w.length) (radix : s.vars "radix"=radixBase w)
    (span : s.vars "span"=2^k) (prev : Window s "numbered" w.length (ranks w k))
    (extra : w.length < (s.arrs "numbered").length) (hist : radixBase w ≤ (s.arrs "hist").length)
    (space : ∀ a, a∈["high","low","packed","tag","payload","sorted"] → w.length ≤ (s.arrs a).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B doubleRow s t (199*w.length+58*radixBase w+107) ∧
      Window t "numbered" w.length (ranks w (k+1)) := by
  let n := w.length
  let u := radixBase w
  let hi := ranks w k
  let lo := fun i : Fin n => rankAt hi (i.val+2^k)
  let key := fun i : Fin n => hi i*u+lo i
  have high (i : Fin n) : hi i < u := by
    have ok : i.val < w.length := i.isLt
    simpa only [rankAt,dif_pos ok] using rank_bounded w k i.val
  have low (i : Fin n) : lo i < u := rank_bounded w k _
  have full (i : Fin n) : key i < B := by
    have sep := Nat.mul_le_mul_right u (high i)
    rw [Nat.succ_mul] at sep
    have last := low i
    change hi i*u+lo i < B; change u*u < B at packfit; omega
  obtain ⟨a,make,upper,lower,packed⟩ := keys_native hi high s nf uf sumfit packfit len span radix prev extra
    (fun z hz => space z (by simp only [List.mem_cons,List.mem_singleton] at hz ⊢; tauto))
  obtain ⟨b,sort,order⟩ := pairs_native hi lo high low nf uf a ((make.frame_var "length" (by decide)).trans len)
    ((make.frame_var "radix" (by decide)).trans radix) upper lower (by rw [array_length make]; exact hist)
    (fun z hz => by rw [array_length make]; apply space; simp only [List.mem_cons,List.mem_singleton] at hz ⊢; tauto)
  let E := (pairPerm hi lo).symm
  have init := make.seq sort
  obtain ⟨c,label,next⟩ := labels_native key E (sorted_pair hi lo u low) nf one full b
    ((init.frame_var "length" (by decide)).trans len) (packed.copy (sort.frame_arr _ (by decide))) order
    (by rw [array_length init]; exact extra.le)
  refine ⟨c,(make.seq (sort.seq label)).mono ?_,next⟩
  change 47*n+21+(126*n+58*u+76+(26*n+10)) ≤ 199*n+58*u+107
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankHistory
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def History {q : ℕ} (s : Env) (w : List (Fin q)) (rows : ℕ) : Prop :=
  ∀ k, k < rows → ∀ i : Fin w.length, (s.arrs "history")[k*w.length+i.val]?=some (ranks w k i)
theorem History.copy {q : ℕ} {s t : Env} {w : List (Fin q)} {k : ℕ} (p : History s w k)
    (same : t.arrs "history"=s.arrs "history") : History t w k := by
  intro j hj i; rw [same]; exact p j hj i
theorem archive_native {B q : ℕ} (w : List (Fin q)) (k : ℕ) (s : Env) (nf : w.length < B)
    (len : s.vars "length"=w.length) (row : s.vars "rowStart"=k*w.length) (rf : (k+1)*w.length < B)
    (uf : radixBase w < B) (previous : History s w k) (src : Window s "numbered" w.length (ranks w k))
    (room : (k+1)*w.length ≤ (s.arrs "history").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B archiveRow s t (14*w.length+6) ∧ History t w (k+1) := by
  have slots : k*w.length+w.length < B := by simpa only [Nat.succ_mul] using rf
  have rest : k*w.length+w.length ≤ (s.arrs "history").length := by simpa only [Nat.succ_mul] using room
  have base := ReadAt.scalar (B := B) (n := w.length) (dst := "history") "rowStart" (k*w.length)
    (by decide) row (by omega)
  have addr := ReadAt.bin .add base (ReadAt.index nf) (fun i => by change k*w.length+i.val < B; have := i.isLt; omega)
  have value := (ReadAt.index (dst := "history") nf).get (idx := id) src (by decide) (fun i => by
    have low := rank_bounded w k i.val
    simp only [rankAt,dif_pos i.isLt] at low
    exact low.trans uf)
  obtain ⟨t,run,cells,frame⟩ := tabulate_native "history" _ _ s (fun i : Fin w.length => k*w.length+i.val)
    (ranks w k) len nf (fun i => by have := i.isLt; omega)
    (fun i j h => Fin.ext (Nat.add_left_cancel h)) (fun i t h eq => ⟨addr i t h eq,value i t h eq⟩)
  refine ⟨t,run,?_⟩
  intro j hj i
  by_cases eq : k=j
  · subst j; exact cells i
  · have lt : j < k := by omega
    rw [frame]
    · exact previous j lt i
    · intro m
      have sep := Nat.mul_le_mul_right w.length lt
      rw [Nat.succ_mul] at sep
      have stop := i.isLt
      omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.DoublingMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
structure Space (s : Env) (n u rows : ℕ) : Prop where
  numbered : n < (s.arrs "numbered").length
  histogram : u ≤ (s.arrs "hist").length
  aux : ∀ a, a∈["high","low","packed","tag","payload","sorted"] → n ≤ (s.arrs a).length
  history : rows*n ≤ (s.arrs "history").length
theorem Space.after {B K n u depth : ℕ} {c : Com} {s t : Env} (room : Space s n u depth)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) : Space t n u depth :=
  ⟨by rw [array_length run]; exact room.numbered,by rw [array_length run]; exact room.histogram,
    fun a h => by rw [array_length run]; exact room.aux a h,by rw [array_length run]; exact room.history⟩
theorem Space.setVar {s : Env} {n u depth : ℕ} (room : Space s n u depth) (x : String) (i : ℕ) :
    Space (s.setVar x i) n u depth := ⟨room.numbered,room.histogram,room.aux,room.history⟩
theorem levels_native {B q : ℕ} (w : List (Fin q)) (rounds : ℕ) (s : Env) (nf : w.length < B)
    (uf : radixBase w < B) (one : 1 < B) (uf2 : radixBase w*radixBase w < B)
    (rf : rounds < B) (bank : (rounds+1)*w.length < B) (jump : w.length+2^rounds < B)
    (len : s.vars "length"=w.length) (radix : s.vars "radix"=radixBase w)
    (size : s.vars "rounds"=rounds) (first : s.vars "rowStart"=0) (span : s.vars "span"=1)
    (space : Space s w.length (radixBase w) (rounds+1)) (history : History s w 1)
    (base : Window s "numbered" w.length (ranks w 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B buildLevels s t
      ((213*w.length+58*radixBase w+129)*rounds+6) ∧
      History t w (rounds+1) ∧ Window t "numbered" w.length (ranks w rounds) := by
  let n := w.length
  let u := radixBase w
  let I (k : ℕ) (t : Env) := t.vars "level"=k ∧ t.vars "rounds"=rounds ∧
    t.vars "length"=n ∧ t.vars "radix"=u ∧ t.vars "rowStart"=k*n ∧ t.vars "span"=2^k ∧
    Space t n u (rounds+1) ∧ History t w (k+1) ∧ Window t "numbered" n (ranks w k)
  have init : I 0 (s.setVar "level" 0) := ⟨by simp,by simpa using size,by simpa [n] using len,
    by simpa [u] using radix,by simpa using first,by simpa using span,space.setVar ..,
    history.copy rfl,base.setVar ..⟩
  have item k (lt : k < rounds) t (inv : I k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B levelBody t z (213*n+58*u+121) ∧
        z.vars "level"=k ∧ I (k+1) (z.setVar "level" (k+1)) := by
    obtain ⟨level,round,tn,tu,off,step,room,old,names⟩ := inv
    have exp : 2^(k+1) ≤ 2^rounds := Nat.pow_le_pow_right (by decide) lt
    have double : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    have reach : (k+1+1)*n ≤ (rounds+1)*n := Nat.mul_le_mul_right n (by omega)
    have fit : (k+1+1)*n < B := reach.trans_lt bank
    obtain ⟨a,sorted,newNames⟩ := double_native w k t nf (by rw [double] at exp; omega) uf uf2 one tn tu step
      names room.numbered room.histogram room.aux
    have now := (sorted.frame_var "rowStart" (by decide)).trans off
    have ln := (sorted.frame_var "length" (by decide)).trans tn
    have addFit : k*n+n < B := by rw [Nat.succ_mul,Nat.succ_mul] at fit; omega
    have advanceRow := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_bin (op := .add)
      (read_scalar now (by omega)) (read_scalar ln nf) addFit)
    let b := a.setVar "rowStart" (k*n+n)
    have prefixRun := sorted.seq advanceRow
    have start : b.vars "rowStart"=(k+1)*n := by simp [b,Nat.succ_mul]
    obtain ⟨c,save,all⟩ := archive_native w (k+1) b nf ((prefixRun.frame_var "length" (by decide)).trans tn)
      start fit uf (old.copy (prefixRun.frame_arr _ (by decide))) (newNames.setVar ..)
      (reach.trans ((room.after prefixRun).history))
    have archived := prefixRun.seq save
    have current := (archived.frame_var "span" (by decide)).trans step
    have expFit : 2^k+2^k < B := by rw [double] at exp; omega
    have e := read_scalar current (show 2^k < B by omega)
    have grow := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_bin (op := .add) e e expFit)
    let z := c.setVar "span" (2^k+2^k)
    have run := sorted.seq (advanceRow.seq (save.seq grow))
    have bound : Lax808846Proofs.Reasoning.Run B levelBody t z (213*n+58*u+121) :=
      run.mono (by change 199*n+58*u+107+(4+(14*n+6+4)) ≤ _; omega)
    refine ⟨z,bound,(bound.frame_var _ (by decide)).trans level,by simp,?_,?_,?_,?_,?_,
      (room.after bound).setVar ..,all.copy rfl,?_⟩
    · simpa using (bound.frame_var "rounds" (by decide)).trans round
    · simpa using (bound.frame_var "length" (by decide)).trans tn
    · simpa using (bound.frame_var "radix" (by decide)).trans tu
    · simpa [z] using (save.frame_var "rowStart" (by decide)).trans start
    · simp [z,double]
    · exact ((newNames.setVar "rowStart" (k*n+n)).copy (save.frame_arr _ (by decide))).setVar "span" _ |>.setVar "level" _
  obtain ⟨t,run,final⟩ := for_range "level" "rounds" levelBody I rf (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run.mono (by rw [show 213*n+58*u+121+8=213*n+58*u+129 by omega]),final.2.2.2.2.2.2.2⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixInitialization
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem setup_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (uf : radixBase w < B) (fit : w.length.log2+1 < B) (one : 1 < B)
    (logs : (s.arrs "logs")[w.length]?=some w.length.log2) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (rankSetup q) s t 13 ∧
      t.vars "radix"=radixBase w ∧ t.vars "rounds"=w.length.log2+1 ∧ t.vars "span"=1 ∧ t.vars "rowStart"=0 := by
  have nsmall : w.length < B := by unfold radixBase at uf; omega
  have add := evalB_bin (op := .add) (read_scalar len nsmall) (evalB_lit (show q+1 < B by unfold radixBase at uf; omega))
    (show w.length+(q+1) < B by unfold radixBase at uf; omega)
  have header := Lax808846Proofs.Reasoning.Run.assign (x := "radix") add
  let a := s.setVar "radix" (w.length+(q+1))
  have lengthA : a.vars "length"=w.length := by simpa [a] using len
  have log := evalB_get (read_scalar lengthA nsmall) (show (a.arrs "logs")[w.length]?=some w.length.log2 from logs) (by omega)
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "rounds") (evalB_bin (op := .add) log (evalB_lit one) fit)
  let b := a.setVar "rounds" (w.length.log2+1)
  have span := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_lit (σ := b) one)
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_lit (σ := b.setVar "span" 1) (by omega : 0 < B))
  refine ⟨_,header.seq (count.seq (span.seq reset)),?_,?_,?_,?_⟩ <;> simp [b,a,radixBase] <;> omega
theorem first_row_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (uf : radixBase w < B) (addr : s.vars "rowStart"=0) (nf : w.length < B) (one : 1 < B)
    (data : Window s "letters" w.length (fun i => (w[i.val]).val))
    (dest : w.length ≤ (s.arrs "numbered").length) (bank : w.length ≤ (s.arrs "history").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (.seq firstRow archiveRow) s t (28*w.length+12) ∧
      Window t "numbered" w.length (ranks w 0) ∧ History t w 1 := by
  have fits (i : Fin w.length) : w[i.val].val+1 < B := by
    have lit := w[i.val].isLt
    unfold radixBase at uf
    omega
  have raw := (ReadAt.index (dst := "numbered") nf).get (idx := id) data (by decide) (fun i => by change w[i.val].val < B; have := fits i; omega)
  have word := ReadAt.bin .add raw (ReadAt.lit 1 one) fits
  obtain ⟨a,fill,orig⟩ := map_native "numbered" (ranks w 0) _ len nf dest word
  obtain ⟨t,save,valid⟩ := archive_native w 0 a nf ((fill.frame_var "length" (by decide)).trans len)
    (by simpa only [Nat.zero_mul] using (fill.frame_var "rowStart" (by decide)).trans addr)
    (by simpa using nf) uf (fun _ h => by omega) orig (by rw [array_length fill]; simpa using bank)
  exact ⟨t,(fill.seq save).mono (by change 14*w.length+6+(14*w.length+6) ≤ _; omega),
    orig.copy (save.frame_arr _ (by decide)),valid⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.LCEComparison
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem eval_name {B q : ℕ} (w : List (Fin q)) (s : Env) (k : ℕ) (x : String) (i : Fin w.length)
    (len : s.vars "length"=w.length) (level : s.vars "probeLevel"=k) (p : s.vars x=i.val)
    (nf : w.length < B) (kf : k < B) (uf : radixBase w < B) (room : (k+1)*w.length < B) (past : History s w (k+1)) :
    (nameAt x).evalB B s=some (ranks w k i) := by
  rw [Nat.succ_mul] at room
  have mul := evalB_bin (op := .mul) (read_scalar level kf) (read_scalar len nf) (show k*w.length < B by omega)
  have addr := evalB_bin (op := .add) mul (read_scalar p (i.isLt.trans nf)) (show k*w.length+i.val < B by have := i.isLt; omega)
  have bit := rank_bounded w k i.val
  simp only [rankAt,dif_pos i.isLt] at bit
  exact evalB_get addr (past k (by omega) i) (bit.trans uf)
theorem compare_native {B q : ℕ} (w : List (Fin q)) (s : Env) (k i j a : ℕ)
    (len : s.vars "length"=w.length) (level : s.vars "probeLevel"=k) (left : s.vars "posI"=i)
    (right : s.vars "posJ"=j) (extent : s.vars "extent"=a) (block : s.vars "block"=2^k)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (ha : a ≤ w.length)
    (kf : k < B) (limit : w.length+2^k < B) (uf : radixBase w < B) (room : (k+1)*w.length < B)
    (past : History s w (k+1)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B compareBlock s t 30 ∧
      t.vars "extent"=a+(if dyadicEqual w k i j then 2^k else 0) := by
  have scale : 0 < 2^k := by positivity
  have nf : w.length < B := by omega
  have useN := read_scalar len nf
  have d := read_scalar block (show 2^k < B by omega)
  have il := evalB_bin (op := .add) (read_scalar left (by omega)) d (show i+2^k < B by omega)
  have jr := evalB_bin (op := .add) (read_scalar right (by omega)) d (show j+2^k < B by omega)
  have c₁ := evalB_condLt useN il
  have c₂ := evalB_condLt useN jr
  let outside (v : String) := Cond.lt (.var "length") (.add (.var v) (.var "block"))
  change (outside "posI").evalB B s=some (decide (w.length < i+2^k)) at c₁
  change (outside "posJ").evalB B s=some (decide (w.length < j+2^k)) at c₂
  by_cases l : w.length < i+2^k
  · have h : ¬i+2^k ≤ w.length := by omega
    refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_true (b := outside "posI") (d := .ite (outside "posJ") .skip takeIfEqual)
      (by simpa only [l,decide_true,decide_false] using c₁) Lax808846Proofs.Reasoning.Run.skip).mono (by decide),?_⟩
    simpa [dyadicEqual,h] using extent
  · by_cases r : w.length < j+2^k
    · have h : ¬j+2^k ≤ w.length := by omega
      have skip := Lax808846Proofs.Reasoning.Run.ite_true (b := outside "posJ") (d := takeIfEqual) (by simpa only [r,decide_true,decide_false] using c₂) Lax808846Proofs.Reasoning.Run.skip
      refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_false (b := outside "posI") (c := .skip) (by simpa only [l,decide_true,decide_false] using c₁) skip).mono (by decide),?_⟩
      simpa [dyadicEqual,h] using extent
    · let x : Fin w.length := ⟨i,by omega⟩
      let y : Fin w.length := ⟨j,by omega⟩
      have eq := evalB_condEq (eval_name w s k "posI" x len level left nf kf uf room past)
        (eval_name w s k "posJ" y len level right nf kf uf room past)
      have query : dyadicEqual w k i j=decide (ranks w k x=ranks w k y) := by
        simp [dyadicEqual,rankAt,show i+2^k ≤ w.length by omega,show j+2^k ≤ w.length by omega,x,y,
          show i < w.length by omega,show j < w.length by omega]
      have test : ∃ t, Lax808846Proofs.Reasoning.Run B takeIfEqual s t 18 ∧
          t.vars "extent"=a+(if dyadicEqual w k i j then 2^k else 0) := by
        by_cases same : ranks w k x=ranks w k y
        · have add := Lax808846Proofs.Reasoning.Run.assign (x := "extent")
            (evalB_bin (op := .add) (read_scalar extent (by omega)) d (show a+2^k < B by omega))
          exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_true (b := .eq (nameAt "posI") (nameAt "posJ")) (d := .skip) (eq.trans (congrArg some (by simp [same]))) add,by simp [query,same]⟩
        · refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_false (b := .eq (nameAt "posI") (nameAt "posJ")) (c := .assign "extent" (.add (.var "extent") (.var "block")))
            (eq.trans (congrArg some (by simp [same]))) Lax808846Proofs.Reasoning.Run.skip).mono (by decide),?_⟩
          simpa [query,same] using extent
      obtain ⟨t,checked,value⟩ := test
      exact ⟨t,Lax808846Proofs.Reasoning.Run.ite_false (b := outside "posI") (c := .skip) (by simpa only [l,decide_true,decide_false] using c₁)
        (Lax808846Proofs.Reasoning.Run.ite_false (b := outside "posJ") (c := .skip) (by simpa only [r,decide_true,decide_false] using c₂) checked),value⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.LCEIteration
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem prepare_native {B R k i j a : ℕ} (s : Env) (lt : k < R) (rf : R < B) (one : 1 < B)
    (idx : s.vars "probe"=k) (limit : s.vars "rounds"=R) (l : s.vars "queryI"=i)
    (r : s.vars "queryJ"=j) (extent : s.vars "extent"=a)
    (left : i+a < B) (right : j+a < B) (powerFit : 2^R < B) (powers : Window s "powers" R (fun t => 2^t.val)) :
    let h := R-(k+1)
    ∃ t, Lax808846Proofs.Reasoning.Run B prepareLevel s t 17 ∧ t.vars "probeLevel"=h ∧ t.vars "block"=2^h ∧
      t.vars "posI"=i+a ∧ t.vars "posJ"=j+a := by
  intro h
  have hlt : h < R := by dsimp [h]; omega
  have sub := evalB_bin (op := .sub) (read_scalar limit rf) (evalB_lit one) (show R-1 < B by omega)
  have subtract := evalB_bin (op := .sub) sub (read_scalar idx (lt.trans rf)) (show R-1-k < B by omega)
  have lvl : R-1-k=h := by dsimp [h]; omega
  have doLevel := Lax808846Proofs.Reasoning.Run.assign (x := "probeLevel") subtract
  let v := s.setVar "probeLevel" (R-1-k)
  have hv : v.vars "probeLevel"=h := by simp [v,lvl]
  have hf : 2^h < B := (Nat.pow_le_pow_right (by decide) hlt.le).trans_lt powerFit
  have entry : (v.arrs "powers")[h]?=some (2^h) := powers.get ⟨h,hlt⟩
  have block := Lax808846Proofs.Reasoning.Run.assign (x := "block") (evalB_get (read_scalar hv (hlt.trans rf)) entry hf)
  let b := v.setVar "block" (2^h)
  have sumI := evalB_bin (op := .add) (read_scalar (show b.vars "queryI"=i by simpa [b,v] using l) (by omega))
    (read_scalar (show b.vars "extent"=a by simpa [b,v] using extent) (by omega)) left
  have goI := Lax808846Proofs.Reasoning.Run.assign (x := "posI") sumI
  let c := b.setVar "posI" (i+a)
  have sumJ := evalB_bin (op := .add) (read_scalar (show c.vars "queryJ"=j by simpa [c,b,v] using r) (by omega))
    (read_scalar (show c.vars "extent"=a by simpa [c,b,v] using extent) (by omega)) right
  have goJ := Lax808846Proofs.Reasoning.Run.assign (x := "posJ") sumJ
  exact ⟨_,doLevel.seq (block.seq (goI.seq goJ)),by simp [c,b,v,lvl],by simp [c,b],by simp [c],by simp⟩
private theorem greedy_step {q : ℕ} (w : List (Fin q)) (i j a h : ℕ) (valid : Common w i j a) :
    let query := dyadicEqual w
    let d := if query h (i+a) (j+a) then 2^h else 0
    Common w i j (a+d) ∧
      a+d+extend query h (i+(a+d)) (j+(a+d))=a+extend query (h+1) (i+a) (j+a) := by
  intro Q d
  by_cases yes : Q h (i+a) (j+a)=true
  · have same := (dyadic_equal w h (i+a) (j+a)).mp yes
    simp only [d,if_pos yes,extend,yes,if_true]
    exact ⟨(common_add w i j a _).mpr ⟨valid,same⟩,by simp [Nat.add_assoc]⟩
  · simpa [d,extend,yes] using valid
theorem extension_native {B q R : ℕ} (w : List (Fin q)) (i j : ℕ) (s : Env)
    (len : s.vars "length"=w.length) (rounds : s.vars "rounds"=R) (qi : s.vars "queryI"=i) (qj : s.vars "queryJ"=j)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (rf : R < B) (one : 1 < B)
    (width : w.length+2^R < B) (uf : radixBase w < B) (bank : R*w.length < B)
    (data : History s w R) (powers : Window s "powers" R (fun t => 2^t.val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B extendCode s t (55*R+8) ∧
      t.vars "extent"=extend (dyadicEqual w) R i j := by
  let eqAt := dyadicEqual w
  let P k (t : Env) := t.vars "probe"=k ∧ t.vars "rounds"=R ∧ t.vars "length"=w.length ∧
    t.vars "queryI"=i ∧ t.vars "queryJ"=j ∧ History t w R ∧ Window t "powers" R (fun a => 2^a.val) ∧
    ∃ a, t.vars "extent"=a ∧ Common w i j a ∧ a+extend eqAt (R-k) (i+a) (j+a)=extend eqAt R i j
  let base := s.setVar "extent" 0
  have init : P 0 (base.setVar "probe" 0) := ⟨by simp,by simpa [base] using rounds,by simpa [base] using len,
    by simpa [base] using qi,by simpa [base] using qj,data.copy rfl,powers.setVar .. |>.setVar ..,
    0,by simp [base],⟨by simpa using hi,by simpa using hj,by simp [SubstringIndex.slice]⟩,by simp⟩
  have item k (lt : k < R) t (inv : P k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B extendBody t z 47 ∧ z.vars "probe"=k ∧ P (k+1) (z.setVar "probe" (k+1)) := by
    obtain ⟨idx,cap,tn,left,right,all,table,a,extent,matched,remainder⟩ := inv
    let h := R-(k+1)
    have hlt : h < R := by dsimp [h]; omega
    have ia := matched.1
    have ja := matched.2.1
    have positive : 0 < 2^R := by positivity
    obtain ⟨v,prep,lv,bv,iv,jv⟩ := prepare_native t lt rf one idx cap left right extent
      (by omega) (by omega) (by omega) table
    have saved := all.copy (prep.frame_arr _ (by decide))
    have localRoom : (h+1)*w.length < B := (Nat.mul_le_mul_right _ hlt).trans_lt bank
    have smallStep : 2^h ≤ 2^R := Nat.pow_le_pow_right (by decide) hlt.le
    obtain ⟨z,cmp,value⟩ := compare_native w v h (i+a) (j+a) a ((prep.frame_var "length" (by decide)).trans tn)
      lv iv jv ((prep.frame_var "extent" (by decide)).trans extent) bv ia ja (by omega) (hlt.trans rf)
      (by omega) uf localRoom (fun r hr => saved r (by omega))
    have step := greedy_step w i j a h matched
    let d := if eqAt h (i+a) (j+a) then 2^h else 0
    have run : Lax808846Proofs.Reasoning.Run B extendBody t z 47 := prep.seq cmp
    refine ⟨z,run,(run.frame_var "probe" (by decide)).trans idx,by simp,?_,?_,?_,?_,?_,?_,a+d,?_,step.1,?_⟩
    · simpa using (run.frame_var "rounds" (by decide)).trans cap
    · simpa using (run.frame_var "length" (by decide)).trans tn
    · simpa using (run.frame_var "queryI" (by decide)).trans left
    · simpa using (run.frame_var "queryJ" (by decide)).trans right
    · exact all.copy (run.frame_arr _ (by decide))
    · exact (table.copy (run.frame_arr _ (by decide))).setVar ..
    · simpa using value
    · have levels : h+1=R-k := by dsimp [h]; omega
      exact step.2.trans (by rw [levels]; exact remainder)
  obtain ⟨t,run,final⟩ := for_range "probe" "rounds" extendBody P rf (fun _ _ h => ⟨h.1,h.2.1⟩) item base init
  obtain ⟨a,extent,_,last⟩ := final.2.2.2.2.2.2.2
  have initRun := Lax808846Proofs.Reasoning.Run.assign (x := "extent") (evalB_lit (σ := s) (by omega : 0 < B))
  exact ⟨t,(initRun.seq run).mono (by change 2+(55*R+6) ≤ _; omega),extent.trans (by simpa [extend] using last)⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixPermutationMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- Invert the final rank permutation in one scatter, including the empty
suffix at rank zero. No search for inverse images occurs in the machine. -/
theorem inverse_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length+1)
    (cap : w.length+1 < B) (order : Window s "numbered" (w.length+1) (fun i => (suffixRank w i).val))
    (space : w.length+1 ≤ (s.arrs "starts").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B invertRanks s t (12*(w.length+1)+6) ∧
      Window t "starts" (w.length+1) (fun i => (suffixOrdering w i).val) := by
  let E := Equiv.ofBijective (suffixRank w) (suffix_permutation w)
  have rd := (ReadAt.index (dst := "starts") cap).get (idx := id) order (by decide) (fun i => (suffixRank w i).isLt.trans cap)
  obtain ⟨t,run,put,_⟩ := tabulate_native "starts" _ (.var "index") s (fun i => (suffixRank w i).val)
    Fin.val len cap (fun i => (suffixRank w i).isLt.trans_le space)
    (fun i j eq => (suffix_permutation w).1 (Fin.ext eq))
    (fun i t pos same => ⟨rd i t pos same,ReadAt.index cap i t pos same⟩)
  refine ⟨t,run,by rw [array_length run]; exact space,?_⟩
  intro i
  have eq : suffixRank w (suffixOrdering w i)=i := E.apply_symm_apply i
  simpa only [eq] using put (suffixOrdering w i)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.HeightMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem ordered_at {q : ℕ} (w : List (Fin q)) (s : Env) (r : ℕ) (fit : r ≤ w.length)
    (order : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val)) :
    (s.arrs "starts")[r]?=some (startAt w r) := by
  simpa only [startAt,dif_pos fit] using order.get ⟨r,by omega⟩
private theorem read_adjacent {B q : ℕ} (w : List (Fin q)) (r : ℕ) (s : Env) (idx : s.vars "index"=r)
    (small : r < w.length) (nf : w.length < B) (one : 1 < B) (order : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B readAdjacent s t 8 ∧ t.vars "queryI"=startAt w r ∧ t.vars "queryJ"=startAt w (r+1) := by
  have rd := read_scalar idx (small.trans nf)
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "queryI")
    (evalB_get rd (ordered_at w s r small.le order) ((start_fits ..).trans_lt nf))
  let a := s.setVar "queryI" (startAt w r)
  have plus := evalB_bin (op := .add) (read_scalar (show a.vars "index"=r by simpa [a] using idx) (small.trans nf))
    (evalB_lit one) (show r+1 < B by omega)
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "queryJ")
    (evalB_get plus (ordered_at w a (r+1) small (order.setVar ..)) ((start_fits ..).trans_lt nf))
  exact ⟨_,first.seq second,by simp [a],by simp⟩
theorem heights_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (rounds : s.vars "rounds"=w.length.log2+1) (start : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val))
    (data : History s w (w.length.log2+1)) (power : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (nf : w.length < B) (rf : w.length.log2+1 < B) (one : 1 < B) (width : w.length+2^(w.length.log2+1) < B)
    (uf : radixBase w < B) (bank : (w.length.log2+1)*w.length < B) (space : w.length ≤ (s.arrs "heights").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B heightCode s t ((55*(w.length.log2+1)+27)*w.length+6) ∧
      Window t "heights" w.length (fun i => heightAt w i.val) := by
  let R := w.length.log2+1
  let I k (v : Env) := v.vars "index"=k ∧ v.vars "length"=w.length ∧ v.vars "rounds"=R ∧
    Window v "starts" (w.length+1) (fun i => (suffixOrdering w i).val) ∧
    History v w R ∧ Window v "powers" R (fun i => 2^i.val) ∧ w.length ≤ (v.arrs "heights").length ∧
    ∀ j, j < k → (v.arrs "heights")[j]?=some (heightAt w j)
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,by simpa [R] using rounds,
    start.setVar ..,data.copy rfl,power.setVar ..,space,fun _ h => by omega⟩
  have item k (lt : k < w.length) v (inv : I k v) : ∃ z, Lax808846Proofs.Reasoning.Run B heightBody v z (55*R+19) ∧
      z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    obtain ⟨ix,ln,rs,order,archive,paths,capacity,old⟩ := inv
    obtain ⟨a,load,i,j⟩ := read_adjacent w k v ix lt nf one order
    obtain ⟨b,extend,extent⟩ := extension_native w _ _ a ((load.frame_var "length" (by decide)).trans ln)
      ((load.frame_var "rounds" (by decide)).trans rs) i j (start_fits ..) (start_fits ..) rf one
      width uf bank (archive.copy (load.frame_arr _ (by decide))) (paths.copy (load.frame_arr _ (by decide)))
    have both := load.seq extend
    have e : b.vars "extent"=heightAt w k := extent
    have hbound := (heights_ok w k (heightAt w k)).mp (le_refl _)
    have eb : heightAt w k < B := by have := hbound.1; omega
    have idxb := (both.frame_var "index" (by decide)).trans ix
    have room : k < (b.arrs "heights").length := by rw [array_length both]; exact lt.trans_le capacity
    have write := Lax808846Proofs.Reasoning.Run.store (a := "heights") (read_scalar idxb (lt.trans nf)) (read_scalar e eb) room
    let z := b.setArr "heights" k (heightAt w k)
    have run : Lax808846Proofs.Reasoning.Run B heightBody v z (55*R+19) :=
      (load.seq (extend.seq write)).mono (by change 8+(55*R+8+3) ≤ _; omega)
    refine ⟨z,run,(run.frame_var "index" (by decide)).trans ix,by simp,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using (run.frame_var "length" (by decide)).trans ln
    · simpa using (run.frame_var "rounds" (by decide)).trans rs
    · exact (order.copy (run.frame_arr _ (by decide))).setVar ..
    · exact archive.copy (run.frame_arr "history" (by decide))
    · exact (paths.copy (run.frame_arr _ (by decide))).setVar ..
    · change w.length ≤ (z.arrs "heights").length; rwa [array_length run]
    · intro j hj
      change (z.arrs "heights")[j]?=_
      have arr : z.arrs "heights"=(v.arrs "heights").set k (heightAt w k) := by
        simp [z,Env.setArr,both.frame_arr "heights" (by decide)]
      rw [arr]
      by_cases eq : k=j
      · subst j; exact List.getElem?_set_self (lt.trans_le capacity)
      · rw [List.getElem?_set_ne eq]; exact old j (by omega)
  obtain ⟨t,run,res⟩ := for_range "index" "length" heightBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run.mono (by rw [show 55*R+19+8=55*R+27 by omega]),by rw [array_length run]; exact space,
    fun i => res.2.2.2.2.2.2.2 i.val i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixPreprocessing
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem invert_all {B q : ℕ} (w : List (Fin q)) (s : Env) (nf : w.length+1 < B)
    (len : s.vars "length"=w.length) (src : Window s "numbered" w.length (ranks w (w.length.log2+1)))
    (room : w.length < (s.arrs "numbered").length) (dest : w.length+1 ≤ (s.arrs "starts").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B invertAll s t (12*w.length+29) ∧ t.vars "length"=w.length ∧
      Window t "starts" (w.length+1) (fun i => (suffixOrdering w i).val) ∧
      Window t "numbered" (w.length+1) (fun i => (suffixRank w i).val) := by
  obtain ⟨a,zero,ranks⟩ := sentinel_native _ s (by omega : w.length < B) len src room
  have ln := (zero.frame_var "length" (by decide)).trans len
  have step := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .add)
    (read_scalar ln (by omega)) (evalB_lit (by omega : 1 < B)) nf)
  let d := a.setVar "length" (w.length+1)
  have ids : Window d "numbered" (w.length+1) (fun i => (suffixRank w i).val) := ranks.setVar ..
  obtain ⟨b,scatter,ordering⟩ := inverse_native w d (by simp [d]) nf ids (by change w.length+1 ≤ (a.arrs "starts").length; rw [array_length zero]; exact dest)
  have inb := (scatter.frame_var "length" (by decide)).trans (show d.vars "length"=w.length+1 by simp [d])
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .sub)
    (read_scalar inb nf) (evalB_lit (by omega : 1 < B)) (show w.length+1-1 < B by omega))
  refine ⟨_,(zero.seq (step.seq (scatter.seq reset))).mono ?_,by simp,ordering.setVar ..,
    (ids.copy (scatter.frame_arr _ (by decide))).setVar ..⟩
  change 3+(4+(12*(w.length+1)+6+4)) ≤ _; omega
theorem suffix_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (nf : w.length+1 < B) (uf : radixBase w < B) (uf2 : radixBase w*radixBase w < B)
    (rf : w.length.log2+1 < B) (bank : ((w.length.log2+1)+1)*w.length < B) (jump : w.length+2^(w.length.log2+1) < B)
    (chars : Window s "letters" w.length (fun i => w[i.val].val))
    (logs : (s.arrs "logs")[w.length]?=some w.length.log2)
    (pows : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (space : Space s w.length (radixBase w) (w.length.log2+1+1))
    (startSpace : w.length+1 ≤ (s.arrs "starts").length) (heightSpace : w.length ≤ (s.arrs "heights").length) :
    let R := w.length.log2+1
    ∃ t, Lax808846Proofs.Reasoning.Run B (suffixCode q) s t
      ((213*w.length+58*radixBase w+129)*R+(55*R+67)*w.length+66) ∧
      Window t "numbered" (w.length+1) (fun i => (suffixRank w i).val) ∧
      Window t "starts" (w.length+1) (fun i => (suffixOrdering w i).val) ∧
      Window t "heights" w.length (fun i => heightAt w i.val) ∧
      t.vars "length"=w.length ∧ t.vars "rounds"=R := by
  intro R
  have nsmall : w.length < B := by omega
  have one : 1 < B := by omega
  obtain ⟨a,setup,radix,rounds,span,off⟩ := setup_native w s len uf rf one logs
  have lenA := (setup.frame_var "length" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans len
  have sp := space.after setup
  have smallbank : w.length ≤ (a.arrs "history").length := by
    have bound := sp.history
    rw [Nat.succ_mul] at bound; omega
  obtain ⟨b,init,names,archive⟩ := first_row_native w a lenA uf off nsmall one (chars.copy (setup.frame_arr _ (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)))
    sp.numbered.le smallbank
  have openInput := setup.seq init
  obtain ⟨c,levels,past,allRanks⟩ := levels_native w R b nsmall uf one uf2 rf bank jump
    ((openInput.frame_var "length" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans len) ((init.frame_var "radix" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans radix)
    ((init.frame_var "rounds" (by decide)).trans rounds) ((init.frame_var "rowStart" (by decide)).trans off)
    ((init.frame_var "span" (by decide)).trans span) (space.after openInput) archive names
  have built : Lax808846Proofs.Reasoning.Run B (buildRankTable q) s c
      (13+(28*w.length+12+((213*w.length+58*radixBase w+129)*R+6))) := setup.seq (init.seq levels)
  obtain ⟨d,reverse,ln,starts,rank⟩ := invert_all w c nf ((built.frame_var "length" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans len)
    allRanks (space.after built).numbered (by rw [array_length built]; exact startSpace)
  have both := built.seq reverse
  have depth : d.vars "rounds"=R := (reverse.frame_var _ (by decide)).trans
    ((levels.frame_var _ (by decide)).trans ((init.frame_var _ (by decide)).trans rounds))
  have memory : R*w.length < B := (Nat.mul_le_mul_right w.length (Nat.le_succ R)).trans_lt bank
  obtain ⟨t,heights,valid⟩ := heights_native w d ln depth starts (fun j hj i =>
    (past.copy (reverse.frame_arr "history" (by decide))) j (by omega) i) (pows.copy (both.frame_arr _ (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)))
    nsmall rf one jump uf memory (by rw [array_length both]; exact heightSpace)
  refine ⟨t,(built.seq (reverse.seq heights)).mono ?_,rank.copy (heights.frame_arr _ (by decide)),
    starts.copy (heights.frame_arr _ (by decide)),valid,(heights.frame_var "length" (by decide)).trans ln,
    (heights.frame_var "rounds" (by decide)).trans depth⟩
  change 13+(28*w.length+12+((213*w.length+58*radixBase w+129)*R+6))+
    (12*w.length+29+((55*R+27)*w.length+6)) ≤ _
  ring_nf; omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.IndexSentinel
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem empty_rank {q : ℕ} (w : List (Fin q)) : rankOfStart w w.length=0 := by
  simp [rankOfStart,suffixRank,orderKey,rankAt]
theorem rank_as_array {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) :
    (suffixRank w i).val=rankOfStart w i.val := by
  have inside : i.val ≤ w.length := Nat.le_of_lt_succ i.isLt
  simp [rankOfStart,inside]
theorem order_as_array {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) :
    (suffixOrdering w i).val=startAt w i.val := by
  have inside : i.val ≤ w.length := Nat.le_of_lt_succ i.isLt
  simp [startAt,inside]
theorem rank_as_padded {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) :
    rankOfStart w i.val=padded (fun j : Fin w.length => rankOfStart w j.val) i.val := by
  by_cases fit : i.val < w.length
  · simp [padded,fit]
  · have eq : i.val=w.length := by have := i.isLt; omega
    simp [padded,fit,eq,empty_rank]
theorem rmq_input {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length) (nf : w.length+1 < B)
    (heights : Window s "heights" w.length (fun j => heightAt w j.val))
    (space : w.length < (s.arrs "heights").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B prepareRMQ s t 11 ∧ t.vars "length"=w.length+1 ∧
      t.vars "lastPos"=w.length ∧ t.vars "stride"=w.length+1 ∧
      Window t "heights" (w.length+1) (fun i => padded (fun j : Fin w.length => heightAt w j.val) i.val) := by
  have input := read_scalar len (show w.length < B by omega)
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "lastPos") input
  let a := s.setVar "lastPos" w.length
  have idx := read_scalar (show a.vars "length"=w.length by simpa [a] using len) (show w.length < B by omega)
  have sentinel := Lax808846Proofs.Reasoning.Run.store (a := "heights") idx (evalB_lit (by omega : 0 < B)) (show w.length < (a.arrs "heights").length from space)
  let b := a.setArr "heights" w.length 0
  have plus := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .add)
    (read_scalar (show b.vars "length"=w.length by simpa [b,a] using len) (by omega)) (evalB_lit (by omega : 1 < B)) nf)
  let c := b.setVar "length" (w.length+1)
  have stride := Lax808846Proofs.Reasoning.Run.assign (x := "stride") (read_scalar (show c.vars "length"=w.length+1 by simp [c]) nf)
  let t := c.setVar "stride" (w.length+1)
  have all : Lax808846Proofs.Reasoning.Run B prepareRMQ s t 11 := save.seq (sentinel.seq (plus.seq stride))
  refine ⟨t,all,by simp [t,c],by simp [t,c,b,a],by simp [t],by rw [array_length all]; exact space,?_⟩
  intro i
  have arr : t.arrs "heights"=(s.arrs "heights").set w.length 0 := by simp [t,c,b,a,Env.setArr]
  rw [arr]
  by_cases last : i.val=w.length
  · rw [last,List.getElem?_set_self space]; simp [padded]
  · have fit : i.val < w.length := by have := i.isLt; omega
    rw [List.getElem?_set_ne (Ne.symm last)]
    simpa only [padded,dif_pos fit] using heights.get ⟨i.val,fit⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.MinTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem rmq_native {B n R : ℕ} (v : Fin n → ℕ) (src bank : String) (sn : src≠bank) (bn : bank≠"minScratch")
    (s : Env) (len : s.vars "length"=n+1) (last : s.vars "lastPos"=n) (rounds : s.vars "rounds"=R)
    (data : Window s src (n+1) (fun i => padded v i.val)) (fit : ∀ i, v i < B)
    (nf : n+1 < B) (rf : R < B) (bankFit : (R+1)*(n+1) < B) (width : n+2^R < B)
    (bankRoom : (R+1)*(n+1) ≤ (s.arrs bank).length) (scratch : n+1 ≤ (s.arrs "minScratch").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (rmqCode src bank) s t
      ((44*(n+1)+28)*R+14*(n+1)+16) ∧
      Rows t bank (fun k (i : Fin (n+1)) => minLevel (padded v) k i.val) (R+1) := by
  let W := n+1
  let val := fun k (i : Fin W) => minLevel (padded v) k i.val
  have one : 1 < B := by omega
  let a := (s.setVar "rowStart" 0).setVar "span" 1
  have z := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_lit (σ := s) (by omega : 0 < B))
  have o := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_lit (σ := s.setVar "rowStart" 0) one)
  have all (k : ℕ) (i : Fin W) : val k i < B := min_level_bound v (by omega) fit k i.val
  have baseRoom : W ≤ (s.arrs bank).length := by rw [Nat.succ_mul] at bankRoom; dsimp [W]; omega
  obtain ⟨b,start,first⟩ := copy_row src bank sn val (k := 0) nf (by simpa [a,W] using len)
    (by simp [a]) (by simpa [W] using nf) ((data.setVar "rowStart" 0).setVar "span" 1) (all 0)
    (fun _ h => by omega) (by simpa [a] using baseRoom)
  let I (k : ℕ) (t : Env) := t.vars "level"=k ∧ t.vars "rounds"=R ∧ t.vars "length"=W ∧
    t.vars "lastPos"=n ∧ t.vars "rowStart"=k*W ∧ t.vars "span"=2^k ∧
    (R+1)*W ≤ (t.arrs bank).length ∧ W ≤ (t.arrs "minScratch").length ∧ Rows t bank val (k+1)
  have pref := z.seq (o.seq start)
  have stable (x : String) (hx : x≠"index") : b.vars x=a.vars x := start.frame_var x (by
    change x∉["index","index"]
    simp [hx])
  have init : I 0 (b.setVar "level" 0) := by
    refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,first.copy rfl⟩
    · simpa [stable "rounds" (by decide),a] using rounds
    · simpa [stable "length" (by decide),a,W] using len
    · simpa [stable "lastPos" (by decide),a] using last
    · simp [stable "rowStart" (by decide),a]
    · simp [stable "span" (by decide),a]
    · change (R+1)*W ≤ (b.arrs bank).length; rwa [array_length pref]
    · change W ≤ (b.arrs "minScratch").length; rwa [array_length pref]
  have item k (lt : k < R) t (inv : I k t) : ∃ v', Lax808846Proofs.Reasoning.Run B (rmqBody bank) t v' (44*W+20) ∧
      v'.vars "level"=k ∧ I (k+1) (v'.setVar "level" (k+1)) := by
    obtain ⟨ix,rs,ln,lim,off,sp,room,tmp,old⟩ := inv
    have df : 2^(k+1) ≤ 2^R := Nat.pow_le_pow_right (by decide) lt
    have db : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    have big : (k+2)*W ≤ (R+1)*W := Nat.mul_le_mul_right W (by omega)
    have f : (k+2)*W < B := big.trans_lt bankFit
    have f' : (k+1)*W < B := (Nat.mul_le_mul_right W (by omega : k+1 ≤ k+2)).trans_lt f
    obtain ⟨c,compute,row⟩ := minimum_row v bank bn k t ln lim off sp nf (by rw [db] at df; omega) f' fit old tmp
    have cOff := (compute.frame_var "rowStart" (by change "rowStart"∉(computeMinRow "x").wvars; decide)).trans off
    have cLen := (compute.frame_var "length" (by change "length"∉(computeMinRow "x").wvars; decide)).trans ln
    have startOK : k*W+W < B := by rwa [←Nat.succ_mul]
    have move := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart")
      (evalB_bin (op := .add) (read_scalar cOff (by omega)) (read_scalar cLen nf) startOK)
    let d := c.setVar "rowStart" (k*W+W)
    have head := compute.seq move
    have newOff : d.vars "rowStart"=(k+1)*W := by simp [d,Nat.succ_mul]
    have kept : d.arrs bank=t.arrs bank := compute.frame_arr bank (by simp [computeMinRow,tabulate,forRange,up,next,Com.warrs,bn])
    obtain ⟨e,save,updated⟩ := copy_row "minScratch" bank (Ne.symm bn) val nf
      (show d.vars "length"=W by simpa [d] using cLen) newOff f (row.setVar ..) (all _) (old.copy kept)
      (big.trans (by change (R+1)*W ≤ (c.arrs bank).length; rw [array_length compute]; exact room))
    have through := head.seq save
    have now := (through.frame_var "span" (by change "span"∉(Com.seq (Com.seq (computeMinRow "x") moveRow) (copyRow "minScratch" "x")).wvars; decide)).trans sp
    have fitDouble : 2^k+2^k < B := by rw [db] at df; omega
    have amount := read_scalar now (show 2^k < B by omega)
    have more := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_bin (op := .add) amount amount fitDouble)
    let v' := e.setVar "span" (2^k+2^k)
    have run : Lax808846Proofs.Reasoning.Run B (rmqBody bank) t v' (44*W+20) :=
      (compute.seq (move.seq (save.seq more))).mono (by change 30*W+6+(4+(14*W+6+4)) ≤ _; omega)
    have frame (x : String) (clean : x∉(rmqBody "x").wvars) := run.frame_var x (show x∉(rmqBody bank).wvars from clean)
    refine ⟨v',run,(frame _ (by decide)).trans ix,by simp,?_,?_,?_,?_,?_,?_,?_,updated.copy rfl⟩
    · simpa using (frame "rounds" (by decide)).trans rs
    · simpa using (frame "length" (by decide)).trans ln
    · simpa using (frame "lastPos" (by decide)).trans lim
    · simpa [v'] using (save.frame_var "rowStart" (by change "rowStart"∉(copyRow "tmp" "x").wvars; decide)).trans newOff
    · simp [v',db]
    · change (R+1)*W ≤ (v'.arrs bank).length; rwa [array_length run]
    · change W ≤ (v'.arrs "minScratch").length; rwa [array_length run]
  obtain ⟨t,loop,res⟩ := for_range "level" "rounds" (rmqBody bank) I rf (fun _ _ h => ⟨h.1,h.2.1⟩) item b init
  have result := z.seq (o.seq (start.seq loop))
  refine ⟨t,result.mono ?_,res.2.2.2.2.2.2.2.2⟩
  change 2+(2+(14*W+6+((44*W+20+8)*R+6))) ≤ (44*W+28)*R+14*W+16
  rw [show 44*W+20+8=44*W+28 by omega]
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixIndexMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem tables_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (rounds : s.vars "rounds"=w.length.log2+1) (nf : w.length+1 < B) (rf : w.length.log2+1 < B)
    (capacity : (w.length.log2+1+1)*(w.length+1) < B) (span : w.length+2^(w.length.log2+1) < B)
    (heights : Window s "heights" w.length (fun i => heightAt w i.val)) (sentinel : w.length < (s.arrs "heights").length)
    (numbers : Window s "numbered" (w.length+1) (fun i => (suffixRank w i).val))
    (starts : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val))
    (room : ∀ x, x∈["rankMin","heightMin"] → (w.length.log2+1+1)*(w.length+1) ≤ (s.arrs x).length)
    (temp : w.length+1 ≤ (s.arrs "minScratch").length) :
    let R := w.length.log2+1
    ∃ t, Lax808846Proofs.Reasoning.Run B suffixMinima s t ((88*(w.length+1)+56)*R+28*(w.length+1)+45) ∧
      SuffixTables t w nativeNames ∧ t.vars "length"=w.length ∧ t.vars "stride"=w.length+1 := by
  intro R
  let W := w.length+1
  obtain ⟨a,prep,size,last,stride,values⟩ := rmq_input w s len nf heights sentinel
  have depth := (prep.frame_var "rounds" (by decide)).trans rounds
  have high (i : Fin w.length) : heightAt w i.val < B := by
    have lim := ((heights_ok w i.val (heightAt w i.val)).mp (le_refl _)).1; omega
  obtain ⟨b,mkHeight,hTable⟩ := rmq_native (fun i : Fin w.length => heightAt w i.val) "heights" "heightMin"
    (by decide) (by decide) a size last depth values high nf rf capacity span
    (by rw [array_length prep]; exact room _ (by simp)) (by rw [array_length prep]; exact temp)
  have prepTwo := prep.seq mkHeight
  have kept := (numbers.map (rank_as_array w)).copy (prepTwo.frame_arr "numbered" (by decide))
  have row := kept.map (rank_as_padded w)
  obtain ⟨c,mkRank,rTable⟩ := rmq_native (fun i : Fin w.length => rankOfStart w i.val) "numbered" "rankMin"
    (by decide) (by decide) b ((mkHeight.frame_var "length" (by decide)).trans size)
    ((mkHeight.frame_var "lastPos" (by decide)).trans last) ((mkHeight.frame_var "rounds" (by decide)).trans depth)
    row (fun i => (rank_fits w i.val).trans_lt (by omega)) nf rf capacity span
    (by rw [array_length prepTwo]; exact room _ (by simp)) (by rw [array_length prepTwo]; exact temp)
  have built := prepTwo.seq mkRank
  have endVal := (mkRank.frame_var "lastPos" (by decide)).trans ((mkHeight.frame_var "lastPos" (by decide)).trans last)
  have restore := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar endVal (show w.length < B by omega))
  let t := c.setVar "length" w.length
  have prefixRun := prep.seq (mkHeight.seq (mkRank.seq restore))
  refine ⟨t,prefixRun.mono ?_,⟨?_,?_,?_,?_⟩,by simp [t],?_⟩
  · change 11+((44*W+28)*R+14*W+16+((44*W+28)*R+14*W+16+2)) ≤ (88*W+56)*R+28*W+45
    ring_nf; omega
  · exact (kept.copy (mkRank.frame_arr "numbered" (by decide))).setVar ..
  · exact ((starts.map (order_as_array w)).copy (built.frame_arr "starts" (by decide))).setVar ..
  · intro k hk i; exact (hTable.copy (mkRank.frame_arr "heightMin" (by decide))) k (by omega) i
  · intro k hk i; exact rTable k (by omega) i
  · have sc := (mkRank.frame_var "stride" (by decide)).trans ((mkHeight.frame_var "stride" (by decide)).trans stride)
    simpa [t] using sc
/-- Given the letter array and shared word-index tables, build all suffix
data in O((q+n+1)(1+log n)) bounded machine steps. -/
theorem build_suffix_index {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (nf : w.length+1 < B) (uf : radixBase w < B) (uf2 : radixBase w*radixBase w < B)
    (rf : w.length.log2+1 < B) (bank : (w.length.log2+1+1)*(w.length+1) < B)
    (jump : w.length+2^(w.length.log2+1) < B)
    (chars : Window s "letters" w.length (fun i => w[i.val].val)) (logs : Window s "logs" (w.length+1) (fun i => i.val.log2))
    (power : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (space : Space s w.length (radixBase w) (w.length.log2+1+1))
    (startSpace : w.length+1 ≤ (s.arrs "starts").length) (heightSpace : w.length < (s.arrs "heights").length)
    (minSpace : ∀ x, x∈["rankMin","heightMin"] → (w.length.log2+1+1)*(w.length+1) ≤ (s.arrs x).length)
    (scratch : w.length+1 ≤ (s.arrs "minScratch").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (buildSuffixIndex q) s t
      (700*(q+w.length+2)*(w.length.log2+2)) ∧ SuffixTables t w nativeNames ∧ QuerySpace B w.length t := by
  let n := w.length
  let R := n.log2+1
  have histBound := (Nat.mul_le_mul_left (R+1) (Nat.le_succ n)).trans_lt bank
  obtain ⟨a,build,ranks,order,heights,ln,rounds⟩ := suffix_native w s len nf uf uf2 rf histBound jump chars
    (logs.get ⟨w.length,by omega⟩) power space startSpace heightSpace.le
  obtain ⟨t,rmq,out,finish,stride⟩ := tables_native w a ln rounds nf rf bank jump heights
    (by rw [array_length build]; exact heightSpace) ranks order
    (fun x hx => by rw [array_length build]; exact minSpace x hx) (by rw [array_length build]; exact scratch)
  have run := build.seq rmq
  have bound : R*(n+1) < B := (Nat.mul_le_mul_right (n+1) (Nat.le_succ R)).trans_lt bank
  refine ⟨t,run.mono ?_,out,finish,stride,?_,?_,nf,rf,bound⟩
  · change (213*n+58*(q+n+1)+129)*R+(55*R+67)*n+66+((88*(n+1)+56)*R+28*(n+1)+45) ≤ 700*(q+n+2)*(R+1)
    ring_nf; omega
  · exact logs.copy (run.frame_arr "logs" (by change "logs"∉(Com.seq (suffixCode 0) suffixMinima).warrs; decide))
  · exact power.copy (run.frame_arr "powers" (by change "powers"∉(Com.seq (suffixCode 0) suffixMinima).warrs; decide))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridEnumerationMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
theorem record_count {X : Type} {w : List X} (D : PowerIndex w) : (records D).length ≤ 4*(w.length+1)*(w.length.log2+1) := by
  have less (xs : List PowerRecord) (all : ∀ r∈xs, 1 ≤ r.exponent) : xs.length ≤ (xs.map PowerRecord.exponent).sum := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      have h := all r (by simp)
      have tail := ih (fun u mem => all u (by simp [mem]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  exact (less _ (fun r hit => (by decide : 1 ≤ 2).trans (record_inside ((all_records D r).mp hit)).1)).trans (record_exponents D)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordedDisjunction
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
theorem fin_any_list {A : Type} (xs : List A) (f : A → Bool) :
    (List.finRange xs.length).any (fun i => f xs[i.val])=xs.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,h⟩; exact ⟨xs[i.val],List.getElem_mem i.isLt,h⟩
  · rintro ⟨a,mem,ha⟩; obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
    exact ⟨⟨i,hi⟩,by simpa [eq] using ha⟩
def exponentAt (xs : List PowerRecord) (i : ℕ) := (xs[i]?.map PowerRecord.exponent).getD 0
theorem sum_exponents_at (xs : List PowerRecord) :
    (∑ i ∈ Finset.range xs.length,exponentAt xs i)=(xs.map PowerRecord.exponent).sum := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    simp only [List.length_cons,Finset.sum_range_succ',List.map_cons,List.sum_cons]
    change (∑ i ∈ Finset.range xs.length,exponentAt xs i)+r.exponent=_
    rw [ih,Nat.add_comm]
theorem test_budget {A : Type} {w : List A} (D : PowerIndex w) (sx sy sz n k : ℕ) :
    ((∑ i ∈ Finset.range (records D).length,(20+evaluateTime sx sy sz n k (exponentAt (records D) i)+12))+6)≤
      testTime sx sy sz n k w.length := by
  let xs := records D
  let fixed := 32+evaluateTime sx sy sz n k 0
  let rate := 23*n+22*(n*k)+26
  have per (i : ℕ) : 20+evaluateTime sx sy sz n k (exponentAt xs i)+12=fixed+rate*exponentAt xs i := by
    unfold fixed rate evaluateTime; ring
  have calcSum : (∑ i ∈ Finset.range xs.length,(20+evaluateTime sx sy sz n k (exponentAt xs i)+12))=
      fixed*xs.length+rate*(xs.map PowerRecord.exponent).sum := by
    simp only [per,Finset.sum_add_distrib,←Finset.mul_sum,sum_exponents_at,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    change xs.length*fixed+_=fixed*xs.length+_
    rw [Nat.mul_comm xs.length fixed]
  have count : xs.length ≤ recordLimit w.length := record_count D
  have exps : (xs.map PowerRecord.exponent).sum ≤ recordLimit w.length := record_exponents D
  change _+6 ≤ (fixed+rate)*recordLimit w.length+6
  change (∑ i ∈ Finset.range xs.length,(20+evaluateTime sx sy sz n k (exponentAt xs i)+12))+6 ≤ _
  rw [calcSum,Nat.add_mul fixed rate (recordLimit w.length)]; exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ count) (Nat.mul_le_mul_left _ exps)) _
theorem recorded_native {B q C d : ℕ} (x y z : Reg q) (w : Word q) (D : PowerIndex w) (s : Env)
    (ctx : MatchContext C d x y z w s) (lim : MatchLimits B C d x y z w.length) (buf : RecordBuffer s (records D))
    (positive : 0 < d) (countFits : recordLimit w.length < B) (start : Bool) (decision : s.vars "decision"=start.toNat) :
    let N := stateCount x y z d
    let K := candidateCount x y z
    let sx := (positions x).length
    let sy := (positions y).length
    let sz := (positions z).length
    let f := fun r => runRecord x y z d w r (directIndex x w) (directIndex y w) (directIndex z w)
    ∃ t, Lax808846Proofs.Reasoning.Run B testRecords s t (testTime sx sy sz N K w.length) ∧
      t.vars "decision"=(start || (records D).any f).toNat := by
  intro N K sx sy sz f
  let xs := records D
  let P := fun t : Env => MatchContext C d x y z w t ∧ RecordBuffer t xs
  have small : xs.length < B := (record_count D).trans_lt countFits
  have two := lim.net.two
  have word := lim.first.wide
  obtain ⟨t,go,_,val⟩ := weighted_disjunction "recordIndex" "numRecords" "decision" "accepted" recordBody P s start
    (fun i : Fin xs.length => f xs[i.val]) (fun i => 20+evaluateTime sx sy sz N K (exponentAt xs i)) small (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨ctx,buf⟩ buf.count decision
    (fun u p name cases num => by
      rcases cases with rfl|rfl <;> exact ⟨p.1.set _ _ (by decide),p.2.frame (by simp) (fun _ _ => rfl)⟩)
    (fun i u props idx => by
      let r := xs[i.val]
      have get : xs[i.val]?=some r := List.getElem?_eq_getElem i.isLt
      have actual : exponentAt xs i.val=r.exponent := by simp [exponentAt,r]
      have valid := generated_location D (show r∈records D from List.getElem_mem i.isLt)
      obtain ⟨a,loadAt,pos⟩ := location_native u r valid (by omega : w.length < B) (props.2.cell _ _ get) idx (i.isLt.trans small)
      have ready := props.1.frame loadAt (by decide)
      obtain ⟨z,run,out⟩ := evaluate_record_native x y z w r a ready lim pos valid positive
      have both := loadAt.seq run
      rw [actual]
      exact ⟨z,both,⟨props.1.frame both (by decide),props.2.frame (both.frame_var _ (by decide))
        (preserve_arrays both (regs := []) (banks := recordBanks) (by decide))⟩,out⟩)
  exact ⟨t,go.mono (test_budget D sx sy sz N K),by simpa only [fin_any_list] using val⟩
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.AdjacentCopyMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem adjacent_native {B cap : ℕ} (A E D : Reg q) (w : Word q) (s : Env) (ctx : MatchContext cap 1 A E D w s)
    (limits : MatchLimits B cap 1 A E D w.length) (power : RecordBuffer s (records (suffixPowerIndex w))) (rf : recordLimit w.length < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B adjacentCode s t (adjacentTime A E D w.length) ∧ t.vars "decision"=(adjacentBit A E D w).toNat := by
  obtain ⟨v,empty,flag⟩ := empty_native A E D w s ctx limits
  have ready := ctx.frame empty (by decide)
  have ps := power.frame (empty.frame_var _ (by decide)) (preserve_arrays empty (regs := []) (banks := recordBanks) (by decide))
  obtain ⟨t,search,out⟩ := recorded_native A E D w (suffixPowerIndex w) v ready limits ps (by decide) rf _ flag
  exact ⟨t,empty.seq search,out⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.BoundaryHistories
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {α σ : Type}
/-- The states at the starts of the letters, in text order. -/
def starts (δ : α → σ → σ) : List α → σ → List σ
  | [],_ => []
  | c::w,z => δ c (back δ w z)::starts δ w z
def history (δ : α → σ → σ) (w : List α) (z : σ) := starts δ w z++[z]
@[simp] theorem starts_length (δ : α → σ → σ) (w : List α) (z : σ) : (starts δ w z).length=w.length := by
  induction w <;> simp [starts, *]
@[simp] theorem history_length (δ : α → σ → σ) (w : List α) (z : σ) : (history δ w z).length=w.length+1 := by
  simp [history]
@[simp] theorem back_append (δ : α → σ → σ) (u v : List α) (z : σ) : back δ (u++v) z=back δ u (back δ v z) := by
  induction u <;> simp [back, *]
theorem starts_append (δ : α → σ → σ) (u v : List α) (z : σ) :
    starts δ (u++v) z=starts δ u (back δ v z)++starts δ v z := by
  induction u <;> simp [starts, *]
theorem history_append (δ : α → σ → σ) (u v : List α) (z : σ) :
    history δ (u++v) z=starts δ u (back δ v z)++history δ v z := by
  simp [history,starts_append,List.append_assoc]
theorem history_snoc (δ : α → σ → σ) (u : List α) (a : α) (z : σ) :
    history δ (u++[a]) z=history δ u (δ a z)++[z] := by
  simp [history,starts_append,back,starts,List.append_assoc]
theorem history_inj (δ : α → σ → σ) (u : List α) {z y : σ} : history δ u z=history δ u y ↔ z=y := by
  constructor
  · intro eq
    simpa [history] using congrArg List.getLast? eq
  · rintro rfl; rfl
theorem history_head (δ : α → σ → σ) (u : List α) (z : σ) : (history δ u z).head?=some (back δ u z) := by
  cases u <;> simp [history,back,starts]
theorem equal_length_append_lt {β : Type} [LinearOrder β] (a b c d : List β) (len : a.length=b.length) :
    a++c < b++d ↔ a < b ∨ (a=b ∧ c < d) := by
  rw [lex_cut _ _ a.length]
  have rightTake : (b++d).take a.length=b := by rw [len,List.take_left]
  have rightDrop : (b++d).drop a.length=d := by rw [len,List.drop_left]
  rw [List.take_left,List.drop_left,rightTake,rightDrop]
theorem common_left_lt {β : Type} [LinearOrder β] (a b c : List β) : a++b < a++c ↔ b < c := by
  rw [equal_length_append_lt _ _ _ _ rfl]; simp
variable {m : ℕ}
def priority (δ : α → Fin m → Fin m) (w : List α) := ordinal (history δ w)
theorem priority_lt (δ : α → Fin m → Fin m) (w : List α) (u v : Fin m) :
    priority δ w u < priority δ w v ↔ history δ w u < history δ w v := ordinal_lt _ _ _
theorem priority_inj (δ : α → Fin m → Fin m) (w : List α) : Function.Injective (priority δ w) := by
  intro u v same
  apply (history_inj δ w).mp
  rcases lt_trichotomy (history δ w u) (history δ w v) with l|e|r
  · exact (ne_of_lt ((priority_lt ..).mpr l) same).elim
  · exact e
  · exact (ne_of_lt ((priority_lt ..).mpr r) same.symm).elim
theorem priority_step (δ : α → Fin m → Fin m) (w : List α) (a : α) (z : Fin m) :
    priority δ (w++[a]) z=ordinal (fun x : Fin m => priority δ w (δ a x)*m+x.val) z := by
  unfold priority ordinal
  congr 2
  apply Finset.ext
  intro x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,history_snoc]
  rw [equal_length_append_lt _ _ _ _ (by simp),packed_lt _ _ _ _ _ x.isLt z.isLt]
  have cmp := priority_lt δ w (δ a x) (δ a z)
  have eq : priority δ w (δ a x)=priority δ w (δ a z) ↔ δ a x=δ a z := (priority_inj δ w).eq_iff
  change _ ↔ priority δ w (δ a x) < priority δ w (δ a z) ∨
    (priority δ w (δ a x)=priority δ w (δ a z) ∧ x.val < z.val)
  rw [cmp,eq,history_inj]
  simp [List.cons_lt_cons_iff]
/-- Ranks for entire prefixes also compare histories on an arbitrary common block:
when the two initial states coincide, the discarded prefix is identical. -/
theorem block_order (δ : α → Fin m → Fin m) (u h : List α) (x y : Fin m) :
    history δ h x < history δ h y ↔
      back δ h x < back δ h y ∨ (back δ h x=back δ h y ∧ priority δ (u++h) x < priority δ (u++h) y) := by
  by_cases same : back δ h x=back δ h y
  · rw [priority_lt,history_append,history_append,same,common_left_lt]
    simp [same]
  · have split (z : Fin m) : ∃ t,history δ h z=back δ h z::t := by
      have hd := history_head δ h z
      cases eq : history δ h z with
      | nil => rw [eq] at hd; contradiction
      | cons a t => rw [eq] at hd; exact ⟨t,by simp_all⟩
    obtain ⟨a,first⟩ := split x
    obtain ⟨b,second⟩ := split y
    rw [first,second,List.cons_lt_cons_iff]
    simp [same]
end BackreferenceMatching.SubstringIndex.BoundaryHistory
end

-- BackreferenceMatching.DecoratedSuffixes
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {m q : ℕ}
@[simp] theorem weave_length (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) :
    (weave δ w z).length=2*w.length+1 := by
  induction w <;> simp [weave, *] <;> omega
theorem weave_head (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) :
    (weave δ w z).head?=some (back δ w z).val := by cases w <;> rfl
theorem weave_inj (δ : Fin q → Fin m → Fin m) (w : Word q) (x y : Fin m) :
    weave δ w x=weave δ w y ↔ x=y := by
  induction w with
  | nil => simp [weave,Fin.ext_iff]
  | cons c w ih =>
    simp only [weave,List.cons.injEq,true_and,ih]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨rfl,rfl⟩
theorem weave_append (δ : Fin q → Fin m → Fin m) (h u : Word q) (z : Fin m) :
    weave δ (h++u) z=weave δ h (back δ u z)++(weave δ u z).tail := by
  induction h with
  | nil => cases u <;> rfl
  | cons a h ih => simp [weave,back_append,ih]
theorem weave_order (δ : Fin q → Fin m → Fin m) (w : Word q) (x y : Fin m) :
    weave δ w x < weave δ w y ↔ history δ w x < history δ w y := by
  induction w with
  | nil => simp [weave,history,starts,List.cons_lt_cons_iff]
  | cons a w ih =>
    change (δ a (back δ w x)).val::(m+a.val)::weave δ w x < (δ a (back δ w y)).val::(m+a.val)::weave δ w y ↔
      δ a (back δ w x)::history δ w x < δ a (back δ w y)::history δ w y
    simp [List.cons_lt_cons_iff,ih,Fin.ext_iff]
/-- Code zero is the end marker. -/
def nextCode : Word q → ℕ
  | [] => 0
  | a::_ => a.val+1
theorem after_weave_lt (δ : Fin q → Fin m → Fin m) (a b : Word q) (x y : Fin m)
    (split : a=[] ∨ b=[] ∨ a.head?≠b.head?) :
    (weave δ a x).tail < (weave δ b y).tail ↔ nextCode a < nextCode b := by
  cases a with
  | nil => cases b <;> simp [weave,nextCode]
  | cons u a =>
    cases b with
    | nil => simp [weave,nextCode]
    | cons v b =>
      have ne : u.val≠v.val := by simpa [Fin.ext_iff] using split
      simp [weave,nextCode,List.cons_lt_cons_iff,ne]
/-- A comparison uses one undecorated LCE, two backward transitions on
the common block, and its precomputed prefix-priority row. -/
theorem virtual_suffix_order (δ : Fin q → Fin m → Fin m) (pref h a b : Word q) (x y : Fin m)
    (split : a=[] ∨ b=[] ∨ a.head?≠b.head?) :
    let u := back δ a x
    let v := back δ b y
    weave δ (h++a) x < weave δ (h++b) y ↔
      back δ h u < back δ h v ∨
      (back δ h u=back δ h v ∧ priority δ (pref++h) u < priority δ (pref++h) v) ∨
      (u=v ∧ nextCode a < nextCode b) := by
  intro u v
  rw [weave_append,weave_append,equal_length_append_lt _ _ _ _ (by simp),weave_order,block_order δ pref,weave_inj,after_weave_lt _ _ _ _ _ split]
  tauto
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
theorem after_boundary (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) {j : ℕ} (jf : j < w.length) :
    ∃ a : Fin q,((decorate δ w z).drop (2*j+1)).head?=some (letter a) := by
  have rem : w.drop j≠[] := by intro h; have e := congrArg List.length h; simp only [List.length_drop,List.length_nil] at e; omega
  obtain ⟨a,l,eq⟩ := List.exists_cons_of_ne_nil rem
  refine ⟨a,?_⟩
  rw [←List.drop_drop,drop_boundary δ w z jf.le,eq]
  rfl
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
theorem probe_iff (ok : ℕ → Bool) (n : ℕ) (closed : ∀ i j,i ≤ j → j < n → ok j=true → ok i=true) (t : ℕ) :
    (t=0 ∨ (t ≤ n ∧ ok (t-1)=true)) ↔ t ≤ boundary ok n := by
  have cap := boundary_le ok n
  cases t with
  | zero => simp
  | succ t =>
    by_cases live : t < n
    · have eq := initial_segment ok n closed t live
      simpa [show t+1 ≤ n from live] using eq.symm
    · have stop : ¬t+1 ≤ n := by omega
      simp [stop]; omega
variable {α : Type} [LinearOrder α]
theorem take_mono (k : ℕ) {a b : List α} (le : a ≤ b) : a.take k ≤ b.take k := by
  rcases le.lt_or_eq with comp|rfl
  · rcases (lex_cut a b k).mp comp with lt|⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  · rfl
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
@[simp] theorem rearrange_length (p : ℕ) (w : List ℕ) : (rearrange p w).length=w.length := by
  simpa [rearrange] using lengths p w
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
end BackreferenceMatching.SubstringIndex.Wavelet
end

-- BackreferenceMatching.WaveletCursor
section
namespace BackreferenceMatching.SubstringIndex.Wavelet
def rowAt (H : ℕ) (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | k+1 => rearrange (2^(H-(k+1))) (rowAt H w k)
@[simp] theorem row_length (H : ℕ) (w : List ℕ) (k : ℕ) : (rowAt H w k).length=w.length := by
  induction k <;> simp [rowAt, *]
def column (H : ℕ) (w : List ℕ) (k j : ℕ) := zeros (2^(H-(k+1))) (rowAt H w k) j
theorem column_bound (H : ℕ) (w : List ℕ) (k i : ℕ) : column H w k i ≤ min i w.length := by
  simpa [column,zeros,low] using List.length_filter_le (fun x : ℕ => decide (x < 2^(H-(k+1)))) ((rowAt H w k).take i)
theorem count_parts (p : ℕ) (w : List ℕ) {a b : ℕ} (order : a ≤ b) (fit : b ≤ w.length) :
    zeros p w a ≤ zeros p w b ∧ zeros p w b ≤ (low p w).length ∧
      a-zeros p w a ≤ b-zeros p w b ∧ (low p w).length+(b-zeros p w b) ≤ w.length := by
  let u := w.take a
  let t := (w.drop a).take (b-a)
  let v := w.drop b
  have split : u++t++v=w := by
    have e : (w.drop a).drop (b-a)=v := by simp [v,List.drop_drop,show b-a+a=b by omega,show a+(b-a)=b by omega]
    dsimp only [u,t]; rw [List.append_assoc,←e,List.take_append_drop,List.take_append_drop]
  have lu : u.length=a := by simp [u,Nat.min_eq_left (order.trans fit)]
  have lt : t.length=b-a := by simp [t,Nat.min_eq_left (show b-a ≤ w.length-a by omega)]
  have za : zeros p w a=(low p u).length := rfl
  have zb : zeros p w b=(low p u).length+(low p t).length := by
    unfold zeros
    have ends : (u++t).length=b := by rw [List.length_append,lu,lt]; omega
    rw [←split,List.take_left' ends,low_append,List.length_append]
  have total : (low p w).length=(low p u).length+(low p t).length+(low p v).length := by rw [←split]; simp [Nat.add_assoc]
  have size : w.length=u.length+t.length+v.length := by rw [←split,List.length_append,List.length_append]
  have h₁ := lengths p u
  have h₂ := lengths p t
  have h₃ := lengths p v
  rw [za,zb,total]
  omega
structure Cursor where
  lo : ℕ
  hi : ℕ
  key : ℕ
  count : ℕ
def move (p za zb total : ℕ) (c : Cursor) : Cursor :=
  if c.key < p then ⟨za,zb,c.key,c.count⟩
  else ⟨total+(c.lo-za),total+(c.hi-zb),c.key-p,c.count+(zb-za)⟩
def nextCursor (H : ℕ) (w : List ℕ) (k : ℕ) (c : Cursor) := move (2^(H-(k+1)))
  (column H w k c.lo) (column H w k c.hi) (column H w k w.length) c
def answer (H : ℕ) (w : List ℕ) (k : ℕ) (c : Cursor) :=
  c.count+below (H-k) (rowAt H w k) c.lo c.hi c.key
theorem row_end (H : ℕ) (w : List ℕ) (k : ℕ) : column H w k w.length=(low (2^(H-(k+1))) (rowAt H w k)).length := by
  unfold column zeros
  rw [←row_length H w k,List.take_length]
theorem move_correct (H : ℕ) (w : List ℕ) (k : ℕ) (c : Cursor) (live : k < H) :
    answer H w (k+1) (nextCursor H w k c)=answer H w k c := by
  have step : H-k=(H-(k+1))+1 := by omega
  unfold answer nextCursor
  rw [row_end]
  simp only [step,below,rowAt]
  by_cases cut : c.key < 2^(H-(k+1)) <;> simp [move,cut,column,Nat.add_assoc,step]
theorem move_fits (H : ℕ) (w : List ℕ) (k : ℕ) (c : Cursor) (order : c.lo ≤ c.hi) (fits : c.hi ≤ w.length) :
    let d := nextCursor H w k c
    d.lo ≤ d.hi ∧ d.hi ≤ w.length ∧ d.key ≤ c.key ∧ d.count ≤ c.count+w.length := by
  intro d
  let p := 2^(H-(k+1))
  have bounds := count_parts p (rowAt H w k) order (by simpa using fits)
  have za := column_bound H w k c.lo
  have zb := column_bound H w k c.hi
  have zt := column_bound H w k w.length
  change column H w k c.lo ≤ column H w k c.hi ∧ column H w k c.hi ≤ (low p (rowAt H w k)).length ∧
    c.lo-column H w k c.lo ≤ c.hi-column H w k c.hi ∧
    (low p (rowAt H w k)).length+(c.hi-column H w k c.hi) ≤ (rowAt H w k).length at bounds
  rw [row_length,←row_end] at bounds
  have keyBound := Nat.sub_le c.key (2^(H-(k+1)))
  have lowerBound : 0 < 2^(H-(k+1)) := by positivity
  simp only [Nat.min_self] at zt
  unfold d nextCursor
  by_cases cut : c.key < p
  · simp only [move,show c.key < 2^(H-(k+1)) from cut,if_true]; omega
  · simp only [move,show ¬c.key < 2^(H-(k+1)) from cut,if_false]; omega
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
end BackreferenceMatching.SubstringIndex.Wavelet
end

-- BackreferenceMatching.WeightedGroups
section
namespace BackreferenceMatching.SubstringIndex
theorem mass_zero (key size : ℕ → ℕ) (color : ℕ) : groupMass key size 0 color=0 := by simp [groupMass]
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
theorem child_inside (δ : α → ℕ → ℕ) {m v : ℕ} (terminal : ℕ) (a : α) (w : List α) (pos : ℕ → ℕ) (vFit : v < m)
    {j : ℕ} (member : band (descend δ m terminal a w pos) (weight δ m terminal w) v j) :
    band pos (weight δ m terminal (a::w)) (δ a v) j := by
  have upto := mass_mono (δ a) (weight δ m terminal w) (δ a v) (show v+1 ≤ m from vFit)
  rw [mass_succ,if_pos rfl] at upto
  unfold band descend at member
  unfold band weight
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
theorem width_bound (δ : α → ℕ → ℕ) (m f : ℕ) (w : List α) (x c : ℕ) (cf : c < m) (ff : f < m)
    (maps : ∀ a v,v < m → δ a v < m) : widths δ m f w x c ≤ w.length+1 := by
  have lim := weight_total δ m f (w.drop x) ff maps
  have one := Finset.single_le_sum (fun (v : ℕ) (_ : v∈Finset.range m) => Nat.zero_le (weight δ m f (w.drop x) v)) (Finset.mem_range.mpr cf)
  change weight δ m f (w.drop x) c ≤ _
  rw [lim,List.length_drop] at one
  omega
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
end BackreferenceMatching.Automata.ResidualMask
end

-- BackreferenceMatching.RegexRectangles
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries
open BoundaryHistory Automata.ResidualMask
variable {q : ℕ}
theorem nat_step_small (r : Reg q) (a : Fin q) (v : ℕ) : natStep r a v < maskCount r :=
  (preimage (Automata.BitMatrix.letterBits r a) v).isLt
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.BranchShortMatcher
section
namespace BackreferenceMatching.SubstringIndex
open Repetition
variable {q : ℕ}
theorem entire_suffix {α : Type} (w : List α) (i : ℕ) : slice w i w.length=w.drop i := by
  unfold slice
  apply List.take_of_length_le
  simp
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
theorem positive (T : SplitTree I) : 0 < T.weight := by
  induction T with
  | leaf => exact Nat.zero_lt_succ ..
  | node d a b ia ib => change 0 < (a.entries++b.entries).length; rw [List.length_append]; exact add_pos ia ib
def lighter (a b : SplitTree I) := if a.weight ≤ b.weight then a else b
theorem light_size (a b : SplitTree I) : (lighter a b).weight=min a.weight b.weight := by
  by_cases h : a.weight ≤ b.weight
  · simp [lighter,h,Nat.min_eq_left h]
  · simp [lighter,h,Nat.min_eq_right (by omega : b.weight ≤ a.weight)]
/-- One query for each suffix belonging to the smaller side of a split. -/
def queries : SplitTree I → List (ℕ × I)
  | .leaf _ => []
  | .node d a b => (lighter a b).entries.map (d,·)++a.queries++b.queries
private theorem small_log {a b : ℕ} (pos : 0 < a) (low : a ≤ b) : a.log2+1 ≤ (a+b).log2 := by
  have l := Nat.log2_self_le pos.ne'
  have p : 2^(a.log2+1) ≤ a+b := by rw [pow_succ]; omega
  exact (Nat.le_log2 (by omega : a+b≠0)).mpr p
/-- The total number of generated queries, irrespective of tree height. -/
theorem total_queries (T : SplitTree I) : T.queries.length ≤ T.weight*T.weight.log2 := by
  induction T with
  | leaf i => simp [queries]
  | node d a b il ir =>
    have wl : (.node d a b : SplitTree I).weight=a.weight+b.weight := by simp [weight,entries]
    have mono (x y : ℕ) (hx : 0 < x) (h : x ≤ y) : x.log2 ≤ y.log2 :=
      (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le hx.ne').trans h)
    have ml := mono _ _ a.positive (show a.weight ≤ a.weight+b.weight by omega)
    have mr := mono _ _ b.positive (show b.weight ≤ a.weight+b.weight by omega)
    change ((lighter a b).entries.map (d,·)++a.queries++b.queries).length ≤ _
    simp only [List.length_append,List.length_map]
    change (lighter a b).weight+a.queries.length+b.queries.length ≤ _
    unfold lighter
    rw [wl]
    by_cases low : a.weight ≤ b.weight
    · rw [if_pos low]
      have inc := small_log a.positive low
      nlinarith [Nat.mul_le_mul_left a.weight inc,Nat.mul_le_mul_left b.weight mr]
    · rw [if_neg low]
      have inc := small_log b.positive (le_of_not_ge low)
      rw [Nat.add_comm b.weight a.weight] at inc
      nlinarith [Nat.mul_le_mul_left a.weight ml,Nat.mul_le_mul_left b.weight inc]
/-- A pair is separated at one node. Either orientation of that node's
query may therefore be used when looking for the other occurrence. -/
inductive Cross (i j : I) (d : ℕ) : SplitTree I → Prop
  | here {a b : SplitTree I} (h : (i∈a.entries ∧ j∈b.entries) ∨ (j∈a.entries ∧ i∈b.entries)) :
      Cross i j d (.node d a b)
  | left {a b : SplitTree I} (e : ℕ) (h : Cross i j d a) : Cross i j d (.node e a b)
  | right {a b : SplitTree I} (e : ℕ) (h : Cross i j d b) : Cross i j d (.node e a b)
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
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianQueryCount
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
theorem split_ranges {a b k : ℕ} (lo : a ≤ k) (hi : k < b) :
    List.range' a (b-a)=List.range' a (k-a)++(k::List.range' (k+1) (b-(k+1))) := by
  have step : k::List.range' (k+1) (b-(k+1))=List.range' k (b-k) := by
    rw [show b-k=(b-(k+1))+1 by omega,List.range'_succ]
  rw [step]
  have eq := List.range'_append_1 (s := a) (m := k-a) (n := b-k)
  rw [show a+(k-a)=k by omega,show (k-a)+(b-k)=b-a by omega] at eq
  exact eq.symm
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
def lightsIn (v : ℕ → ℕ) (n a b : ℕ) := ((List.range' a (b-a)).map (lightCount v n)).sum
theorem query_total_eq (v : ℕ → ℕ) {n a b : ℕ} (ab : a ≤ b) (fit : b ≤ n) (parent : Bordered (heightKey v n) n a b) :
    lightsIn v n a b=(cartesianTree v n a b ab fit).tree.queries.length := by
  by_cases eq : a=b
  · subst b; rw [cart_leaf]; simp [lightsIn,SplitTree.queries]
  · have lt : a < b := by omega
    let k := leastPosition v n a b
    have after := least_position v lt fit
    have lo : a ≤ k := after.1
    have hi : k < b := after.2.1
    obtain ⟨left,right⟩ := split_bordered v lt fit parent
    let A := cartesianTree v n a k lo (hi.le.trans fit)
    let B := cartesianTree v n (k+1) b hi fit
    have subA : lightsIn v n a k=A.tree.queries.length := query_total_eq _ lo (by omega) left
    have subB : lightsIn v n (k+1) b=B.tree.queries.length := query_total_eq _ hi fit right
    have geo := split_geometry v lt fit parent
    have lf : leftReach v n k ≤ k := (reaches v (show k < n by omega)).1
    have ga : k-leftReach v n k=a := geo.1
    have gb : k+1+rightReach v n k=b := geo.2
    have mid : (SplitTree.lighter A.tree B.tree).entries.length=lightCount v n k := by
      change (SplitTree.lighter A.tree B.tree).weight=_
      rw [SplitTree.light_size,A.size,B.size]
      unfold lightCount
      congr 1 <;> omega
    have partition : lightsIn v n a b=lightsIn v n a k+lightCount v n k+lightsIn v n (k+1) b := by
      unfold lightsIn
      rw [split_ranges lo hi]
      simp [Nat.add_assoc]
    rw [partition,subA,subB,cart_fork v lt fit]
    change _=(List.map (v k,·) (SplitTree.lighter A.tree B.tree).entries++A.tree.queries++B.tree.queries).length
    simp only [List.length_append,List.length_map,mid]
    omega
termination_by b-a
decreasing_by all_goals omega
theorem all_cuts_budget (v : ℕ → ℕ) (n : ℕ) :
    lightsIn v n 0 n ≤ (n+1)*(n+1).log2 := by
  let T := cartesianTree v n 0 n (by omega) (le_refl _)
  rw [query_total_eq v (Nat.zero_le _) (le_refl _) (root_bordered _ _)]
  have sz : T.tree.weight=n+1 := by simpa [T] using T.size
  simpa only [←sz] using T.tree.total_queries
end
end BackreferenceMatching.SubstringIndex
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
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.JobPacketAccess
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Functional
variable {q : ℕ}
def jobHeader (j : BranchJob q) := [j.backwards.toNat,j.adjacent.toNat,(patternWords j.first).length,(patternWords j.copy).length,
  (patternWords j.last).length,(patternWords j.middle).length]
theorem next_offset (b : ℕ) (j : BranchJob q) : nextOffset b j=b+j.words.length := by
  simp [nextOffset,middleOffset,lastOffset,copyOffset,firstOffset,BranchJob.words,packetWords] <;> omega
structure JobAt (s : Env) (base : ℕ) (j : BranchJob q) : Prop where
  head : ∀ i a,(jobHeader j)[i]?=some a → (s.arrs "returnWords")[base+i]?=some a
  first : PatternAt s (firstOffset base) j.first
  copy : PatternAt s (copyOffset base j) j.copy
  last : PatternAt s (lastOffset base j) j.last
  middle : PatternAt s (middleOffset base j) j.middle
theorem JobAt.copyTo {s t : Env} {base : ℕ} {j : BranchJob q} (h : JobAt s base j) (eq : t.arrs "returnWords"=s.arrs "returnWords") :
    JobAt t base j := ⟨fun i a e => by rw [eq];exact h.head i a e,h.first.copy eq,h.copy.copy eq,h.last.copy eq,h.middle.copy eq⟩
theorem job_at {s : Env} {all : List ℕ} (w : Window s "returnWords" all.length (fun i => all[i.val]))
    (pre tail : List ℕ) (j : BranchJob q) (parts : all=pre++j.words++tail) : JobAt s pre.length j := by
  let a := patternWords j.first
  let e := patternWords j.copy
  let d := patternWords j.last
  let c := patternWords j.middle
  let h := jobHeader j
  have eq : all=pre++(h++(a++(e++(d++(c++tail))))) := by simpa [BranchJob.words,packetWords,h,jobHeader,a,e,d,c,List.append_assoc] using parts
  have hl : h.length=6 := rfl
  refine ⟨window_slice w pre h (a++(e++(d++(c++tail)))) (by simpa only [List.append_assoc] using eq),?_,?_,?_,?_⟩
  · have x := pattern_inside w j.first (pre++h) (e++(d++(c++tail))) (by simpa only [List.append_assoc] using eq)
    simpa only [List.length_append,hl,firstOffset] using x
  · have x := pattern_inside w j.copy (pre++h++a) (d++(c++tail)) (by simpa only [List.append_assoc] using eq)
    simpa only [List.length_append,hl,firstOffset,copyOffset,a] using x
  · have x := pattern_inside w j.last (pre++h++a++e) (c++tail) (by simpa only [List.append_assoc] using eq)
    simpa only [List.length_append,hl,firstOffset,copyOffset,lastOffset,a,e] using x
  · have x := pattern_inside w j.middle (pre++h++a++e++d) tail (by simpa only [List.append_assoc] using eq)
    simpa only [List.length_append,hl,firstOffset,copyOffset,lastOffset,middleOffset,a,e,d] using x
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.ScalarAssignments
section
namespace BackreferenceMatching.ArrayRAM.ScalarAssignments
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
abbrev Certificate := String × Term × ℕ
def instructions (cert : List Certificate) : List Assignment := cert.map fun a => (a.1,a.2.1)
def sources : Term → List String
  | .lit _ => []
  | .var name => [name]
  | .get _ index => sources index
  | .bin _ left right => sources left++sources right
theorem other_var {B : ℕ} (e : Term) (s : Env) (name : String) (v : ℕ) (free : name∉sources e) :
    e.evalB B (s.setVar name v)=e.evalB B s := by
  induction e with
  | lit => rfl
  | var x =>
    have ne : x≠name := by intro h;subst x;exact free (by simp [sources])
    simp [Lax808846Proofs.Imp.Expr.evalB,Env.setVar,ne]
  | get bank i ih =>
    change ((i.evalB B (s.setVar name v)).bind fun k => ((s.arrs bank)[k]?).bind (fit B))=_
    rw [ih free];rfl
  | bin op x y left right =>
    have apart : name∉sources x ∧ name∉sources y := by simpa [sources,not_or] using free
    simp only [Lax808846Proofs.Imp.Expr.evalB,left apart.1,right apart.2]
def independent (xs : List Assignment) : Bool := xs.all fun a => xs.all fun b => decide (a.1∉sources b.2)
def Verified {B : ℕ} (s : Env) (cert : List Certificate) : Prop := ∀ a∈cert,a.2.1.evalB B s=some a.2.2
def Assigned (s : Env) (cert : List Certificate) : Prop := ∀ a∈cert,s.vars a.1=a.2.2
theorem written_names (xs : List Assignment) : (command xs).wvars=xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨name,e⟩;simp [command,Com.wvars,ih]
theorem independent_iff (xs : List Certificate) : independent (instructions xs)=true ↔
    ∀ a∈xs,∀ b∈xs,a.1∉sources b.2.1 := by simp [independent,instructions,List.all_eq_true]
/-- Evaluate independent right-hand sides and install their scalar results.
The cost is the sum of the actual expression sizes. -/
theorem batch_native {B : ℕ} (s : Env) (cert : List Certificate) (safe : independent (instructions cert)=true)
    (distinct : (cert.map Prod.fst).Nodup) (reads : Verified (B := B) s cert) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (command (instructions cert)) s t (cost (instructions cert)) ∧ Assigned t cert := by
  induction cert generalizing s with
  | nil => exact ⟨s,Lax808846Proofs.Reasoning.Run.skip,by intro _ h;cases h⟩
  | cons a rest ih =>
    have separated := (independent_iff _).mp safe
    have first := Lax808846Proofs.Reasoning.Run.assign (x := a.1) (reads a (List.mem_cons_self ..))
    let u := s.setVar a.1 a.2.2
    have tail : Verified (B := B) u rest := by
      intro b hb
      rw [show b.2.1.evalB B u=b.2.1.evalB B s from other_var _ s _ _ (separated _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ hb))]
      exact reads _ (List.mem_cons_of_mem _ hb)
    have ok := (independent_iff rest).mpr (fun b hb c hc => separated _ (List.mem_cons_of_mem _ hb) _ (List.mem_cons_of_mem _ hc))
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    obtain ⟨t,run,values⟩ := ih u ok unique tail
    have head : t.vars a.1=a.2.2 := by
      rw [run.frame_var _ (by simpa [written_names,instructions,Function.comp_def] using absent)]
      simp [u]
    exact ⟨t,first.seq run,fun b hb => (List.mem_cons.mp hb).elim (fun same => same ▸ head) (values b)⟩
end BackreferenceMatching.ArrayRAM.ScalarAssignments
end

-- BackreferenceMatching.JobPacketMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Functional Repetition.IndexRAM
variable {q : ℕ}
structure PacketRegs (s : Env) (base : ℕ) (j : BranchJob q) : Prop where
  back : s.vars "jobBack"=j.backwards.toNat
  square : s.vars "jobSquare"=j.adjacent.toNat
  first : s.vars "patternPtr"=firstOffset base
  last : s.vars "offsetD"=lastOffset base j
  middle : s.vars "offsetC"=middleOffset base j
  next : s.vars "nextJob"=nextOffset base j
theorem packet_slots_native {B base : ℕ} (j : BranchJob q) (s : Env) (packet : JobAt s base j)
    (ptr : s.vars "jobCursor"=base) (fit : nextOffset base j < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command packetSlots) s t (ScalarAssignments.cost packetSlots) ∧ PacketRegs t base j := by
  have cap := fit
  unfold nextOffset middleOffset lastOffset copyOffset firstOffset at cap
  have one : 1 < B := by omega
  have atBase := read_scalar ptr (show base < B by omega)
  have readBit (k a : ℕ) (h : (jobHeader j)[k]?=some a) (af : a < B) :
      (headerRead k).evalB B s=some a := by
    have idx := (List.getElem?_eq_some_iff.mp h).1
    change k < 6 at idx
    exact evalB_get (evalB_bin (op := .add) atBase (evalB_lit (show k < B by omega)) (show base+k < B by omega)) (packet.head _ _ h) af
  have a0 : (payloadAddress 0).evalB B s=some (firstOffset base) := evalB_bin (op := .add) atBase
    (evalB_lit (show 6 < B by omega)) (show base+6 < B by omega)
  have a1 : (payloadAddress 1).evalB B s=some (copyOffset base j) := evalB_bin (op := .add) a0
    (readBit 2 _ (by rfl) (by omega)) (by change copyOffset base j < B;unfold copyOffset firstOffset;omega)
  have a2 : (payloadAddress 2).evalB B s=some (lastOffset base j) := evalB_bin (op := .add) a1
    (readBit 3 _ (by rfl) (by omega)) (by change lastOffset base j < B;unfold lastOffset copyOffset firstOffset;omega)
  have a3 : (payloadAddress 3).evalB B s=some (middleOffset base j) := evalB_bin (op := .add) a2
    (readBit 4 _ (by rfl) (by omega)) (by change middleOffset base j < B;unfold middleOffset lastOffset copyOffset firstOffset;omega)
  have a4 : (payloadAddress 4).evalB B s=some (nextOffset base j) := evalB_bin (op := .add) a3
    (readBit 5 _ (by rfl) (by omega)) fit
  let cert : List ScalarAssignments.Certificate := [
    ("jobBack",(headerRead 0),j.backwards.toNat),
    ("jobSquare",(headerRead 1),j.adjacent.toNat),
    ("patternPtr",(payloadAddress 0),(firstOffset base)),
    ("offsetD",(payloadAddress 2),(lastOffset base j)),
    ("offsetC",(payloadAddress 3),(middleOffset base j)),
    ("nextJob",(payloadAddress 4),(nextOffset base j))]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact readBit 0 _ (by rfl) (bool_word _ one)
    · exact readBit 1 _ (by rfl) (bool_word _ one)
    · exact a0
    · exact a2
    · exact a3
    · exact a4
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent packetSlots=true;decide)
    (by change (packetSlots.map Prod.fst).Nodup;decide) verified

  exact ⟨t,run,results ("jobBack",(headerRead 0),j.backwards.toNat) (by simp [cert]),
    results ("jobSquare",(headerRead 1),j.adjacent.toNat) (by simp [cert]),
    results ("patternPtr",(payloadAddress 0),(firstOffset base)) (by simp [cert]),
    results ("offsetD",(payloadAddress 2),(lastOffset base j)) (by simp [cert]),
    results ("offsetC",(payloadAddress 3),(middleOffset base j)) (by simp [cert]),
    results ("nextJob",(payloadAddress 4),(nextOffset base j)) (by simp [cert])⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.BranchFrontMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem range_rmatch (r : Reg q) (w : Word q) (i l : ℕ) :
    MatrixRangeIndex.accepts r ((directIndex r w).fetch i l)=r.rmatch (slice w i l) := by
  apply Bool.eq_iff_iff.mpr
  rw [RegularExpression.rmatch_iff_matches']
  exact MatrixRangeIndex.accepts_iff _ _ _ ((directIndex r w).valid i l)
theorem front_native {B cap i l : ℕ} (A E D : Reg q) (w : Word q) (s : Env) (ctx : MatchContext cap 1 A E D w s)
    (lim : MatchLimits B cap 1 A E D w.length) (left : s.vars "cmpI"=i) (stop : s.vars "gapX"=i+l) (fit : i+l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B frontCode s t (frontTime (positions A).length (positions E).length) ∧
      t.vars "frontOK"=(A.rmatch (w.take i) && E.rmatch (slice w i l)).toNat := by
  have one := lim.first.wide
  obtain ⟨v,first,vbit⟩ := interval_test A w xPort "origin" "cmpI" s ctx.index.first ctx.textSize ctx.logs lim.first ctx.origin left
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lim.xRoom.trans (ctx.room _))
  have yes : v.vars "accepted"=(A.rmatch (w.take i)).toNat := by simpa only [Nat.sub_zero,range_rmatch,slice,List.drop_zero] using vbit
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "frontOK") (read_scalar yes (bool_word _ (by omega : 1 < B)))
  have prep := first.seq save
  let a := v.setVar "frontOK" (A.rmatch (w.take i)).toNat
  have ac : MatchContext cap 1 A E D w a := ctx.frame prep (by decide)
  obtain ⟨z,copy,zbit⟩ := interval_test E w yPort "cmpI" "gapX" a ac.index.middle ac.textSize ac.logs lim.middle
    ((prep.frame_var _ (by decide)).trans left) ((prep.frame_var _ (by decide)).trans stop) (by omega) fit
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lim.yRoom.trans (ac.room _))
  have matchE : z.vars "accepted"=(E.rmatch (slice w i l)).toNat := by simpa only [Nat.add_sub_cancel_left,range_rmatch] using zbit
  have matchA := (copy.frame_var "frontOK" (by decide)).trans (show a.vars "frontOK"=(A.rmatch (w.take i)).toNat by simp [a])
  have both := evalB_bin (op := .and) (read_scalar matchA (bool_word _ (by omega : 1 < B))) (read_scalar matchE (bool_word _ (by omega : 1 < B)))
    (by rw [and_word];exact bool_word _ (by omega))
  rw [and_word] at both
  have store := Lax808846Proofs.Reasoning.Run.assign (x := "frontOK") both
  exact ⟨_,(first.seq (save.seq (copy.seq store))).mono (by change _+(2+(_+4)) ≤ _;unfold frontTime;omega),by simp⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.SearchBoundaryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def searchScalars : List String := ["searchStep","searchStride","searchBest","probeLength"]
theorem commit_probe {B p best : ℕ} (s : Env) (success : Bool) (bit : s.vars "probeOk"=success.toNat)
    (value : s.vars "probeLength"=p) (pf : p < B) (one : 1 < B) (old : s.vars "searchBest"=best) :
    ∃ t,Lax808846Proofs.Reasoning.Run B commitProbe s t 6 ∧
      t.vars "searchBest"=(if success then p else best) ∧ (t=s ∨ t=s.setVar "searchBest" p) := by
  have cmp := evalB_condLt (evalB_lit (σ := s) (by omega : 0 < B)) (read_scalar bit (bool_word success one))
  cases success with
  | false =>
    have r := Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "searchBest" (.var "probeLength"))
      (cmp.trans (congrArg some (by decide))) Lax808846Proofs.Reasoning.Run.skip
    exact ⟨s,r.mono (by decide),old,Or.inl rfl⟩
  | true =>
    have set := Lax808846Proofs.Reasoning.Run.assign (x := "searchBest") (read_scalar value pf)
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_true (d := .skip) (cmp.trans (congrArg some (by decide))) set,by simp,Or.inr rfl⟩
def SearchFrame (test : Com) := ∀ a∈["searchStep","searchRounds","searchStride","searchBest","probeLength"],a∉test.wvars
/-- A threshold test is called once per binary digit. The search also covers the two endpoints. -/
theorem boundary_native {B R target K : ℕ} (test : Com) (P : Env → Prop)
    (closed : ∀ s, P s → ∀ name∈searchScalars,∀ v,P (s.setVar name v)) (frame : SearchFrame test)
    (testRun : ∀ s,P s → ∀ probe,s.vars "probeLength"=probe → probe < B →
      ∃ t,Lax808846Proofs.Reasoning.Run B test s t K ∧ P t ∧ t.vars "probeOk"=(decide (probe ≤ target)).toNat)
    (s : Env) (ctx : P s) (rounds : s.vars "searchRounds"=R) (width : s.vars "initialStride"=2^R)
    (fits : target+2^R < B) (contained : target < 2^R) (rf : R < B) (two : 2 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (boundaryCode test) s t ((K+22)*R+10) ∧ P t ∧ t.vars "searchBest"=target := by
  let I := fun k (u : Env) => u.vars "searchStep"=k ∧ u.vars "searchRounds"=R ∧ P u ∧
    u.vars "searchStride"=2^(R-k) ∧ u.vars "searchBest" ≤ target ∧ target < u.vars "searchBest"+2^(R-k)
  let a := s.setVar "searchBest" 0
  let b := a.setVar "searchStride" (2^R)
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "searchBest") (evalB_lit (σ := s) (by omega : 0 < B))
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "searchStride")
    (read_scalar (show a.vars "initialStride"=2^R by simpa [a] using width) (show 2^R < B by omega))
  have ctxA := closed s ctx "searchBest" (by decide) 0
  have ctxB := closed a ctxA "searchStride" (by decide) (2^R)
  have initial : I 0 (b.setVar "searchStep" 0) := by
    refine ⟨by simp,by simpa [a,b] using rounds,closed b ctxB _ (by decide) _,?_,?_,?_⟩
    · simp [b]
    · simp [a,b]
    · simpa [a,b] using contained
  have item k (lt : k < R) u (inv : I k u) :
      ∃ z,Lax808846Proofs.Reasoning.Run B (searchBody test) u z (K+14) ∧ z.vars "searchStep"=k ∧ I (k+1) (z.setVar "searchStep" (k+1)) := by
    obtain ⟨idx,limit,live,stride,below,above⟩ := inv
    let v := 2^(R-(k+1))
    let a₀ := u.vars "searchBest"
    let p := a₀+v
    have peel : R-k=(R-(k+1))+1 := by omega
    have double : 2^(R-k)=v*2 := by rw [peel,pow_succ]
    have vf : v ≤ 2^R := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    have sf : 2^(R-k) < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans_lt (by omega)
    have pf : p < B := by dsimp [p,a₀]; omega
    have half := evalB_bin (op := .div) (read_scalar stride sf) (evalB_lit two)
      (show 2^(R-k)/2 < B by have := Nat.div_le_self (2^(R-k)) 2; omega)
    have he : 2^(R-k)/2=v := by simp [double]
    have halve := Lax808846Proofs.Reasoning.Run.assign (x := "searchStride") (half.trans (congrArg some he))
    let u₁ := u.setVar "searchStride" v
    have probe := Lax808846Proofs.Reasoning.Run.assign (x := "probeLength")
      (evalB_bin (op := .add) (read_scalar (show u₁.vars "searchBest"=a₀ by simp [u₁,a₀]) (by dsimp [a₀]; omega))
        (read_scalar (show u₁.vars "searchStride"=v by simp [u₁]) (by omega)) pf)
    let u₂ := u₁.setVar "probeLength" p
    have live₂ := closed u₁ (closed u live "searchStride" (by decide) v) "probeLength" (by decide) p
    obtain ⟨t,tested,liveT,ok⟩ := testRun u₂ live₂ p (by simp [u₂]) pf
    have keep (name : String) (mem : name∈["searchStep","searchRounds","searchStride","searchBest","probeLength"]) :=
      tested.frame_var name (frame name mem)
    obtain ⟨z,commit,result,which⟩ := commit_probe t (decide (p ≤ target)) ok
      ((keep _ (by decide)).trans (by simp [u₂])) pf (by omega)
      (show t.vars "searchBest"=a₀ from (keep _ (by decide)).trans (by simp [u₂,u₁,a₀]))
    have after (name : String) (free : name≠"searchBest") := commit.frame_var name (show name∉["searchBest"] by simp [free])
    have liveZ : P z := which.elim (fun e => e ▸ liveT) (fun e => e ▸ closed t liveT "searchBest" (by decide) p)
    have pos : z.vars "searchStep"=k := (after _ (by decide)).trans ((keep _ (by decide)).trans (by simpa [u₂,u₁] using idx))
    have hi : target < a₀+v*2 := by simpa [a₀,double] using above
    refine ⟨z,(halve.seq (probe.seq (tested.seq commit))).mono (by change 4+(4+(K+6)) ≤ _; omega),pos,
      by simp,?_,closed z liveZ _ (by decide) _,?_,?_,?_⟩
    · change z.vars "searchRounds"=R
      exact (after "searchRounds" (by decide)).trans ((keep _ (by decide)).trans (by simpa [u₂,u₁] using limit))
    · change z.vars "searchStride"=v
      exact (after _ (by decide)).trans ((keep _ (by decide)).trans (by simp [u₂,u₁]))
    · change z.vars "searchBest" ≤ target
      rw [result]; split <;> rename_i hv <;> simp_all [p,a₀]
    · change target < z.vars "searchBest"+v
      rw [result]; by_cases hit : p ≤ target <;> simp [hit,p] <;> omega
  obtain ⟨t,loop,last⟩ := for_range "searchStep" "searchRounds" (searchBody test) I rf (fun _ _ h => ⟨h.1,h.2.1⟩) item b initial
  obtain ⟨_,_,endP,_,lower,upper⟩ := last
  simp only [Nat.sub_self,pow_zero] at upper
  exact ⟨t,(zero.seq (set.seq loop)).mono (by change 2+(2+((K+14+8)*R+6)) ≤ _; rw [Nat.add_assoc K 14 8]; omega),endP,by omega⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianCutMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
noncomputable def sideReach (right : Bool) (v : ℕ → ℕ) (n k : ℕ) := if right then rightReach v n k else leftReach v n k
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianCutTables
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def suffixBanks (names : SuffixNames) := [names.ranks,names.starts,names.heights,names.minimumRanks,"logs","powers"]
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CutRowAccess
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Repetition.IndexRAM
variable {q : ℕ}
def cutBanks := ["cutStarts","cutHeights","cutLeft","cutRight"]
theorem CutTables.copy {w : Word q} {s t : Env} (h : CutTables s w) (banks : ∀ k∈cutBanks,t.arrs k=s.arrs k) : CutTables t w :=
  ⟨h.order.copy (banks _ (by decide)),h.heights.copy (banks _ (by decide)),h.left.copy (banks _ (by decide)),h.right.copy (banks _ (by decide))⟩
theorem CutTables.frame {w : Word q} {B K : ℕ} {s t : Env} {c : Com} (h : CutTables s w)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c [] cutBanks=true) : CutTables t w :=
  h.copy (preserve_arrays run safe)
structure LightRow (s : Env) (w : Word q) (k : ℕ) : Prop where
  base : s.vars "candBase"=lightStart (heightAt w) w.length k
  count : s.vars "candCount"=lightCount (heightAt w) w.length k
  height : s.vars "candHeight"=heightAt w k
theorem row_slots_native {B : ℕ} (right : Bool) (w : Word q) (k : Fin w.length) (s : Env) (data : CutTables s w)
    (index : s.vars "cutRow"=k.val) (nf : w.length+1 < B) :
    let base := if right then k.val+1 else k.val-leftReach (heightAt w) w.length k.val
    let count := sideReach right (heightAt w) w.length k.val+1
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command (rowSlots right)) s t 20 ∧ t.vars "candBase"=base ∧
      t.vars "candCount"=count ∧ t.vars "candHeight"=heightAt w k.val := by
  intro base count
  have range := reaches (heightAt w) k.isLt
  have kf := k.isLt
  have key := read_scalar index (show k.val < B by omega)
  have lv := evalB_get key (data.left.get k) (show leftReach (heightAt w) w.length k.val < B by omega)
  have rv := evalB_get key (data.right.get k) (show rightReach (heightAt w) w.length k.val < B by omega)
  have bounded := ((heights_ok w k.val _).mp (le_refl _)).1
  have heightVal := evalB_get key (data.heights.get k) (show heightAt w k.val < B by omega)
  have baseVal : (if right then Lax808846Proofs.Imp.Expr.add (.var "cutRow") (.lit 1) else .sub (.var "cutRow") (edge false)).evalB B s=some base := by
    cases right
    · exact evalB_bin (op := .sub) key lv (show k.val-leftReach (heightAt w) w.length k.val < B by omega)
    · exact evalB_bin (op := .add) key (evalB_lit (show 1 < B by omega)) (show k.val+1 < B by omega)
  have countVal : (Lax808846Proofs.Imp.Expr.add (edge right) (.lit 1)).evalB B s=some count := by
    cases right
    · exact evalB_bin (op := .add) lv (evalB_lit (show 1 < B by omega)) (show leftReach (heightAt w) w.length k.val+1 < B by omega)
    · exact evalB_bin (op := .add) rv (evalB_lit (show 1 < B by omega)) (show rightReach (heightAt w) w.length k.val+1 < B by omega)
  let cert : List ScalarAssignments.Certificate := [
    ("candBase",if right then .add (.var "cutRow") (.lit 1) else .sub (.var "cutRow") (edge false),base),
    ("candCount",.add (edge right) (.lit 1),count),
    ("candHeight",.get "cutHeights" (.var "cutRow"),heightAt w k.val)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact baseVal
    · exact countVal
    · exact heightVal
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent (rowSlots right)=true;cases right <;> decide)
    (by change ((rowSlots right).map Prod.fst).Nodup;cases right <;> decide) verified
  exact ⟨t,run.mono (by change ScalarAssignments.cost (rowSlots right) ≤ 20;cases right <;> decide),results ("candBase",if right then .add (.var "cutRow") (.lit 1) else .sub (.var "cutRow") (edge false),base) (by simp [cert]),
    results ("candCount",.add (edge right) (.lit 1),count) (by simp [cert]),
    results ("candHeight",.get "cutHeights" (.var "cutRow"),heightAt w k.val) (by simp [cert])⟩
theorem read_light_native {B : ℕ} (w : Word q) (k : Fin w.length) (s : Env) (data : CutTables s w)
    (index : s.vars "cutRow"=k.val) (nf : w.length+1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B readLight s t 26 ∧ LightRow t w k.val := by
  let L := leftReach (heightAt w) w.length k.val
  let R := rightReach (heightAt w) w.length k.val
  have range := reaches (heightAt w) k.isLt
  have kf := k.isLt
  have key := read_scalar index (show k.val < B by omega)
  have lv := evalB_get key (data.left.get k) (show L < B by dsimp [L];omega)
  have rv := evalB_get key (data.right.get k) (show R < B by dsimp [R];omega)
  have cmp := evalB_condLt rv lv
  by_cases lt : R < L
  · obtain ⟨t,run,base,count,height⟩ := row_slots_native true w k s data index nf
    have go := Lax808846Proofs.Reasoning.Run.ite_true (d := ScalarAssignments.command (rowSlots false)) (cmp.trans (congrArg some (decide_eq_true lt))) run
    exact ⟨t,go,by simpa [lightStart,show ¬L ≤ R by omega,L,R] using base,
      by simpa [lightCount,sideReach,Nat.min_eq_right (show R+1 ≤ L+1 by omega),L,R] using count,height⟩
  · obtain ⟨t,run,base,count,height⟩ := row_slots_native false w k s data index nf
    have go := Lax808846Proofs.Reasoning.Run.ite_false (c := ScalarAssignments.command (rowSlots true)) (cmp.trans (congrArg some (decide_eq_false lt))) run
    exact ⟨t,go,by simpa [lightStart,cutLow,show L ≤ R by omega,L,R] using base,
      by simpa [lightCount,sideReach,Nat.min_eq_left (show L+1 ≤ R+1 by omega),L,R] using count,height⟩
theorem offset_rank (w : Word q) (k : Fin w.length) (j : Fin (lightCount (heightAt w) w.length k.val)) :
    lightStart (heightAt w) w.length k.val+j.val∈lightRanks (heightAt w) w.length k.val := by
  apply List.mem_range'.mpr
  exact ⟨j.val,j.isLt,by simp⟩
theorem raw_at_offset_native {B : ℕ} (w : Word q) (k : Fin w.length) (j : Fin (lightCount (heightAt w) w.length k.val)) (s : Env)
    (data : CutTables s w) (row : LightRow s w k.val) (offset : s.vars "cutOffset"=j.val) (nf : w.length+1 < B) :
    let rank := lightStart (heightAt w) w.length k.val+j.val
    ∃ t,Lax808846Proofs.Reasoning.Run B rawAtOffset s t 5 ∧ t.vars "candRaw"=startAt w rank := by
  intro rank
  have fit : rank ≤ w.length := light_fits _ k.isLt (offset_rank w k j)
  have rf : rank < B := by omega
  have baseFit : lightStart (heightAt w) w.length k.val < B := (Nat.le_add_right ..).trans_lt rf
  have offFit : j.val < B := (Nat.le_add_left ..).trans_lt rf
  have address := evalB_bin (op := .add) (read_scalar row.base baseFit) (read_scalar offset offFit) rf
  have read := evalB_get address (data.order.get ⟨rank,by omega⟩) ((start_fits w rank).trans_lt (by omega))
  exact ⟨_,Lax808846Proofs.Reasoning.Run.assign read,by simp⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.VariableAlphabetIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
private def sameStart (B : ℕ) (s : Env) (c d : Com) : Prop :=
  ∀ t k,BigStepB B c s t k → BigStepB B d s t k
private theorem sameStart.seq {B : ℕ} {s : Env} {c d : Com} (h : sameStart B s c d) (tail : Com) :
    sameStart B s (.seq c tail) (.seq d tail) := by
  intro t k run
  cases run with
  | seq a b => exact .seq (h _ _ a) b
theorem runtime_index_run {B q k : ℕ} {s t : Env} (alphabet : s.vars "alphabetPlusOne"=q+1)
    (exec : Lax808846Proofs.Reasoning.Run B (buildSuffixIndex q) s t k) :
    Lax808846Proofs.Reasoning.Run B runtimeIndex s t k := by
  have head : sameStart B s (.assign "radix" (.add (.var "length") (.lit (q+1))))
      (.assign "radix" (.add (.var "length") (.var "alphabetPlusOne"))) := by
    intro t j action
    cases action with
    | assign val => exact .assign (by simpa [Lax808846Proofs.Imp.Expr.evalB,alphabet] using val)
  obtain ⟨n,fit,run⟩ := exec
  have code : sameStart B s (buildSuffixIndex q) runtimeIndex := (((head.seq _).seq _).seq _).seq _
  exact ⟨n,fit,code t n run⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.PowersTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem powers_native {B n : ℕ} (s : Env) (len : s.vars "powerCount"=n) (small : n < B)
    (word : 2^n < B) (space : n ≤ (s.arrs "powers").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B powerCode s t (15*n+8) ∧ Window t "powers" n (fun i => 2^i.val) := by
  let I k (t : Env) := t.vars "index"=k ∧ t.vars "powerCount"=n ∧ t.vars "powValue"=2^k ∧
    n ≤ (t.arrs "powers").length ∧ ∀ j, j < k → (t.arrs "powers")[j]?=some (2^j)
  have one : 1 < B := (show 1 ≤ 2^n from Nat.one_le_two_pow).trans_lt word
  let base := s.setVar "powValue" 1
  have init : I 0 (base.setVar "index" 0) := ⟨by simp,by simpa [base] using len,by simp [base],space,fun _ h => by omega⟩
  have item k (lt : k < n) t (inv : I k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B powerBody t z 7 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    obtain ⟨idx,bound,prev,capacity,old⟩ := inv
    have nextFit : 2^(k+1) < B := (Nat.pow_le_pow_right (by decide) lt).trans_lt word
    have double : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    have here : 2^k < B := by rw [double] at nextFit; omega
    have wr := Lax808846Proofs.Reasoning.Run.store (a := "powers") (read_scalar idx (lt.trans small)) (read_scalar prev here)
      (lt.trans_le capacity)
    let a := t.setArr "powers" k (2^k)
    have read := read_scalar (show a.vars "powValue"=2^k from prev) here
    have step := Lax808846Proofs.Reasoning.Run.assign (x := "powValue") (evalB_bin (op := .add) read read (show 2^k+2^k < B by rwa [←double]))
    let z := a.setVar "powValue" (2^k+2^k)
    have run : Lax808846Proofs.Reasoning.Run B powerBody t z 7 := wr.seq step
    refine ⟨z,run,(run.frame_var _ (by decide)).trans idx,by simp,?_,?_,?_,?_⟩
    · simpa using (run.frame_var "powerCount" (by decide)).trans bound
    · simp [z,double]
    · change n ≤ (z.arrs "powers").length; rwa [array_length run]
    · intro j hj
      change (z.arrs "powers")[j]?=_
      have arr : z.arrs "powers"=(t.arrs "powers").set k (2^k) := by simp [z,a,Env.setArr]
      rw [arr]
      by_cases eq : k=j
      · subst j; exact List.getElem?_set_self (lt.trans_le capacity)
      · rw [List.getElem?_set_ne eq]; exact old j (by omega)
  obtain ⟨t,loop,last⟩ := for_range "index" "powerCount" powerBody I small (fun _ _ h => ⟨h.1,h.2.1⟩) item base init
  have start := Lax808846Proofs.Reasoning.Run.assign (x := "powValue") (evalB_lit (σ := s) one)
  exact ⟨t,(start.seq loop).mono (by change 2+(15*n+6) ≤ _; omega),last.2.2.2.1,fun i => last.2.2.2.2 i.val i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.TextIndexTables
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.Automata.MatrixRAM
theorem text_tables_native {B n : ℕ} (s : Env) (len : s.vars "length"=n) (word : 2*(n+1)+1 < B)
    (room : 2*(n+1) ≤ (s.arrs "logs").length) (proom : n.log2+1 ≤ (s.arrs "powers").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B prepTextTables s t (60*(n+1)+30) ∧ t.vars "textSize"=n ∧
      Window t "logs" (n+1) (fun i => i.val.log2) ∧ Window t "logs" (logCapacity n) (fun i => i.val.log2) ∧
      Window t "powers" (n.log2+1) (fun i => 2^i.val) := by
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "textSize") (read_scalar len (by omega : n < B))
  let a := s.setVar "textSize" n
  have inc := evalB_bin (op := .add) (read_scalar (show a.vars "length"=n by simpa [a] using len) (show n < B by omega))
    (evalB_lit (show 1 < B by omega)) (show n+1 < B by omega)
  have logSize := Lax808846Proofs.Reasoning.Run.assign (x := "logCount") (evalB_bin (op := .mul) (evalB_lit (show 2 < B by omega))
    inc (show 2*(n+1) < B by omega))
  let b := a.setVar "logCount" (2*(n+1))
  obtain ⟨v,go,logs⟩ := logs_native b (by simp [b]) (show 2*(n+1) < B by omega) (by omega) room
  have pre := first.seq (logSize.seq go)
  have lg := Nat.log2_le_self n
  have nread := read_scalar ((pre.frame_var "length" (by decide)).trans len) (show n < B by omega)
  have atN := evalB_get nread (logs.get ⟨n,by omega⟩) (show n.log2 < B by omega)
  have powers := Lax808846Proofs.Reasoning.Run.assign (x := "powerCount") (evalB_bin (op := .add) atN (evalB_lit (show 1 < B by omega))
    (show n.log2+1 < B by omega))
  let z := v.setVar "powerCount" (n.log2+1)
  have cap := log_capacity_le n
  obtain ⟨t,make,vals⟩ := powers_native z (by simp [z]) (show n.log2+1 < B by omega)
    (show 2^(n.log2+1) < B by change logCapacity n < B; omega) (by change _ ≤ (v.arrs "powers").length; rw [array_length pre]; exact proom)
  have post := powers.seq make
  have saved := logs.copy (post.frame_arr "logs" (by decide))
  have piece (r : ℕ) (hr : r ≤ 2*(n+1)) : Window t "logs" r (fun i => i.val.log2) :=
    ⟨hr.trans saved.size,fun i => saved.get ⟨i.val,i.isLt.trans_le hr⟩⟩
  have after := logSize.seq (go.seq post)
  exact ⟨t,(first.seq after).mono (by change 2+(6+(20*(2*(n+1))+6+(5+(15*(n.log2+1)+8)))) ≤ _; omega),
    (after.frame_var _ (by decide)).trans (by simp [a]),piece _ (by omega),piece _ cap,vals⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RuntimeTextIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM Automata.MatrixRAM
theorem prepare_index_native {B q : ℕ} (w : Word q) (s : Env) (input : Window s "letters" w.length (fun i => w[i.val].val))
    (len : s.vars "length"=w.length) (alp : s.vars "alphabetPlusOne"=q+1) (limits : IndexLimits B q w.length)
    (room : ∀ k,indexSpace q w.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B prepareIndex s t (indexCost q w.length) ∧ SuffixTables t w nativeNames ∧
      QuerySpace B w.length t ∧ Window t "logs" (logCapacity w.length) (fun i => i.val.log2) := by
  let n := w.length
  let R := n.log2+1
  have cap (k : String) : (R+1)*(n+1)+2*(n+1)+(q+n+1)+3 ≤ (s.arrs k).length := room k
  have lgn : n.log2 ≤ n := Nat.log2_le_self n
  obtain ⟨v,prep,_,logs,lookup,powers⟩ := text_tables_native s len limits.words
    (by have := cap "logs";change 2*(n+1) ≤ _;omega)
    (by have := cap "powers";change n.log2+1 ≤ _;omega)
  have after (k : String) : (R+1)*(n+1)+2*(n+1)+(q+n+1)+3 ≤ (v.arrs k).length := by rw [array_length prep];exact cap k
  have sp (k : String) : (R+1)*(n+1) ≤ (v.arrs k).length := by have := after k;omega
  have aux (k : String) : n+1 ≤ (v.arrs k).length := by have := after k;omega
  have memory : Space v n (radixBase w) (R+1) := ⟨aux _,by change q+n+1 ≤ _;have := after "hist";omega,
    fun k _ => (Nat.le_succ _).trans (aux k), (Nat.mul_le_mul_left (R+1) (Nat.le_succ _)).trans (sp _)⟩
  have nf := limits.words
  obtain ⟨t,build,idx,queries⟩ := build_suffix_index w v ((prep.frame_var _ (by decide)).trans len) (by omega) limits.keys limits.pairs
    (by change n.log2+1 < B;change 2*(n+1)+1 < B at nf;omega) limits.rows limits.jump (input.copy (prep.frame_arr _ (by decide)))
    logs powers memory (aux _) (aux _) (fun k _ => sp _) (aux _)
  have run := runtime_index_run ((prep.frame_var _ (by decide)).trans alp) build
  exact ⟨t,prep.seq run,idx,queries,lookup.copy (run.frame_arr _ (by decide))⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CutIndexBuild
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine Repetition.IndexRAM
variable {q : ℕ}
theorem table_frame {Q B K : ℕ} {v : Word Q} {names : SuffixNames} {s t : Env} {c : Com} (idx : SuffixTables s v names)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c [] (suffixBanks names)=true) : SuffixTables t v names :=
  ⟨idx.rank.copy (preserve_arrays run safe _ (by simp [suffixBanks])),idx.order.copy (preserve_arrays run safe _ (by simp [suffixBanks])),
    idx.heightMin.copy (preserve_arrays run safe _ (by simp [suffixBanks])),idx.rankMin.copy (preserve_arrays run safe _ (by simp [suffixBanks]))⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.ShortMatchContext
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem cport_names : PatternNames cPort.banks "rangeAcc" "rangeScratch" cPort.nulls := by
  constructor
  all_goals first | (intro dir;cases dir <;> constructor <;> decide) | decide
structure ShortData (s : Env) (cap : ℕ) (p : Branch q) (w : Word q) : Prop where
  front : MatchContext cap 1 p.first p.copy p.last w s
  gap : Indexed s p.middle w cPort
  suffixes : SuffixTables s w nativeNames
  powers : Window s "powers" (w.length.log2+1) (fun i => 2^i.val)
  total : s.vars "shortN"=w.length+1
def shortRegs := coreRegs++["widthC","shortN"]
def shortBanks := coreBanks++portBanks cPort++suffixBanks nativeNames
theorem ShortData.copy {p : Branch q} {w : Word q} {cap : ℕ} {s t : Env} (h : ShortData s cap p w)
    (regs : ∀ k∈shortRegs,t.vars k=s.vars k) (arr : ∀ k∈shortBanks,t.arrs k=s.arrs k)
    (sizes : ∀ k,(t.arrs k).length=(s.arrs k).length) : ShortData t cap p w :=
  ⟨h.front.copy (fun k hk => regs _ (by simp [shortRegs,hk])) (fun k hk => arr _ (by simp [shortBanks,hk])) sizes,
    h.gap.copy (regs _ (by decide)) (fun k hk => arr _ (by simp [shortBanks,hk])),
    ⟨h.suffixes.rank.copy (arr _ (by decide)),h.suffixes.order.copy (arr _ (by decide)),h.suffixes.heightMin.copy (arr _ (by decide)),
      h.suffixes.rankMin.copy (arr _ (by decide))⟩,h.powers.copy (arr _ (by decide)),(regs _ (by decide)).trans h.total⟩
theorem ShortData.frame {p : Branch q} {w : Word q} {cap B K : ℕ} {s t : Env} {code : Com} (h : ShortData s cap p w)
    (run : Lax808846Proofs.Reasoning.Run B code s t K) (safe : preserves code shortRegs shortBanks=true) : ShortData t cap p w :=
  h.copy (preserve_vars run safe) (preserve_arrays run safe) (array_length run)
theorem ShortData.set {p : Branch q} {w : Word q} {cap : ℕ} {s : Env} (h : ShortData s cap p w) (name : String) (val : ℕ) (free : name∉shortRegs) :
    ShortData (s.setVar name val) cap p w := h.copy (fun k hk => by have ne : k≠name := fun eq => free (eq ▸ hk);simp [Env.setVar,ne]) (fun _ _ => rfl) (fun _ => rfl)
theorem ShortData.query {p : Branch q} {w : Word q} {cap B : ℕ} {s : Env} (data : ShortData s cap p w) (lim : ShortLimits B cap p w)
    (len : s.vars "length"=w.length) (stride : s.vars "stride"=w.length+1) : QuerySpace B w.length s := by
  have enough : w.length+1 ≤ logCapacity w.length := Nat.lt_log2_self
  exact ⟨len,stride,⟨enough.trans data.front.logs.size,fun i => data.front.logs.get ⟨i.val,i.isLt.trans_le enough⟩⟩,data.powers,
    by have := lim.text;omega,lim.levels,lim.sparse⟩
def directBranchIndices (p : Branch q) (w : Word q) : BranchIndices p w :=
  ⟨directIndex p.first w,directIndex p.copy w,directIndex p.middle w,directIndex p.last w⟩
structure ShortPosition (s : Env) (n i j l : ℕ) : Prop where
  first : s.vars "cmpI"=i
  gap : s.vars "gapX"=i+l
  stop : s.vars "afterSecond"=j+l
  left : s.vars "queryI"=i
  right : s.vars "queryJ"=j
  len : s.vars "length"=n
  stride : s.vars "stride"=n+1
theorem short_slots_native {B cap i j l : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w) (lim : ShortLimits B cap p w)
    (first : s.vars "firstPos"=i) (second : s.vars "secondPos"=j) (len : s.vars "copyLen"=l) (ifit : i ≤ w.length)
    (jfit : j ≤ w.length) (lfit : l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command shortSlots) s t 19 ∧ ShortPosition t w.length i j l := by
  have nf := lim.text
  have iv := read_scalar first (show i < B by omega)
  have jv := read_scalar second (show j < B by omega)
  have lv := read_scalar len (show l < B by omega)
  let cert : List ScalarAssignments.Certificate := [
    ("cmpI",.var "firstPos",i),
    ("gapX",.add (.var "firstPos") (.var "copyLen"),i+l),
    ("afterSecond",.add (.var "secondPos") (.var "copyLen"),j+l),
    ("queryI",.var "firstPos",i),
    ("queryJ",.var "secondPos",j),
    ("length",.var "textSize",w.length),
    ("stride",.var "shortN",w.length+1)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact iv
    · exact evalB_bin (op := .add) iv lv (show i+l < B by omega)
    · exact evalB_bin (op := .add) jv lv (show j+l < B by omega)
    · exact iv
    · exact jv
    · exact read_scalar data.front.textSize (show w.length < B by omega)
    · exact read_scalar data.total (show w.length+1 < B by omega)
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent shortSlots=true;decide)
    (by change (shortSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run,results ("cmpI",.var "firstPos",i) (by simp [cert]),
    results ("gapX",.add (.var "firstPos") (.var "copyLen"),i+l) (by simp [cert]),
    results ("afterSecond",.add (.var "secondPos") (.var "copyLen"),j+l) (by simp [cert]),
    results ("queryI",.var "firstPos",i) (by simp [cert]),
    results ("queryJ",.var "secondPos",j) (by simp [cert]),
    results ("length",.var "textSize",w.length) (by simp [cert]),
    results ("stride",.var "shortN",w.length+1) (by simp [cert])⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.InstallJobPatterns
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Functional Repetition.IndexRAM
variable {q : ℕ}
structure InstallationData (s : Env) (w : Word q) (cap : ℕ) : Prop where
  length : s.vars "textSize"=w.length
  text : Window s "letters" w.length (fun i => w[i.val].val)
  logs : Window s "logs" (logCapacity w.length) (fun i => i.val.log2)
  room : ∀ k,cap ≤ (s.arrs k).length
theorem InstallationData.frame {B K cap : ℕ} {s t : Env} {code : Com} {w : Word q} (d : InstallationData s w cap)
    (run : Lax808846Proofs.Reasoning.Run B code s t K) (safe : preserves code ["textSize"] ["letters","logs"]=true) : InstallationData t w cap :=
  ⟨(preserve_vars run safe _ (by decide)).trans d.length,d.text.copy (preserve_arrays run safe _ (by decide)),
    d.logs.copy (preserve_arrays run safe _ (by decide)),fun k => by rw [array_length run];exact d.room k⟩
theorem install_job_native {B cap base : ℕ} (j : BranchJob q) (w : Word q) (s : Env)
    (d : InstallationData s w cap) (packet : JobAt s base j) (ptr : s.vars "patternPtr"=firstOffset base)
    (lim : ∀ r∈[j.first,j.copy,j.last],JobTableLimit B cap w.length r) (qf : q < B) (fit : nextOffset base j < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (installJob q) s t (installJobTime j w.length) ∧ TripleIndex t j.first j.copy j.last w ∧
      t.vars "patternPtr"=middleOffset base j := by
  have la := lim j.first (by simp)
  have le := lim j.copy (by simp)
  have ld := lim j.last (by simp)
  have bound := fit
  unfold nextOffset middleOffset lastOffset copyOffset at bound
  obtain ⟨u,one,a,ep⟩ := install_native j.first w s xPort (port_names _ (by simp [selectedPorts])) (by decide) (by decide) packet.first
    ptr d.length d.text d.logs la.1 qf (by omega) (fun k => la.2.trans (d.room k))
  have du := d.frame one (by change preserves (installPort 0 xPort) ["textSize"] ["letters","logs"]=true;decide)
  have pu := packet.copyTo (one.frame_arr _ (by change "returnWords"∉(installPort 0 xPort).warrs;decide))
  obtain ⟨v,two,e,dp⟩ := install_native j.copy w u yPort (port_names _ (by simp [selectedPorts])) (by decide) (by decide) pu.copy
    ep du.length du.text du.logs le.1 qf (by unfold copyOffset;omega) (fun k => le.2.trans (du.room k))
  have dv := du.frame two (by change preserves (installPort 0 yPort) ["textSize"] ["letters","logs"]=true;decide)
  have pv := pu.copyTo (two.frame_arr _ (by change "returnWords"∉(installPort 0 yPort).warrs;decide))
  obtain ⟨t,three,z,cp⟩ := install_native j.last w v zPort (port_names _ (by simp [selectedPorts])) (by decide) (by decide) pv.last
    dp dv.length dv.text dv.logs ld.1 qf (by unfold lastOffset copyOffset;omega) (fun k => ld.2.trans (dv.room k))
  exact ⟨t,(one.seq (two.seq three)).mono (by unfold installJobTime;omega),
    ⟨(a.after_install two (by decide)).after_install three (by decide),e.after_install three (by decide),z⟩,cp⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.ShortIntervalMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem tail_native {B cap i j l : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w) (lim : ShortLimits B cap p w)
    (gap : s.vars "gapX"=i+l) (start : s.vars "secondPos"=j) (stop : s.vars "afterSecond"=j+l) (order : i+l ≤ j) (fit : j+l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B tailCode s t (frontTime (positions p.middle).length (positions p.last).length) ∧
      t.vars "tailOK"=(p.middle.rmatch (slice w (i+l) (j-(i+l))) && p.last.rmatch (w.drop (j+l))).toNat := by
  have one : 1 < B := by have := lim.text;omega
  obtain ⟨v,first,vbit⟩ := interval_test p.middle w cPort "gapX" "secondPos" s data.gap data.front.textSize data.front.logs lim.gap gap start order
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lim.matrix.trans (data.front.room _))
  have yes : v.vars "accepted"=(p.middle.rmatch (slice w (i+l) (j-(i+l)))).toNat := by simpa only [range_rmatch] using vbit
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "tailOK") (read_scalar yes (bool_word _ one))
  have prep := first.seq save
  let a := v.setVar "tailOK" (p.middle.rmatch (slice w (i+l) (j-(i+l)))).toNat
  have d : ShortData a cap p w := data.frame prep (by decide)
  obtain ⟨z,last,zbit⟩ := interval_test p.last w zPort "afterSecond" "textSize" a d.front.index.last d.front.textSize d.front.logs lim.front.last
    ((prep.frame_var _ (by decide)).trans stop) d.front.textSize fit (le_refl _)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lim.front.zRoom.trans (d.front.room _))
  have suffix : slice w (j+l) (w.length-(j+l))=w.drop (j+l) := by unfold slice;rw [←List.length_drop (l := w) (i := j+l),List.take_length]
  have tail : z.vars "accepted"=(p.last.rmatch (w.drop (j+l))).toNat := by simpa only [range_rmatch,suffix] using zbit
  have mid := (last.frame_var "tailOK" (by decide)).trans (show a.vars "tailOK"=(p.middle.rmatch (slice w (i+l) (j-(i+l)))).toNat by simp [a])
  have both := evalB_bin (op := .and) (read_scalar mid (bool_word _ one)) (read_scalar tail (bool_word _ one)) (by rw [and_word];exact bool_word _ one)
  rw [and_word] at both
  have put := Lax808846Proofs.Reasoning.Run.assign (x := "tailOK") both
  exact ⟨_,(first.seq (save.seq (last.seq put))).mono (by change _+(2+(_+4)) ≤ _;unfold frontTime;omega),by simp⟩
theorem short_terms_native {B cap i j l : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w)
    (lim : ShortLimits B cap p w) (left : s.vars "cmpI"=i) (gap : s.vars "gapX"=i+l) (second : s.vars "secondPos"=j)
    (stop : s.vars "afterSecond"=j+l) (order : i+l ≤ j) (fit : j+l ≤ w.length) (repeatLen : l ≤ rankLCE w i j) :
    ∃ t,Lax808846Proofs.Reasoning.Run B shortTerms s t (termsTime p) ∧ t.vars "shortOK"=(shortCandidate (directBranchIndices p w) i j l).toNat := by
  obtain ⟨v,front,fb⟩ := front_native p.first p.copy p.last w s data.front lim.front left gap (by omega)
  obtain ⟨z,tails,tb⟩ := tail_native p w v (data.frame front (by decide)) lim ((front.frame_var _ (by decide)).trans gap)
    ((front.frame_var _ (by decide)).trans second) ((front.frame_var _ (by decide)).trans stop) order fit
  have fr := (tails.frame_var _ (by decide)).trans fb
  have one : 1 < B := by have := lim.text;omega
  have both := evalB_bin (op := .and) (read_scalar fr (bool_word _ one)) (read_scalar tb (bool_word _ one)) (by rw [and_word];exact bool_word _ one)
  rw [and_word] at both
  have put := Lax808846Proofs.Reasoning.Run.assign (x := "shortOK") both
  refine ⟨_,(front.seq (tails.seq put)).mono (by change _+(_+4) ≤ _;unfold termsTime;omega),?_⟩
  simp only [Env.setVar,if_true,shortCandidate,directBranchIndices,segmentBit,range_rmatch,order,fit,repeatLen,
    and_self,decide_true,Bool.true_and,entire_suffix,Bool.and_assoc]
  simp [slice]
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RegisterComparisons
section
namespace BackreferenceMatching.ArrayRAM.RegisterComparisons
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Automata.MatrixRAM
def Test.sources : Test → List String
  | .lt a b | .eq a b => [a,b]
  | .both a b | .either a b => a.sources++b.sources
  | .neg a => a.sources
theorem less_bit {B x y : ℕ} {a b : Lax808846Proofs.Imp.Expr} {s : Env} (l : a.evalB B s=some x)
    (r : b.evalB B s=some y) (one : 1 < B) : (lessBit a b).evalB B s=some (decide (x < y)).toNat := by
  have yf := Lax808846Proofs.Imp.Expr.lt_of_evalB r
  have diff := evalB_bin (op := .sub) r l (show y-x < B by omega)
  have inv := evalB_bin (op := .sub) (evalB_lit (σ := s) one) diff (show 1-(y-x) < B by omega)
  have eq : 1-(1-(y-x))=(decide (x < y)).toNat := by by_cases h : x < y <;> simp [h] <;> omega
  exact (evalB_bin (op := .sub) (evalB_lit (σ := s) one) inv (show 1-(1-(y-x)) < B by omega)).trans (congrArg some eq)
theorem eval_test {B : ℕ} (s : Env) (one : 1 < B) (test : Test) (fit : ∀ n∈test.sources,s.vars n < B) :
    test.compile.evalB B s=some (test.truth s).toNat := by
  induction test with
  | lt a b => exact less_bit (evalB_var (fit _ (by simp [Test.sources]))) (evalB_var (fit _ (by simp [Test.sources]))) one
  | eq a b => exact equal_bit (evalB_var (fit _ (by simp [Test.sources]))) (evalB_var (fit _ (by simp [Test.sources]))) one
  | both a b x y =>
    have l := x (fun n h => fit n (List.mem_append_left _ h))
    have r := y (fun n h => fit n (List.mem_append_right _ h))
    exact (evalB_bin (op := .and) l r (by rw [and_word];exact bool_word _ one)).trans (congrArg some (and_word ..))
  | either a b x y =>
    have l := x (fun n h => fit n (List.mem_append_left _ h))
    have r := y (fun n h => fit n (List.mem_append_right _ h))
    exact (evalB_bin (op := .or) l r (by rw [or_word];exact bool_word _ one)).trans (congrArg some (or_word ..))
  | neg a ih =>
    have inner := ih fit
    have eq : 1-(a.truth s).toNat=(!(a.truth s)).toNat := by cases a.truth s <;> decide
    exact (evalB_bin (op := .sub) (evalB_lit (σ := s) one) inner (by rw [show Bop.sub.apply 1 (a.truth s).toNat=1-(a.truth s).toNat from rfl,eq];exact bool_word _ one)).trans (congrArg some eq)
end BackreferenceMatching.ArrayRAM.RegisterComparisons
end

-- BackreferenceMatching.ShortCandidateMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM RegisterComparisons
variable {q : ℕ}
theorem test_copies_native {B cap i j l : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w) (lim : ShortLimits B cap p w)
    (left : s.vars "cmpI"=i) (gap : s.vars "gapX"=i+l) (second : s.vars "secondPos"=j) (stop : s.vars "afterSecond"=j+l)
    (len : s.vars "copyLen"=l) (common : s.vars "minimum"=rankLCE w i j) (ifit : i ≤ w.length) (jfit : j ≤ w.length) (lfit : l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B testCopies s t (termsTime p+34) ∧ t.vars "shortOK"=(shortCandidate (directBranchIndices p w) i j l).toNat := by
  have nf := lim.text
  have bounded := (rank_lce_correct w i j ifit jfit).1.1
  have check := eval_test (B := B) s (by omega) outsideCopies (by
    intro z hz
    change z∈["secondPos","gapX","textSize","afterSecond","minimum","copyLen"] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [second,gap,data.front.textSize,stop,common,len] <;> omega)
  have cond := evalB_condEq check (evalB_lit (σ := s) (show 0 < B by omega))
  have char : outsideCopies.truth s=false ↔ i+l ≤ j ∧ j+l ≤ w.length ∧ l ≤ rankLCE w i j := by
    simp [outsideCopies,Test.truth,second,gap,data.front.textSize,stop,common,len]
  by_cases ok : i+l ≤ j ∧ j+l ≤ w.length ∧ l ≤ rankLCE w i j
  · obtain ⟨t,go,out⟩ := short_terms_native p w s data lim left gap second stop ok.1 ok.2.1 ok.2.2
    have yes := Lax808846Proofs.Reasoning.Run.ite_true (d := rejectShort) (cond.trans (congrArg some (by simp [char.mpr ok]))) go
    exact ⟨_,yes.mono (by change 26+termsTime p ≤ _;omega),out⟩
  · have hit : outsideCopies.truth s=true := by cases v : outsideCopies.truth s <;> simp_all
    have zero := Lax808846Proofs.Reasoning.Run.assign (x := "shortOK") (evalB_lit (σ := s) (show 0 < B by omega))
    have no := Lax808846Proofs.Reasoning.Run.ite_false (c := shortTerms) (cond.trans (congrArg some (by simp [hit]))) zero
    exact ⟨_,no.mono (by change 26+2 ≤ _;omega),by simp [shortCandidate,ok]⟩
theorem short_item_native {B cap i j l : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w) (lim : ShortLimits B cap p w)
    (first : s.vars "firstPos"=i) (second : s.vars "secondPos"=j) (length : s.vars "copyLen"=l)
    (ifit : i ≤ w.length) (jfit : j ≤ w.length) (lfit : l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B shortItem s t (shortTime p) ∧ t.vars "shortOK"=(shortCandidate (directBranchIndices p w) i j l).toNat := by
  obtain ⟨u,inputs,coords⟩ := short_slots_native p w s data lim first second length ifit jfit lfit
  have ud := data.frame inputs (by decide)
  obtain ⟨v,lce,common⟩ := lce_native w u nativeNames i j ifit jfit coords.left coords.right (ud.query lim coords.len coords.stride) ud.suffixes
  have prep := inputs.seq lce
  obtain ⟨t,test,out⟩ := test_copies_native p w v (ud.frame lce (by decide)) lim ((lce.frame_var _ (by decide)).trans coords.first)
    ((lce.frame_var _ (by decide)).trans coords.gap) ((prep.frame_var _ (by decide)).trans second) ((lce.frame_var _ (by decide)).trans coords.stop)
    ((prep.frame_var _ (by decide)).trans length) common ifit jfit lfit
  exact ⟨t,(inputs.seq (lce.seq test)).mono (by unfold shortTime;omega),out⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.DisjunctionScan
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem scan_answers_native {B n K : ℕ} (idx limit acc output : String) (body : Com) (P : Env → Prop) (s : Env)
    (f : Fin n → Bool) (small : n < B) (one : 1 < B) (ci : idx≠acc) (li : limit≠idx) (la : limit≠acc)
    (keepI : idx∉body.wvars) (keepL : limit∉body.wvars) (keepA : acc∉body.wvars) (input : P s) (length : s.vars limit=n)
    (set : ∀ u,P u → ∀ name,name=idx ∨ name=acc → ∀ v,P (u.setVar name v))
    (item : ∀ i : Fin n,∀ u,P u → u.vars idx=i.val →
      ∃ t,Lax808846Proofs.Reasoning.Run B body u t K ∧ P t ∧ t.vars output=(f i).toNat) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (scanAnswers idx limit acc output body) s t ((K+12)*n+8) ∧ P t ∧
      t.vars acc=((List.finRange n).any f).toNat := by
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := acc) (evalB_lit (σ := s) (show 0 < B by omega))
  let a := s.setVar acc 0
  obtain ⟨t,loop,p,val⟩ := weighted_disjunction idx limit acc output body P a false f (fun _ => K) small one
    ci li la keepI keepL keepA (set _ input _ (Or.inr rfl) _) (by simpa [a,Env.setVar,la] using length) (by simp [a]) set item
  have cost : (∑ _i ∈ Finset.range n,(K+12))=(K+12)*n := by simp [Nat.mul_comm]
  exact ⟨t,(reset.seq loop).mono (by change 2+(_+6) ≤ _;rw [cost];omega),p,by simpa using val⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ShortBranchScan
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Repetition.IndexRAM
variable {q : ℕ}
theorem length_scan_native {B cap i j : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w)
    (lim : ShortLimits B cap p w) (first : s.vars "firstPos"=i) (second : s.vars "secondPos"=j) (ifit : i ≤ w.length) (jfit : j ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B lengthScan s t (lengthTime p w.length) ∧
      t.vars "lengthHit"=((List.range (w.length+1)).any (fun l => shortCandidate (directBranchIndices p w) i j l)).toNat := by
  let P (v : Env) := ShortData v cap p w ∧ v.vars "firstPos"=i ∧ v.vars "secondPos"=j
  let f : ℕ → Bool := fun l => shortCandidate (directBranchIndices p w) i j l
  have nf := lim.text
  obtain ⟨t,go,_,result⟩ := scan_answers_native (B := B) (K := shortTime p) "copyLen" "shortN" "lengthHit" "shortOK" shortItem P s
    (fun k : Fin (w.length+1) => f k.val) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨data,first,second⟩ data.total
    (fun v h name eq value => by rcases eq with rfl|rfl <;> exact ⟨h.1.set _ _ (by decide),by simp [h.2.1],by simp [h.2.2]⟩)
    (fun k v h atK => by
      have kfit : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
      obtain ⟨t,run,res⟩ := short_item_native p w v h.1 lim h.2.1 h.2.2 atK ifit jfit kfit
      exact ⟨t,run,⟨h.1.frame run (by decide),(run.frame_var _ (by decide)).trans h.2.1,(run.frame_var _ (by decide)).trans h.2.2⟩,res⟩)
  exact ⟨t,go,by rw [fin_any_range] at result;exact result⟩
theorem second_scan_native {B cap i : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w)
    (lim : ShortLimits B cap p w) (first : s.vars "firstPos"=i) (ifit : i ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B secondScan s t (secondTime p w.length) ∧
      t.vars "secondHit"=((List.range (w.length+1)).any (fun j => (List.range (w.length+1)).any (fun l => shortCandidate (directBranchIndices p w) i j l))).toNat := by
  let P (v : Env) := ShortData v cap p w ∧ v.vars "firstPos"=i
  let f : ℕ → Bool := fun j => (List.range (w.length+1)).any (fun l => shortCandidate (directBranchIndices p w) i j l)
  have nf := lim.text
  obtain ⟨t,go,_,result⟩ := scan_answers_native (B := B) (K := lengthTime p w.length) "secondPos" "shortN" "secondHit" "lengthHit" lengthScan P s
    (fun k : Fin (w.length+1) => f k.val) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨data,first⟩ data.total
    (fun v h name eq value => by rcases eq with rfl|rfl <;> exact ⟨h.1.set _ _ (by decide),by simp [h.2]⟩)
    (fun k v h atK => by
      have kfit : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
      obtain ⟨t,run,res⟩ := length_scan_native p w v h.1 lim h.2 atK ifit kfit
      exact ⟨t,run,⟨h.1.frame run (by decide),(run.frame_var _ (by decide)).trans h.2⟩,res⟩)
  exact ⟨t,go,by rw [fin_any_range] at result;exact result⟩
theorem first_scan_native {B cap  : ℕ} (p : Branch q) (w : Word q) (s : Env) (data : ShortData s cap p w)
    (lim : ShortLimits B cap p w) :
    ∃ t,Lax808846Proofs.Reasoning.Run B shortScan s t (shortScanTime p w.length) ∧
      t.vars "shortDecision"=(shortMatcher (directBranchIndices p w)).toNat := by
  let P (v : Env) := ShortData v cap p w
  let f : ℕ → Bool := fun i => (List.range (w.length+1)).any (fun j => (List.range (w.length+1)).any (fun l => shortCandidate (directBranchIndices p w) i j l))
  have nf := lim.text
  obtain ⟨t,go,_,result⟩ := scan_answers_native (B := B) (K := secondTime p w.length) "firstPos" "shortN" "shortDecision" "secondHit" secondScan P s
    (fun k : Fin (w.length+1) => f k.val) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) data data.total
    (fun v h name eq value => by rcases eq with rfl|rfl <;> exact h.set _ _ (by decide))
    (fun k v h atK => by
      have kfit : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
      obtain ⟨t,run,res⟩ := second_scan_native p w v h lim atK kfit
      exact ⟨t,run,h.frame run (by decide),res⟩)
  exact ⟨t,go,by rw [fin_any_range] at result;exact result⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.ShortJobMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Functional Repetition.IndexRAM
variable {q : ℕ}
theorem short_prepare_native {B base cap : ℕ} (p : Branch q) (w : Word q) (s : Env) (d : InstallationData s w cap)
    (packet : JobAt s base (shortJob p)) (ptr : s.vars "patternPtr"=firstOffset base)
    (suffix : SuffixTables s w nativeNames) (powers : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (lim : ∀ r∈[p.first,p.copy,p.last,p.middle],JobTableLimit B cap w.length r) (qf : q < B) (fit : nextOffset base (shortJob p) < B)
    (nfit : w.length+2 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (shortPrepare q) s t (shortPrepareTime p w.length) ∧ ShortData t cap p w := by
  let j := shortJob p
  obtain ⟨v,three,ports,mid⟩ := install_job_native j w s d packet ptr (fun r hr => lim r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢;exact hr.elim Or.inl (fun z => Or.inr (z.elim Or.inl (fun e => Or.inr (Or.inl e)))))) qf fit
  have dv := d.frame three (by change preserves (installJob 0) ["textSize"] ["letters","logs"]=true;decide)
  have pv := packet.middle.copy (three.frame_arr _ (by change "returnWords"∉(installJob 0).warrs;decide))
  have mc := lim p.middle (by simp)
  obtain ⟨z,four,c,_⟩ := install_native p.middle w v cPort cport_names (by decide) (by decide) pv mid dv.length dv.text dv.logs mc.1 qf fit
    (fun k => mc.2.trans (dv.room k))
  have dz := dv.frame four (by change preserves (installPort 0 cPort) ["textSize"] ["letters","logs"]=true;decide)
  have origin := Lax808846Proofs.Reasoning.Run.assign (x := "origin") (evalB_lit (σ := z) (show 0 < B by omega))
  let u := z.setVar "origin" 0
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "count") (evalB_lit (σ := u) (show 2 < B by omega))
  let a := u.setVar "count" 2
  have n := read_scalar (show a.vars "textSize"=w.length by simpa [a,u] using dz.length) (show w.length < B by omega)
  have sn := Lax808846Proofs.Reasoning.Run.assign (x := "shortN") (evalB_bin (op := .add) n (evalB_lit (show 1 < B by omega)) (show w.length+1 < B by omega))
  let t := a.setVar "shortN" (w.length+1)
  have ini := origin.seq (count.seq sn)
  have last := four.seq ini
  have all := three.seq last
  have current : InstallationData t w cap := dz.frame ini (by decide)
  have keep {r : Reg q} (port : PatternPort) (ix : Indexed v r w port) (hf : independentPorts port cPort=true)
      (reg : port.width∉shortInit.wvars) : Indexed t r w port :=
    (ix.after_install four hf).copy (ini.frame_var _ reg) (fun k _ => ini.frame_arr _ (by simp [shortInit,Com.warrs]))
  have sx := table_frame suffix all (by change preserves (shortPrepare 0) [] (suffixBanks nativeNames)=true;decide)
  exact ⟨t,all.mono (by change _+(_+(2+(2+4))) ≤ _;unfold shortPrepareTime;dsimp only [j];omega),
    ⟨⟨⟨keep xPort ports.first (by decide) (by decide),keep yPort ports.middle (by decide) (by decide),keep zPort ports.last (by decide) (by decide)⟩,
      current.length,by simp [t,a,u],by simp [t,a,u],current.logs,current.room⟩,
     c.copy (ini.frame_var _ (by decide)) (fun k _ => ini.frame_arr _ (by simp [shortInit,Com.warrs])),sx,
     powers.copy (all.frame_arr _ (by change "powers"∉(shortPrepare 0).warrs;decide)),by simp [t]⟩⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MirrorTextIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM Automata.MatrixRAM
theorem move_window {n : ℕ} {s t : Env} {a b : String} {values : Fin n → ℕ} (h : Window s a n values) (eq : t.arrs b=s.arrs a) :
    Window t b n values := ⟨by rw [eq];exact h.size,fun i => by rw [eq];exact h.get i⟩
theorem move_rows {n k : ℕ} {s t : Env} {a b : String} {values : ℕ → Fin n → ℕ} (h : Rows s a values k)
    (eq : t.arrs b=s.arrs a) : Rows t b values k := fun j jf i => by rw [eq];exact h j jf i
theorem renamed_suffix_tables {q : ℕ} {w : Word q} {s : Env} (idx : SuffixTables s w nativeNames) : SuffixTables (Rename.env mirrorBank s) w mirrorNames := by
  have cells (x y : String) (eq : mirrorBank.symm x=y) : (Rename.env mirrorBank s).arrs x=s.arrs y := congrArg s.arrs eq
  exact ⟨move_window idx.rank (cells _ _ (by decide)),move_window idx.order (cells _ _ (by decide)),
    move_rows idx.heightMin (cells _ _ (by decide)),move_rows idx.rankMin (cells _ _ (by decide))⟩
theorem mirror_text_native {B q : ℕ} (w : Word q) (s : Env) (raw : Window s "gapText" w.length (fun i => w[i.val].val))
    (len : s.vars "length"=w.length) (lim : IndexLimits B q w.length) (space : ∀ k,indexSpace q w.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (mirrorText q) s t (12*w.length+8+indexCost q w.length) ∧ SuffixTables t w mirrorNames ∧
      QuerySpace B w.length t ∧ Window t "logs" (logCapacity w.length) (fun i => i.val.log2) := by
  have fit := lim.keys
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "alphabetPlusOne") (evalB_lit (σ := s) (show q+1 < B by omega))
  let a := s.setVar "alphabetPlusOne" (q+1)
  obtain ⟨u,copy,letters⟩ := copy_range (B := B) (dstName := "mirrorLetters") (by decide) (raw.setVar "alphabetPlusOne" (q+1))
    (fun i => (w[i.val]).isLt.trans (by omega)) (show a.vars "length"=w.length by simpa [a] using len) (by omega)
    (by change w.length ≤ (s.arrs "mirrorLetters").length;have x := space "mirrorLetters";unfold indexSpace at x;omega)
  have prepared := first.seq copy
  let v := Rename.env mirrorBank.symm u
  have arr : v.arrs "letters"=u.arrs "mirrorLetters" := congrArg u.arrs (by decide : mirrorBank "letters"="mirrorLetters")
  have actual : Window v "letters" w.length (fun i => w[i.val].val) := move_window letters arr
  obtain ⟨z,build,idx,qs,logs⟩ := prepare_index_native w v actual ((prepared.frame_var _ (by change "length"∉(Com.seq (.assign "alphabetPlusOne" (.lit 0)) (copyRange "gapText" "mirrorLetters")).wvars;decide)).trans len)
    ((copy.frame_var _ (by decide)).trans (show a.vars "alphabetPlusOne"=q+1 by simp [a])) lim
    (fun k => by change indexSpace q w.length ≤ (u.arrs (mirrorBank k)).length;rw [array_length prepared];exact space _)
  have last := Rename.run mirrorBank build
  have logeq : (Rename.env mirrorBank z).arrs "logs"=z.arrs "logs" := congrArg z.arrs (by decide : mirrorBank.symm "logs"="logs")
  have poweq : (Rename.env mirrorBank z).arrs "powers"=z.arrs "powers" := congrArg z.arrs (by decide : mirrorBank.symm "powers"="powers")
  exact ⟨_,(first.seq (copy.seq last)).mono (by change 2+(_+_) ≤ _;omega),renamed_suffix_tables idx,qs.copy rfl rfl logeq poweq,logs.copy logeq⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.BitMaskMachine
section
namespace BackreferenceMatching.Automata.ResidualMask.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine MatrixRAM
theorem read_bit_native {B u i : ℕ} {s : Env} {word index : Lax808846Proofs.Imp.Expr} (val : word.evalB B s=some u)
    (shift : index.evalB B s=some i) (one : 1 < B) : (readBit word index).evalB B s=some (u.testBit i).toNat := by
  have high := evalB_bin (op := .shiftr) val shift ((Nat.div_le_self _ _).trans_lt (Lax808846Proofs.Imp.Expr.lt_of_evalB val))
  have eq : (u/2^i)&&&1=(u.testBit i).toNat := by rw [Nat.and_one_is_mod,Nat.toNat_testBit]
  exact (evalB_bin (op := .and) high (evalB_lit one) (show (u/2^i)&&&1 < B by rw [eq];exact bool_word _ one)).trans (congrArg some eq)
theorem unpack_native {B d u : ℕ} (s : Env) (width : s.vars "length"=d) (input : s.vars "maskIn"=u)
    (df : d < B) (uf : u < B) (one : 1 < B) (room : d ≤ (s.arrs "maskDigits").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B unpack s t (15*d+6) ∧ Window t "maskDigits" d (fun i => (u.testBit i.val).toNat) := by
  exact map_native "maskDigits" _ _ width df room (fun i t idx eq => read_bit_native
    (read_scalar ((eq.scalar _ (by decide)).trans input) uf) (read_scalar idx (i.isLt.trans df)) one)
def lastBits (d k : ℕ) (f : ℕ → Bool) := pack k (fun j => f (d-k+j))
theorem last_bits_step {d k : ℕ} (f : ℕ → Bool) (live : k < d) :
    lastBits d (k+1) f=lastBits d k f+lastBits d k f+(f (d-(k+1))).toNat := by
  unfold lastBits
  rw [pack,Nat.bit_val]
  simp only [Nat.add_zero,show (fun j => f (d-(k+1)+(j+1)))=(fun j => f (d-k+j)) by funext j;congr 1;omega,Nat.two_mul]
theorem pack_native {B d : ℕ} (bank : String) (s : Env) (f : ℕ → Bool) (width : s.vars "dim"=d)
    (data : Window s bank d (fun i => (f i.val).toNat)) (df : d < B) (power : 2^d < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (packCode bank) s t (20*d+8) ∧ t.vars "maskOut"=pack d f := by
  have one : 1 < B := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) power
  have fits (k : ℕ) (bound : k ≤ d) : lastBits d k f < B :=
    lt_trans (pack_bound _ _) ((Nat.pow_le_pow_right (by decide) bound).trans_lt power)
  let I k (v : Env) := v.vars "packStep"=k ∧ v.vars "dim"=d ∧ v.vars "maskOut"=lastBits d k f ∧
    Window v bank d (fun i => (f i.val).toNat)
  let a := s.setVar "maskOut" 0
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "maskOut") (evalB_lit (σ := s) (show 0 < B by omega))
  have init : I 0 (a.setVar "packStep" 0) := ⟨by simp,by simpa [a] using width,by simp [a,lastBits,pack],(data.setVar "maskOut" 0).setVar ..⟩
  have item k (live : k < d) v (inv : I k v) :
      ∃ t,Lax808846Proofs.Reasoning.Run B (packItem bank) v t 12 ∧ t.vars "packStep"=k ∧ I (k+1) (t.setVar "packStep" (k+1)) := by
    obtain ⟨idx,dim,old,row⟩ := inv
    let i : Fin d := ⟨d-(k+1),by omega⟩
    have ptr := evalB_bin (op := .sub) (read_scalar dim df) (evalB_bin (op := .add) (read_scalar idx (live.trans df))
      (evalB_lit one) (show k+1 < B by omega)) (show d-(k+1) < B by omega)
    have digit := evalB_get ptr (row.get i) (bool_word _ one)
    have next := last_bits_step f live
    have lim : lastBits d (k+1) f < B := fits (k+1) live
    have expanded : lastBits d k f+lastBits d k f+(f (d-(k+1))).toNat < B := next ▸ lim
    have mid := (Nat.le_add_right (lastBits d k f+lastBits d k f) (f (d-(k+1))).toNat).trans_lt expanded
    have x := read_scalar old (fits k live.le)
    have add := evalB_bin (op := .add) (evalB_bin (op := .add) x x mid) digit
      (show lastBits d k f+lastBits d k f+(f i.val).toNat < B by rw [←next];exact lim)
    have run := Lax808846Proofs.Reasoning.Run.assign (x := "maskOut") add
    exact ⟨_,run.mono (by change 1+(.add (.add (.var "maskOut") (.var "maskOut")) (.get "" packIndex) : Lax808846Proofs.Imp.Expr).size ≤ 12;decide),
      by simpa using idx,by simp,by simpa using dim,by simpa [i] using next.symm,
      (row.setVar _ _).setVar ..⟩
  obtain ⟨t,run,_,_,result,_⟩ := for_range "packStep" "dim" (packItem bank) I df (fun _ _ h => ⟨h.1,h.2.1⟩) item a init
  exact ⟨t,(zero.seq run).mono (by change 2+((12+8)*d+6) ≤ _;omega),by simpa [lastBits] using result⟩
end BackreferenceMatching.Automata.ResidualMask.Native
end

-- BackreferenceMatching.PreimageMachine
section
namespace BackreferenceMatching.Automata.ResidualMask.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine MatrixRAM
theorem apply_mask_native {B d u : ℕ} (bank : String) (A : BitMatrix d) (s : Env) (matrix : Square s bank 0 A)
    (dim : s.vars "dim"=d) (mask : s.vars "maskIn"=u) (uf : u < B) (df : d < B) (power : 2^d < B) (cells : d*d < B)
    (safe : bank≠"maskDigits" ∧ bank≠"imageDigits") (space : d ≤ (s.arrs "maskDigits").length)
    (output : d ≤ (s.arrs "imageDigits").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (applyMask bank) s t ((21*d+54)*d+24) ∧ t.vars "maskOut"=(preimage A u).val := by
  have one := lt_of_le_of_lt (Nat.one_le_pow d 2 (by decide)) power
  let a := s.setVar "length" d
  have width := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar dim df)
  obtain ⟨v,get,digits⟩ := unpack_native a (by simp [a]) (by simpa [a] using mask) df uf one space
  have prep := width.seq get
  let last := fun i : Fin d => u.testBit i.val
  obtain ⟨z,image,vector⟩ := terminal_image_native v bank "maskDigits" "imageDigits" A last safe.2 (by decide)
    ((prep.frame_var _ (by decide)).trans dim) (matrix.copy (prep.frame_arr _ (by change bank∉["maskDigits"];simp [safe.1])))
    digits df cells one (by rw [array_length prep];exact output)
  let fn := fun i : ℕ => if h : i < d then terminalAt A last ⟨i,h⟩ else false
  have ready : Window z "imageDigits" d (fun i => (fn i.val).toNat) := vector.map (fun i => by simp [fn,i.isLt])
  have keep : "dim"∉(imageCode bank "maskDigits" "imageDigits").wvars := by change "dim"∉(imageCode "" "" "").wvars;decide
  obtain ⟨t,pack,number⟩ := pack_native "imageDigits" z fn ((image.frame_var _ keep).trans ((prep.frame_var _ (by decide)).trans dim)) ready df power
  exact ⟨t,(width.seq (get.seq (image.seq pack))).mono (by change 2+(15*d+6+((21*d+19)*d+6+(20*d+8))) ≤ _;simp only [Nat.add_mul];omega),number⟩
end BackreferenceMatching.Automata.ResidualMask.Native
end

-- BackreferenceMatching.LceDecorationCompare
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {q m : ℕ}
theorem split_slice {α : Type} (w : List α) (i a b : ℕ) :
    slice w i (a+b)=slice w i a++slice w (i+a) b := by
  simp [slice,List.take_add,List.drop_drop,Nat.add_comm]
private theorem one_slice {α : Type} (w : List α) (i : ℕ) (j : α) (h : (w.drop i).head?=some j) : slice w i 1=[j] := by
  unfold slice
  cases eq : w.drop i with
  | nil => simp [eq] at h
  | cons x t => simp [eq] at h; simp [h]
theorem lce_disagreement (w : Word q) {i j : ℕ} (fi : i ≤ w.length) (fj : j ≤ w.length) :
    let k := rankLCE w i j
    let a := w.drop (i+k)
    let b := w.drop (j+k)
    a=[] ∨ b=[] ∨ a.head?≠b.head? := by
  intro k a b
  by_contra! fail
  obtain ⟨first,second,same⟩ := fail
  obtain ⟨x,l,left⟩ := List.exists_cons_of_ne_nil first
  obtain ⟨y,r,right⟩ := List.exists_cons_of_ne_nil second
  have eq : x=y := by simpa [left,right] using same
  have ha : (w.drop (i+k)).head?=some x := by change a.head?=_;rw [left];rfl
  have hb : (w.drop (j+k)).head?=some x := by change b.head?=_;rw [right,eq];rfl
  have ai : i+k < w.length := by have ln := congrArg List.length left; simp [a] at ln;omega
  have bj : j+k < w.length := by have ln := congrArg List.length right; simp [b] at ln;omega
  have longest := rank_lce_correct w i j fi fj
  have h := longest.1.2.2
  have larger : Common w i j (k+1) := ⟨by omega,by omega,by rw [split_slice w i k 1,split_slice w j k 1,h,one_slice w _ x ha,one_slice w _ x hb]⟩
  have absurd := longest.2 _ larger
  change k+1 ≤ k at absurd
  omega
theorem heads_take {α : Type} (a b : List α) (n : ℕ) (split : a=[] ∨ b=[] ∨ a.head?≠b.head?) :
    a.take n=[] ∨ b.take n=[] ∨ (a.take n).head?≠(b.take n).head? := by
  cases n with
  | zero => simp
  | succ n => cases a <;> cases b <;> simp_all
/-- Comparing an arbitrary terminal mask at the pattern occurrence to a
real suffix uses the ordinary LCE and the history-rank row at its endpoint. -/
theorem candidate_less (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) {i j l : ℕ} (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    let k := min l (rankLCE w i j)
    let a := slice w (i+k) (l-k)
    let b := slice w (j+k) (l-k)
    let t := slice w i l
    let v := back δ a u
    let v' := back δ (w.drop (j+k)) z
    let first := back δ t u
    let second := back δ (w.drop j) z
    let rank := priority δ (w.take (i+k))
    weave δ t u < ((weave δ (w.drop j) z).take (2*l+1)) ↔
      first < second ∨ (first=second ∧ rank v < rank v') ∨ (v=v' ∧ nextCode a < nextCode b) := by
  intro k a b t v v' first second rank
  let h := slice w i k
  have kl : k ≤ l := Nat.min_le_left .. 
  have orig := rank_lce_correct w i j (by omega) jfit
  have common := orig.1.shorten (Nat.min_le_right l _)
  have ht : slice w j k=h := common.2.2.symm
  have firstPart : t=h++a := by change slice w i l=_;simpa only [Nat.add_sub_of_le kl] using split_slice w i k (l-k)
  have secondPart : (w.drop j).take l=h++b := by
    change slice w j l=_;simpa only [Nat.add_sub_of_le kl,ht] using split_slice w j k (l-k)
  let tail := back δ ((w.drop j).drop l) z
  have rightRem : back δ b tail=v' := by
    have glue : b++((w.drop j).drop l)=w.drop (j+k) := by
      unfold b slice
      simpa only [List.drop_drop,show j+k+(l-k)=j+l by omega] using List.take_append_drop (l-k) (w.drop (j+k))
    change back δ b (back δ _ z)=_
    rw [←back_append,glue]
  have secondRoot : back δ h v'=second := by
    rw [←ht]
    change back δ ((w.drop j).take k) (back δ (w.drop (j+k)) z)=_
    have glue : (w.drop j).take k++w.drop (j+k)=w.drop j := by rw [←List.drop_drop,List.take_append_drop]
    rw [←back_append,glue]
  have firstRoot : back δ h v=first := by change back δ h (back δ a u)=back δ t u;rw [←back_append,firstPart]
  have pref : w.take i++h=w.take (i+k) := by simp [h,slice,List.take_add]
  have split : a=[] ∨ b=[] ∨ a.head?≠b.head? := by
    by_cases cutoff : k=l
    · left; simp [a,cutoff,slice]
    · have full : rankLCE w i j=k := by dsimp [k] at cutoff ⊢;omega
      have div := lce_disagreement w (i := i) (j := j) (by omega) jfit
      rw [full] at div
      exact heads_take _ _ _ div
  rw [weave_take,secondPart,firstPart]
  have cmp := virtual_suffix_order δ (w.take i) h a b u tail split
  simpa only [rightRem,firstRoot,secondRoot,pref,v,first,second,rank,tail] using cmp
end BackreferenceMatching.SubstringIndex.BoundaryHistory
end

-- BackreferenceMatching.DecoratedSearchKey
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
variable {m q : ℕ}
theorem candidate_equal (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) {i j l : ℕ} (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    (weave δ (w.drop j) z).take (2*l+1)=weave δ (slice w i l) u ↔
      l ≤ rankLCE w i j ∧ back δ (w.drop (j+l)) z=u := by
  let t := slice w i l
  have size : t.length=l := by simp [t,slice];omega
  have longest := rank_lce_correct w i j (by omega) jfit
  have eqLen : (w.drop j).take l=t ↔ l ≤ rankLCE w i j := by
    constructor
    · intro eq
      have len := congrArg List.length eq
      simp only [List.length_take,List.length_drop,size] at len
      exact longest.2 l ⟨ifit,by omega,eq.symm⟩
    · intro smaller;exact (longest.1.shorten smaller).2.2.symm
  have spec := virtual_prefix_iff δ (w.drop j) t u z
  rw [prefix_take_iff,weave_length,size,eqLen,List.drop_drop] at spec
  exact spec
noncomputable def evenOrder (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) (i j l : ℕ) : Bool × Bool :=
  let k := min l (rankLCE w i j)
  let a := slice w (i+k) (l-k)
  let b := slice w (j+k) (l-k)
  let start := back δ (slice w i l) u
  let actual := back δ (w.drop j) z
  let v := back δ a u
  let v' := back δ (w.drop (j+k)) z
  let row := priority δ (w.take (i+k))
  (decide (start < actual ∨ (start=actual ∧ row v < row v') ∨ (v=v' ∧ nextCode a < nextCode b)),
   decide (l ≤ rankLCE w i j ∧ back δ (w.drop (j+l)) z=u))
theorem even_order_correct (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) {i j l : ℕ} (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    let pat := weave δ (slice w i l) u
    let actual := ((weave δ (w.drop j) z).take (2*l+1))
    evenOrder δ w z u i j l=(decide (pat < actual),decide (actual=pat)) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa only [evenOrder,decide_eq_true_eq] using (candidate_less δ w z u ifit jfit).symm
  · apply Bool.eq_iff_iff.mpr
    simpa only [evenOrder,decide_eq_true_eq] using (candidate_equal δ w z u ifit jfit).symm
private theorem head_compare {u v : List ℕ} {a b : ℕ} (x : u.head?=some a) (y : v.head?=some b) (lt : a < b) : u < v := by
  cases u <;> cases v <;> simp_all [List.cons_lt_cons_iff]
noncomputable def suffixOrder (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) (i l raw : ℕ) :=
  if raw=2*w.length+1 then (false,false) else if raw%2=0 then evenOrder δ w z u i (raw/2) l else (true,false)
theorem suffix_order_correct (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) {i l raw : ℕ} (fit : i+l ≤ w.length)
    (rf : raw ≤ 2*w.length+1) :
    let pat := weave δ (slice w i l) u
    let actual := (((decorate δ w z).drop raw).map Fin.val).take pat.length
    suffixOrder δ w z u i l raw=(decide (pat < actual),decide (actual=pat)) := by
  intro pat actual
  let t := slice w i l
  have tlen : t.length=l := by simp [t,slice];omega
  have plen : pat.length=2*l+1 := by simpa [pat,t] using (weave_length δ t u).trans (congrArg (fun x => 2*x+1) tlen)
  have patHead : pat.head?=some (back δ t u).val := weave_head ..
  have pnon : pat≠[] := by intro h;rw [h] at plen;simp at plen
  by_cases endAt : raw=2*w.length+1
  · have empty : actual=[] := by
      have e : raw=(decorate δ w z).length := endAt.trans (decorate_length ..).symm
      simp [actual,e]
    simp [suffixOrder,endAt,empty,pnon,Ne.symm pnon]
  · by_cases even : raw%2=0
    · have eq : raw=2*(raw/2) := by omega
      have jf : raw/2 ≤ w.length := by omega
      have orig : (decorate δ w z).drop raw=decorate δ (w.drop (raw/2)) z :=
        (congrArg (fun h => (decorate δ w z).drop h) eq).trans (drop_boundary δ w z jf)
      simpa only [suffixOrder,if_neg endAt,if_pos even,actual,orig,decorate_values,plen,pat] using even_order_correct δ w z u fit jf
    · have jf : raw/2 < w.length := by omega
      have eq : raw=2*(raw/2)+1 := by omega
      obtain ⟨a,head⟩ := after_boundary δ w z jf
      rw [←eq] at head
      have target : actual.head?=some (m+a.val) := by
        change (((decorate δ w z).drop raw).map Fin.val |>.take pat.length).head?=_
        rw [plen]
        cases part : (decorate δ w z).drop raw with
        | nil => simp [part] at head
        | cons v vs =>
          have ident : v=letter a := by simpa [part] using head
          simp [ident,letter]
      have lt : pat < actual := head_compare patHead target (by have := (back δ t u).isLt;omega)
      simp [suffixOrder,endAt,even,lt,lt.ne']
end BackreferenceMatching.SubstringIndex.BoundaryHistory
end

-- BackreferenceMatching.SegmentMaskMachine
section
namespace BackreferenceMatching.Automata.ResidualMask.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine MatrixRAM
open SubstringIndex SubstringIndex.BoundaryHistory
variable {q : ℕ}
structure MaskView (s : Env) (r : Reg q) (w : Word q) : Prop where
  index : Indexed s r w zPort
  text : s.vars "textSize"=w.length
  logarithms : Window s "logs" (logCapacity w.length) (fun i => i.val.log2)
  scratch : ∀ bank,(positions r).length*(positions r).length+(positions r).length ≤ (s.arrs bank).length
abbrev MaskSafe (c : Com) := "widthZ"∉c.wvars ∧ "textSize"∉c.wvars ∧ "logs"∉c.warrs ∧
  "unitZ"∉c.warrs ∧ "matrixLettersZ"∉c.warrs ∧ "rangeLeftZ"∉c.warrs ∧ "rangeRightZ"∉c.warrs ∧ "nullZ"∉c.warrs
theorem MaskView.after {B K : ℕ} {r : Reg q} {w : Word q} {s t : Env} {c : Com} (data : MaskView s r w)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : MaskSafe c) : MaskView t r w := by
  obtain ⟨width,length,logs,unit,letters,left,right,nulls⟩ := safe
  refine ⟨data.index.copy (run.frame_var _ width) ?_,(run.frame_var _ length).trans data.text,
    data.logarithms.copy (run.frame_arr _ logs),fun bank => by rw [array_length run];exact data.scratch bank⟩
  intro bank h
  change bank∈["unitZ","matrixLettersZ","rangeLeftZ","rangeRightZ","nullZ"] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> apply run.frame_arr <;> assumption
theorem segment_value (r : Reg q) (w : Word q) (i l : ℕ) (u : Fin (2^(positions r).length)) :
    preimage ((directIndex r w).fetch i l) u.val=back (letterMask r) (slice w i l) u := by
  unfold letterMask
  rw [block]
  congr 1
  simp [directIndex,RangeProduct.product,slice,List.map_take,List.map_drop]
theorem segment_mask_native {B a b : ℕ} (r : Reg q) (w : Word q) (u : Fin (2^(positions r).length)) (s : Env)
    (data : MaskView s r w) (lim : TableLimits B w.length (positions r).length) (power : 2^(positions r).length < B)
    (start : s.vars "maskA"=a) (stop : s.vars "maskB"=b) (mask : s.vars "maskIn"=u.val) (order : a ≤ b) (fit : b ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B segmentMask s t (segmentTime (positions r).length) ∧
      t.vars "maskOut"=(back (letterMask r) (slice w a (b-a)) u).val := by
  let d := (positions r).length
  obtain ⟨v,fetch,mat⟩ := fetch_native r w zPort "maskA" "maskB" "maskMatrix" s data.index data.text data.logarithms lim start stop
    order fit (by decide) (by decide) (by decide) (by decide) (by have h := data.scratch "maskMatrix";omega)
  let a' := v.setVar "dim" d
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "dim") (read_scalar ((fetch.frame_var _ (by decide)).trans data.index.width) lim.dim)
  have prep := fetch.seq set
  have vi : MaskView a' r w := data.after prep (by decide)
  obtain ⟨t,run,result⟩ := apply_mask_native "maskMatrix" _ a' (mat.copy rfl) (by simp [a',d]) ((prep.frame_var _ (by decide)).trans mask)
    (u.isLt.trans power) lim.dim power lim.square (by decide)
    (by have h := vi.scratch "maskDigits";omega) (by have h := vi.scratch "imageDigits";omega)
  exact ⟨t,(fetch.seq (set.seq run)).mono (by dsimp [segmentTime];omega),by rwa [segment_value] at result⟩
end BackreferenceMatching.Automata.ResidualMask.Native
end

-- BackreferenceMatching.ProbeLetters
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
def charCode (w : Word q) (i : ℕ) := (w[i]?).elim 0 (fun a => a.val+1)
theorem next_slice (w : Word q) (i len : ℕ) :
    nextCode (slice w i len)=if len=0 then 0 else charCode w i := by
  cases len with
  | zero => simp [slice,nextCode]
  | succ len =>
    have h : (w.drop i)[0]?=w[i]? := by simp [List.getElem?_drop]
    rw [charCode,←h]
    cases e : w.drop i <;> simp [slice,e,nextCode]
theorem chars_native {B : ℕ} (w : Word q) (s : Env) (len : s.vars "length"=w.length)
    (raw : Window s "gapText" w.length (fun i => w[i.val].val)) (nf : w.length < B) (qf : q < B) (one : 1 < B)
    (space : w.length+1 ≤ (s.arrs "cmpLetters").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B paddedChars s t (14*w.length+9) ∧ Window t "cmpLetters" (w.length+1) (fun i => charCode w i.val) := by
  have get := (ReadAt.index (dst := "cmpLetters") nf).get (idx := id) raw (by decide) (fun i => w[i.val].isLt.trans qf)
  have add := ReadAt.bin .add get (ReadAt.lit 1 one) (fun i => show w[i.val].val+1 < B from lt_of_le_of_lt w[i.val].isLt qf)
  obtain ⟨v,map,written⟩ := map_native "cmpLetters" _ _ len nf (by omega) add
  have cap : w.length < (v.arrs "cmpLetters").length := by rw [array_length map];omega
  have put := Lax808846Proofs.Reasoning.Run.store (a := "cmpLetters") (read_scalar ((map.frame_var _ (by decide)).trans len) nf)
    (evalB_lit (show 0 < B by omega)) cap
  have go := map.seq put
  refine ⟨_,go.mono (by change 14*w.length+6+3 ≤ _;omega),by rw [array_length go];exact space,?_⟩
  intro i
  change ((v.arrs "cmpLetters").set w.length 0)[i.val]?=_
  by_cases last : w.length=i.val
  · rw [←last,List.getElem?_set_self cap];simp [charCode]
  · have live : i.val < w.length := by have := i.isLt;omega
    rw [List.getElem?_set_ne last]
    simpa [charCode,List.getElem?_eq_getElem live] using written.get ⟨i.val,live⟩
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.OrdinalHistogramMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- For every key, one plus the histogram prefix before its bucket is its ordinal. -/
theorem histogram_ordinals_native {B m radix : ℕ} (s : Env) (key : Fin m → ℕ) (legal : ∀ i,key i < radix)
    (width : s.vars "length"=m) (range : s.vars "radix"=radix) (mf : m < B) (rf : radix < B) (one : 1 < B)
    (keys : Window s "tag" m key) (hist : radix ≤ (s.arrs "hist").length) (result : m ≤ (s.arrs "prNext").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B histogramOrdinals s t (29*radix+31*m+26) ∧ Window t "prNext" m (ordinal key) := by
  obtain ⟨v,clear,zero⟩ := clear_native B radix s rf range hist
  obtain ⟨u,count,bins⟩ := count_native key legal mf rf v ((clear.frame_var _ (by decide)).trans width)
    (keys.copy (clear.frame_arr _ (by decide))) zero
  have init := clear.seq count
  obtain ⟨z,offset,prefixes⟩ := offsets_native key mf rf u ((init.frame_var _ (by decide)).trans range) bins
  have prep := init.seq offset
  let ptr (i : Fin m) : Fin radix := ⟨key i,legal i⟩
  have read := (ReadAt.index (s := z) (dst := "prNext") mf).get (idx := id) (keys.copy (prep.frame_arr _ (by decide)))
    (by decide) (fun i => (legal i).trans rf)
  have before := read.get (idx := ptr) prefixes (by decide) (fun i => (base_bound key (ptr i).val).trans_lt mf)
  have value := ReadAt.bin .add before (ReadAt.lit 1 one) (fun i => (ordinal_bound key i).trans_lt mf)
  obtain ⟨t,finish,out⟩ := map_native "prNext" (ordinal key) _ ((prep.frame_var _ (by decide)).trans width) mf
    (by rw [array_length prep];exact result) value
  exact ⟨t,(clear.seq (count.seq (offset.seq finish))).mono (by change 11*radix+6+(16*m+6+(18*radix+8+(15*m+6))) ≤ _;omega),out⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.WeightedGroupMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem groups_native {B m n : ℕ} (key size start : ℕ → ℕ) (s : Env) (nf : n < B) (mf : m < B)
    (legal : ∀ j,j < n → key j < m) (sf : ∀ j,j < n → size j < B) (capacity : ∀ c,c < m → start c+groupMass key size n c < B)
    (count : s.vars "pieces"=n) (keys : Window s "groupKeys" n (fun i => key i.val)) (sizes : Window s "pieceSize" n (fun i => size i.val))
    (ends : Window s "groupEnds" m (fun c => start c.val)) (room : n ≤ (s.arrs "relative").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B addGroups s t (25*n+6) ∧
      Window t "groupEnds" m (fun c => start c.val+groupMass key size n c.val) ∧
      Window t "relative" n (fun i => start (key i.val)+groupMass key size i.val (key i.val)) := by
  let total k (c : Fin m) := start c.val+groupMass key size k c.val
  let atPiece (i : Fin n) := start (key i.val)+groupMass key size i.val (key i.val)
  let I (k : ℕ) (v : Env) := v.vars "pieceIndex"=k ∧ v.vars "pieces"=n ∧ Window v "groupKeys" n (fun i => key i.val) ∧
    Window v "pieceSize" n (fun i => size i.val) ∧ Window v "groupEnds" m (total k) ∧ n ≤ (v.arrs "relative").length ∧
    ∀ i : Fin n,i.val < k → (v.arrs "relative")[i.val]?=some (atPiece i)
  have initial : I 0 (s.setVar "pieceIndex" 0) :=
    ⟨by simp,by simpa using count,keys.setVar ..,sizes.setVar ..,(ends.setVar "pieceIndex" 0).map (fun c => by simp [total,mass_zero]),room,fun _ h => by omega⟩
  have step k (hk : k < n) v (inv : I k v) :
      ∃ z,Lax808846Proofs.Reasoning.Run B addPiece v z 17 ∧ z.vars "pieceIndex"=k ∧ I (k+1) (z.setVar "pieceIndex" (k+1)) := by
    obtain ⟨ix,count,colors,weights,counts,space,written⟩ := inv
    let i : Fin n := ⟨k,hk⟩
    let c : Fin m := ⟨key k,legal k hk⟩
    let pos := atPiece i
    let a := v.setVar "pieceColor" c.val
    let u := a.setVar "pieceOffset" pos
    let t := u.setArr "relative" k pos
    let z := t.setArr "groupEnds" c.val (pos+size k)
    have costs : pos+size k < B := by
      have le := mass_mono key size c.val (show k+1 ≤ n by omega)
      simp [mass_succ,c] at le
      have cap := capacity c.val c.isLt
      change start (key k)+groupMass key size k (key k)+size k < B
      change start (key k)+groupMass key size n (key k) < B at cap
      omega
    have cf := c.isLt.trans mf
    have read := Lax808846Proofs.Reasoning.Run.assign (x := "pieceColor") (evalB_get (read_scalar ix (hk.trans nf)) (colors.get i) cf)
    have cursor := Lax808846Proofs.Reasoning.Run.assign (x := "pieceOffset")
      (evalB_get (read_scalar (show a.vars "pieceColor"=c.val by simp [a]) cf)
        (show (a.arrs "groupEnds")[c.val]?=some pos from counts.get c) (show pos < B by omega))
    have out := Lax808846Proofs.Reasoning.Run.store (a := "relative")
      (read_scalar (show u.vars "pieceIndex"=k by simpa [u,a] using ix) (hk.trans nf))
      (read_scalar (show u.vars "pieceOffset"=pos by simp [u]) (by omega)) (hk.trans_le space)
    have weight := evalB_get (read_scalar (show t.vars "pieceIndex"=k by simpa [t,u,a] using ix) (hk.trans nf))
      (show (t.arrs "pieceSize")[k]?=some (size k) by simpa [t,u,a] using weights.get i) (sf k hk)
    have add := evalB_bin (op := .add) (read_scalar (show t.vars "pieceOffset"=pos by simp [t,u]) (by omega)) weight costs
    have before : Window t "groupEnds" m (total k) := counts.copy (by simp [t,u,a])
    have put := Lax808846Proofs.Reasoning.Run.store (a := "groupEnds") (read_scalar (show t.vars "pieceColor"=c.val by simp [t,u,a]) cf) add
      (c.isLt.trans_le before.size)
    have update (j : Fin m) : Function.update (total k) c (pos+size k) j=total (k+1) j := by
      by_cases same : j=c
      · subst j; simp [total,atPiece,pos,i,c,mass_succ,Nat.add_assoc]
      · have ne : key k≠j.val := fun e => same (Fin.ext e.symm)
        simp [total,same,ne,mass_succ]
    have saved : z.arrs "relative"=(v.arrs "relative").set k pos := by simp [z,t,u,a,Env.setArr]
    have result (j : Fin n) (jl : j.val < k+1) : (z.arrs "relative")[j.val]?=some (atPiece j) := by
      rw [saved]
      by_cases eq : k=j.val
      · have same : i=j := Fin.ext eq
        subst j; exact List.getElem?_set_self (hk.trans_le space)
      · rw [List.getElem?_set_ne eq]; exact written j (by omega)
    exact ⟨z,(read.seq (cursor.seq (out.seq put))).mono (by decide),by simpa [z,t,u,a] using ix,
      by simp,by simpa [z,t,u,a] using count,colors.copy (by simp [z,t,u,a]),weights.copy (by simp [z,t,u,a]),
      ((before.write c (pos+size k)).map update).setVar ..,by simpa [saved] using space,result⟩
  obtain ⟨t,run,_,_,_,_,last,space,values⟩ := for_range "pieceIndex" "pieces" addPiece I nf (fun _ _ h => ⟨h.1,h.2.1⟩) step s initial
  exact ⟨t,run,last,⟨space,fun i => values i i.isLt⟩⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GapRowKernel
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem gather_parent_native {B m off : ℕ} (s : Env) (key : ℕ → ℕ) (len : s.vars "length"=m)
    (base : s.vars "gpParentBase"=off) (room : off+m < B) (keys : ∀ i : Fin m,(s.arrs "gapParents")[off+i.val]?=some (key i.val))
    (legal : ∀ i : Fin m,key i.val < m) (target : m ≤ (s.arrs "groupKeys").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B gatherParents s t (14*m+6) ∧ Window t "groupKeys" m (fun i => key i.val) := by
  have a := ReadAt.scalar (B := B) (n := m) (dst := "groupKeys") "gpParentBase" off (by decide) base (by omega)
  have ix := ReadAt.bin .add a (ReadAt.index (by omega)) (fun i => by change off+i.val < B;have := i.isLt;omega)
  exact map_native "groupKeys" _ _ len (by omega) target (ix.load (by decide) keys (fun i => (legal i).trans (by omega)))
theorem marker_native {B m f : ℕ} (s : Env) (len : s.vars "length"=m) (final : s.vars "gpFinal"=f)
    (mf : m < B) (ff : f < m) (room : m ≤ (s.arrs "groupEnds").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B setMarker s t (11*m+9) ∧ Window t "groupEnds" m (fun i => pointWeight f i.val) := by
  obtain ⟨v,run,zeroes⟩ := map_native "groupEnds" (fun _ : Fin m => 0) (.lit 0) len mf room (ReadAt.lit 0 (by omega))
  have put := Lax808846Proofs.Reasoning.Run.store (a := "groupEnds") (read_scalar ((run.frame_var _ (by decide)).trans final) (ff.trans mf))
    (evalB_lit (show 1 < B by omega)) (ff.trans_le zeroes.size)
  refine ⟨_,(run.seq put).mono (by change 11*m+6+3 ≤ _;omega),(zeroes.write ⟨f,ff⟩ 1).map ?_⟩
  intro i
  by_cases eq : i.val=f
  · have same : i=⟨f,ff⟩ := Fin.ext eq;simp [same,pointWeight]
  · have diff : i≠⟨f,ff⟩ := fun h => eq (congrArg Fin.val h);simp [Function.update_of_ne diff,pointWeight,eq]
structure RoutingSpace (s : Env) (m : ℕ) : Prop where
  keys : m ≤ (s.arrs "groupKeys").length
  sizes : m ≤ (s.arrs "pieceSize").length
  relative : m ≤ (s.arrs "relative").length
/-- Send the child widths to their parents; at the same time record where
each child starts relative to the parent. -/
theorem route_weights_native {B m f off : ℕ} (s : Env) (key size : ℕ → ℕ) (len : s.vars "length"=m)
    (count : s.vars "pieces"=m) (base : s.vars "gpParentBase"=off) (final : s.vars "gpFinal"=f)
    (budget : off+m < B) (ff : f < m) (legal : ∀ i,i < m → key i < m)
    (keys : ∀ i : Fin m,(s.arrs "gapParents")[off+i.val]?=some (key i.val))
    (child : Window s "groupEnds" m (fun i => size i.val)) (sf : ∀ i,i < m → size i < B)
    (rf : ∀ c,c < m → pointWeight f c+groupMass key size m c < B) (sp : RoutingSpace s m) :
    ∃ t,Lax808846Proofs.Reasoning.Run B routeWeights s t (63*m+32) ∧
      Window t "groupEnds" m (fun c => pointWeight f c.val+groupMass key size m c.val) ∧
      Window t "relative" m (fun i => pointWeight f (key i.val)+groupMass key size i.val (key i.val)) := by
  have mf : m < B := by omega
  obtain ⟨v,getKeys,krow⟩ := gather_parent_native s key len base budget keys (fun i => legal _ i.isLt) sp.keys
  obtain ⟨u,copy,crow⟩ := copy_range (show "groupEnds"≠"pieceSize" by decide) (child.copy (getKeys.frame_arr _ (by decide)))
    (fun i => sf _ i.isLt) ((getKeys.frame_var _ (by decide)).trans len) mf (by rw [array_length getKeys];exact sp.sizes)
  have prep := getKeys.seq copy
  obtain ⟨z,mark,seed⟩ := marker_native u ((prep.frame_var _ (by decide)).trans len) ((prep.frame_var _ (by decide)).trans final)
    mf ff (by rw [array_length prep];exact child.size)
  obtain ⟨t,go,out,relative⟩ := groups_native key size (pointWeight f) z mf mf legal sf rf
    ((mark.frame_var _ (by decide)).trans ((prep.frame_var _ (by decide)).trans count))
    (krow.copy ((mark.frame_arr _ (by decide)).trans (copy.frame_arr _ (by decide))))
    (crow.copy (mark.frame_arr _ (by decide))) seed (by rw [array_length mark,array_length prep];exact sp.relative)
  exact ⟨t,(getKeys.seq (copy.seq (mark.seq go))).mono (by omega),out,relative⟩
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.GapLayerData
section
namespace BackreferenceMatching.SubstringIndex.LayerGap
variable {q : ℕ}
def reverseWidths (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) (k : ℕ) :=
  widths δ m f w (w.length-k)
def layerKey (δ : Fin q → ℕ → ℕ) (w : Word q) (k v : ℕ) :=
  (w[w.length-(k+1)]?).elim 0 (fun a => δ a v)
def relativeAt (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) (k v : ℕ) :=
  pointWeight f (layerKey δ w k v)+groupMass (layerKey δ w k) (reverseWidths δ m f w k) v (layerKey δ w k v)
theorem layer_key (δ : Fin q → ℕ → ℕ) (w : Word q) {k : ℕ} (live : k < w.length) :
    layerKey δ w k=δ (w[w.length-(k+1)]'(by omega)) := by
  funext v;simp [layerKey,List.getElem?_eq_getElem (show w.length-(k+1) < w.length by omega)]
theorem reverse_zero (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) :
    reverseWidths δ m f w 0=pointWeight f := by funext c;simp [reverseWidths,widths,weight]
theorem reverse_step (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) {k : ℕ} (live : k < w.length) (c : ℕ) :
    reverseWidths δ m f w (k+1) c=pointWeight f c+groupMass (layerKey δ w k) (reverseWidths δ m f w k) m c := by
  rw [layer_key δ w live]
  change widths δ m f w (w.length-(k+1)) c=_
  rw [widths_step _ _ _ _ (show w.length-(k+1) < w.length by omega),show w.length-(k+1)+1=w.length-k by omega]
  rfl
theorem relative_bound (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) {k c : ℕ} (live : k < w.length) (cf : c < m) (ff : f < m)
    (maps : ∀ a v,v < m → δ a v < m) : relativeAt δ m f w k c ≤ w.length+1 := by
  have parent : layerKey δ w k c < m := by rw [layer_key δ w live];exact maps _ _ cf
  have full := width_bound δ m f w (w.length-(k+1)) _ parent ff maps
  change reverseWidths δ m f w (k+1) _ ≤ w.length+1 at full
  rw [reverse_step δ m f w live] at full
  exact (Nat.add_le_add_left (mass_mono _ _ _ cf.le) _).trans full
theorem forward_step (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) {x : ℕ} (live : x < w.length) (c : ℕ) :
    startsAt δ m f w (x+1) c=startsAt δ m f w x (δ w[x] c)+relativeAt δ m f w (w.length-(x+1)) c := by
  have kf : w.length-(x+1) < w.length := by omega
  unfold startsAt
  rw [positions_step _ _ _ _ _ live]
  simp only [descend,relativeAt,layer_key δ w kf,reverseWidths,widths,
    show w.length-(w.length-(x+1)+1)=x by omega,show w.length-(w.length-(x+1))=x+1 by omega,Nat.add_assoc]
end BackreferenceMatching.SubstringIndex.LayerGap
end

-- BackreferenceMatching.GapSweepLayout
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
structure LayerInput (s : Env) (δ : Fin q → ℕ → ℕ) (w : Word q) (m f : ℕ) : Prop where
  width : s.vars "length"=m
  pieces : s.vars "pieces"=m
  terminal : s.vars "gpFinal"=f
  length : s.vars "gpN"=w.length
  text : Window s "gapText" w.length (fun i => (w[i.val]).val)
  parent : ∀ a : Fin q,∀ i : Fin m,(s.arrs "gapParents")[a.val*m+i.val]?=some (δ a i.val)
  capacity : ∀ bank,(w.length+1)*m ≤ (s.arrs bank).length
abbrev InputsSafe (c : Com) := "length"∉c.wvars ∧ "pieces"∉c.wvars ∧ "gpFinal"∉c.wvars ∧ "gpN"∉c.wvars ∧
  "gapText"∉c.warrs ∧ "gapParents"∉c.warrs
theorem LayerInput.after {B K m f : ℕ} {s t : Env} {c : Com} {w : Word q} {δ : Fin q → ℕ → ℕ}
    (h : LayerInput s δ w m f) (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : InputsSafe c) : LayerInput t δ w m f :=
  ⟨(run.frame_var _ safe.1).trans h.width,(run.frame_var _ safe.2.1).trans h.pieces,
    (run.frame_var _ safe.2.2.1).trans h.terminal,(run.frame_var _ safe.2.2.2.1).trans h.length,
    h.text.copy (run.frame_arr _ safe.2.2.2.2.1),fun a i => by rw [run.frame_arr _ safe.2.2.2.2.2];exact h.parent a i,
    fun bank => by rw [array_length run];exact h.capacity bank⟩
theorem LayerInput.counter {m f : ℕ} {s : Env} {w : Word q} {δ : Fin q → ℕ → ℕ} (h : LayerInput s δ w m f) (k : ℕ) :
    LayerInput (s.setVar "gpLayer" k) δ w m f :=
  ⟨by simpa using h.width,by simpa using h.pieces,by simpa using h.terminal,by simpa using h.length,
    h.text.copy rfl,h.parent,h.capacity⟩
theorem LayerInput.room {m f : ℕ} {s : Env} {w : Word q} {δ : Fin q → ℕ → ℕ} (h : LayerInput s δ w m f) (bank : String) :
    m ≤ (s.arrs bank).length := by have lim := h.capacity bank;rw [Nat.succ_mul] at lim;omega
theorem Limits.width {B q n m : ℕ} (lim : Limits B q n m) : m < B := by have r := lim.table;rw [Nat.succ_mul] at r;omega
theorem base_native {B k m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env) (input : LayerInput s δ w m f)
    (lim : Limits B q w.length m) (atLayer : s.vars "gpLayer"=k) (kf : k ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B rowBase s t 4 ∧ t.vars "rowStart"=k*m := by
  have room := (Nat.mul_le_mul_right m (show k ≤ w.length+1 by omega)).trans_lt lim.table
  exact ⟨_,Lax808846Proofs.Reasoning.Run.assign (evalB_bin (op := .mul) (read_scalar atLayer (kf.trans_lt (by have := lim.text;omega)))
    (read_scalar input.width lim.width) room),by simp⟩
theorem choose_parents_native {B k m f : ℕ} (backwards : Bool) (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env)
    (input : LayerInput s δ w m f) (lim : Limits B q w.length m) (atLayer : s.vars "gpLayer"=k) (live : k < w.length) :
    let x := if backwards then w.length-(k+1) else k
    let a := w[x]'(by dsimp [x];split <;> omega)
    ∃ t,Lax808846Proofs.Reasoning.Run B (chooseParents backwards) s t 10 ∧ t.vars "gpParentBase"=a.val*m := by
  intro x a
  have xf : x < w.length := by dsimp [x];split <;> omega
  have L := lim.text
  have read : (textSlot backwards).evalB B s=some x := by
    cases backwards
    · exact read_scalar atLayer (by omega)
    · exact evalB_bin (op := .sub) (read_scalar input.length (by omega)) (evalB_bin (op := .add)
        (read_scalar atLayer (by omega)) (evalB_lit (show 1 < B by omega)) (show k+1 < B by omega)) (show w.length-(k+1) < B by omega)
  have word := evalB_get read (input.text.get ⟨x,xf⟩) (a.isLt.trans lim.alphabet)
  have cap := (Nat.mul_le_mul_right m (show a.val ≤ q+1 by have := a.isLt;omega)).trans_lt lim.lookup
  have run := Lax808846Proofs.Reasoning.Run.assign (x := "gpParentBase") (evalB_bin (op := .mul) word (read_scalar input.width lim.width) cap)
  exact ⟨_,run.mono (by cases backwards <;> decide),by simp [a]⟩
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.GapBottomStep
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
abbrev WidthRow (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) (k : ℕ) (c : Fin m) := reverseWidths δ m f w k c.val
abbrev LinkRow (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) (k : ℕ) (c : Fin m) := relativeAt δ m f w k c.val
abbrev BeginRow (δ : Fin q → ℕ → ℕ) (m f : ℕ) (w : Word q) (k : ℕ) (c : Fin m) := startsAt δ m f w k c.val
theorem save_level_native {B k m f : ℕ} (src dst : String) (dif : src≠dst) (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env)
    (input : LayerInput s δ w m f) (lim : Limits B q w.length m) (atLayer : s.vars "gpLayer"=k) (kf : k ≤ w.length)
    (table : ℕ → Fin m → ℕ) (past : Rows s dst table k) (row : Window s src m (table k)) (words : ∀ i,table k i < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (saveLevel src dst) s t (14*m+10) ∧ Rows t dst table (k+1) ∧ t.vars "rowStart"=k*m := by
  obtain ⟨v,init,base⟩ := base_native δ w s input lim atLayer kf
  have extent := Nat.mul_le_mul_right m (show k+1 ≤ w.length+1 by omega)
  obtain ⟨t,save,newRows⟩ := copy_row src dst dif table lim.width ((init.frame_var _ (by decide)).trans input.width) base
    (extent.trans_lt lim.table) (row.copy (init.frame_arr _ (by simp [rowBase,Com.warrs]))) words
    (past.copy (init.frame_arr _ (by simp [rowBase,Com.warrs]))) (by rw [array_length init];exact extent.trans (input.capacity dst))
  exact ⟨t,(init.seq save).mono (by omega),newRows,(save.frame_var _ (by change "rowStart"∉(copyRow "" "").wvars;decide)).trans base⟩
theorem bottom_level_native {B k m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env)
    (input : LayerInput s δ w m f) (lim : Limits B q w.length m) (atLayer : s.vars "gpLayer"=k) (live : k < w.length)
    (ff : f < m) (maps : ∀ a v,v < m → δ a v < m)
    (weights : Rows s "gapWeights" (WidthRow δ m f w) k) (links : Rows s "gapLinks" (LinkRow δ m f w) k)
    (row : Window s "groupEnds" m (WidthRow δ m f w k)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B bottomLevel s t (91*m+60) ∧
      Rows t "gapWeights" (WidthRow δ m f w) (k+1) ∧ Rows t "gapLinks" (LinkRow δ m f w) (k+1) ∧
      Window t "groupEnds" m (WidthRow δ m f w (k+1)) := by
  let a := w[w.length-(k+1)]'(by omega)
  have widthFit (j : ℕ) (c : Fin m) : WidthRow δ m f w j c < B := (width_bound δ m f w _ _ c.isLt ff maps).trans_lt lim.text
  obtain ⟨v,archive,past,base⟩ := save_level_native "groupEnds" "gapWeights" (by decide) δ w s input lim atLayer live.le _ weights row (widthFit k)
  have vi := input.after archive (by decide)
  obtain ⟨u,choose,keyBase⟩ := choose_parents_native true δ w v vi lim ((archive.frame_var _ (by decide)).trans atLayer) live
  have ui := vi.after choose (by decide)
  have applyKey : layerKey δ w k=δ a := layer_key δ w live
  have keyRoom : a.val*m+m < B := by rw [←Nat.succ_mul];exact (Nat.mul_le_mul_right m (show a.val+1 ≤ q+1 by have := a.isLt;omega)).trans_lt lim.lookup
  have legal (i : ℕ) (inside : i < m) : layerKey δ w k i < m := by rw [applyKey];exact maps a _ inside
  obtain ⟨z,route,newRow,linkRow⟩ := route_weights_native u (layerKey δ w k) (reverseWidths δ m f w k) ui.width ui.pieces keyBase ui.terminal
    keyRoom ff legal (fun i => by rw [applyKey];exact ui.parent a i)
    (row.copy ((choose.frame_arr _ (by decide)).trans (archive.frame_arr _ (by decide))))
    (fun c cf => widthFit k ⟨c,cf⟩) (fun c cf => by rw [←reverse_step δ m f w live];exact widthFit (k+1) ⟨c,cf⟩)
    ⟨ui.room _,ui.room _,ui.room _⟩
  have zi := ui.after route (by decide)
  have extent := Nat.mul_le_mul_right m (show k+1 ≤ w.length+1 by omega)
  have first := archive.seq (choose.seq route)
  obtain ⟨t,store,newLinks⟩ := copy_row "relative" "gapLinks" (by decide) (LinkRow δ m f w) lim.width zi.width
    ((route.frame_var _ (by decide)).trans ((choose.frame_var _ (by decide)).trans base)) (extent.trans_lt lim.table)
    linkRow (fun c => (relative_bound δ m f w live c.isLt ff maps).trans_lt lim.text) (links.copy (first.frame_arr _ (by decide)))
    (extent.trans (zi.capacity _))
  exact ⟨t,(archive.seq (choose.seq (route.seq store))).mono (by omega),
    past.copy ((store.frame_arr _ (by decide)).trans ((route.frame_arr _ (by decide)).trans (choose.frame_arr _ (by decide)))),
    newLinks,(newRow.copy (store.frame_arr _ (by decide))).map (fun c => (reverse_step δ m f w live c.val).symm)⟩
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.HistoryPriorityMachine
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine LayerGap.Native
variable {q m : ℕ}
def totalStep (δ : Fin q → Fin m → Fin m) (a : Fin q) (x : ℕ) := if h : x < m then (δ a ⟨x,h⟩).val else 0
abbrev PriorityRow (δ : Fin q → Fin m → Fin m) (w : Word q) (k : ℕ) (i : Fin m) := priority δ (w.take k) i
theorem priority_zero (δ : Fin q → Fin m → Fin m) (i : Fin m) : priority δ [] i=i.val+1 := by
  unfold priority ordinal
  apply congrArg (·+1)
  rw [←Fin.card_Iio i]
  apply congrArg Finset.card
  ext j
  simp [history,starts,List.cons_lt_cons_iff]
theorem initial_native {B : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (s : Env) (width : s.vars "length"=m)
    (mf : m < B) (one : 1 < B) (room : m ≤ (s.arrs "prCurrent").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B initialPriorities s t (13*m+6) ∧ Window t "prCurrent" m (PriorityRow δ w 0) := by
  have read := ReadAt.bin .add (ReadAt.index (s := s) (dst := "prCurrent") mf) (ReadAt.lit 1 one) (fun i => show i.val+1 < B from lt_of_le_of_lt i.isLt mf)
  obtain ⟨t,run,row⟩ := map_native "prCurrent" (fun i : Fin m => i.val+1) _ width mf room read
  exact ⟨t,run,row.map (fun i => (priority_zero δ i).symm)⟩
theorem tags_native {B k f : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (s : Env) (input : LayerInput s (totalStep δ) w m f)
    (lim : Limits B q w.length m) (rf : alphabetRange m < B) (live : k < w.length) (base : s.vars "gpParentBase"=(w[k]).val*m)
    (row : Window s "prCurrent" m (PriorityRow δ w k)) :
    let key := fun i : Fin m => PriorityRow δ w k (δ w[k] i)*m+i.val
    ∃ t,Lax808846Proofs.Reasoning.Run B makeTags s t (20*m+6) ∧ Window t "tag" m key := by
  intro key
  have width := ReadAt.scalar (B := B) (n := m) (s := s) (dst := "tag") "length" m (by decide) input.width lim.width
  let a := w[k]
  have cap : a.val*m+m < B := by rw [←Nat.succ_mul];exact (Nat.mul_le_mul_right m (show a.val+1 ≤ q+1 by have := a.isLt;omega)).trans_lt lim.lookup
  have off := ReadAt.scalar (B := B) (n := m) (dst := "tag") "gpParentBase" (a.val*m) (by decide) base (by omega)
  have ix := ReadAt.index (s := s) (dst := "tag") lim.width
  have keyAddr := ReadAt.bin .add off ix (fun i => by change a.val*m+i.val < B;have := i.isLt;omega)
  have parent : ReadAt B "tag" s parentTerm (fun i : Fin m => (δ a i).val) :=
    keyAddr.load (by decide) (fun i => by simpa [totalStep,i.isLt] using input.parent a i) (fun i => (δ a i).isLt.trans lim.width)
  have read := parent.get (idx := δ a) row (by decide) (fun i => (ordinal_bound _ _).trans_lt lim.width)
  have fit (i : Fin m) : PriorityRow δ w k (δ a i)*m+m < B := by
    have le := Nat.mul_le_mul_right m (ordinal_bound (history δ (w.take k)) (δ a i))
    dsimp [alphabetRange] at rf
    change priority δ (w.take k) (δ a i)*m+m < B
    unfold priority
    omega
  have prod := ReadAt.bin .mul read width (fun i => by have := fit i;change PriorityRow δ w k (δ a i)*m < B;omega)
  have output := ReadAt.bin .add prod ix (fun i => by change PriorityRow δ w k (δ a i)*m+i.val < B;have := fit i;have := i.isLt;omega)
  obtain ⟨t,run,tag⟩ := map_native "tag" key priorityKey input.width lim.width (input.room _) output
  exact ⟨t,run.mono (by change (10+priorityKey.size)*m+6 ≤ _;exact Nat.add_le_add_right (Nat.mul_le_mul_right m (by decide)) _),tag⟩
theorem priority_layer_native {B k f : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (s : Env) (input : LayerInput s (totalStep δ) w m f)
    (lim : Limits B q w.length m) (live : k < w.length) (atLayer : s.vars "gpLayer"=k) (radix : s.vars "radix"=alphabetRange m)
    (rf : alphabetRange m < B) (hist : alphabetRange m ≤ (s.arrs "hist").length)
    (past : Rows s "prRows" (PriorityRow δ w) k) (row : Window s "prCurrent" m (PriorityRow δ w k)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B priorityLevel s t (29*alphabetRange m+77*m+60) ∧ Rows t "prRows" (PriorityRow δ w) (k+1) ∧
      Window t "prCurrent" m (PriorityRow δ w (k+1)) := by
  obtain ⟨v,save,rows,_⟩ := save_level_native "prCurrent" "prRows" (by decide) (totalStep δ) w s input lim atLayer live.le _
    past row (fun i => (ordinal_bound _ _).trans_lt lim.width)
  obtain ⟨u,choose,base⟩ := choose_parents_native false (totalStep δ) w v (input.after save (by decide)) lim
    ((save.frame_var _ (by decide)).trans atLayer) live
  have init := save.seq choose
  have ui := input.after init (by decide)
  let key := fun i : Fin m => PriorityRow δ w k (δ w[k] i)*m+i.val
  obtain ⟨a,tags,arr⟩ := tags_native δ w u ui lim rf live base (row.copy (init.frame_arr _ (by decide)))
  have prep := init.seq tags
  have ai := input.after prep (by decide)
  have legal (i : Fin m) : key i < alphabetRange m := by
    have p := Nat.mul_le_mul_right m (ordinal_bound (history δ (w.take k)) (δ w[k] i))
    dsimp only [key,PriorityRow,priority,alphabetRange];have := i.isLt;omega
  obtain ⟨z,order,ord⟩ := histogram_ordinals_native a key legal ai.width ((prep.frame_var _ (by decide)).trans radix) lim.width rf
    (by have := lim.text;omega) arr (by rw [array_length prep];exact hist) (ai.room _)
  obtain ⟨t,put,next⟩ := copy_range (show "prNext"≠"prCurrent" by decide) ord (fun i => (ordinal_bound key i).trans_lt lim.width)
    ((order.frame_var _ (by decide)).trans ai.width) lim.width (by rw [array_length order];exact ai.room _)
  have rest := choose.seq (tags.seq (order.seq put))
  refine ⟨t,(save.seq rest).mono (by omega),rows.copy (rest.frame_arr _ (by decide)),next.map ?_⟩
  intro i
  have split : w.take (k+1)=w.take k++[w[k]] := by simpa [List.getElem?_eq_getElem live] using List.take_concat_get w (⟨k,live⟩ : Fin w.length)
  change ordinal key i=priority δ (w.take (k+1)) i
  rw [split,priority_step]
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.SuffixHistoryMachine
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine LayerGap.Native
variable {q m : ℕ}
def stateAt (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (k : ℕ) := back δ (w.drop (w.length-k)) z
theorem state_step (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) {k : ℕ} (kf : k < w.length) :
    stateAt δ w z (k+1)=δ (w[w.length-(k+1)]'(by omega)) (stateAt δ w z k) := by
  unfold stateAt
  rw [List.drop_eq_getElem_cons (show w.length-(k+1) < w.length by omega),show w.length-(k+1)+1=w.length-k by omega]
  rfl
def StatePrefix (s : Env) (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (k : ℕ) :=
  ∀ j,j < k → (s.arrs "suffixStates")[j]?=some (stateAt δ w z j).val
theorem commit_state_native {B k : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (s : Env)
    (atLayer : s.vars "gpLayer"=k) (state : s.vars "decState"=(stateAt δ w z k).val) (kf : k < B) (mf : m < B)
    (space : k < (s.arrs "suffixStates").length) (previous : StatePrefix s δ w z k) :
    ∃ t,Lax808846Proofs.Reasoning.Run B commitState s t 3 ∧ StatePrefix t δ w z (k+1) := by
  let val := (stateAt δ w z k).val
  have store := Lax808846Proofs.Reasoning.Run.store (a := "suffixStates") (read_scalar atLayer kf) (read_scalar state ((stateAt δ w z k).isLt.trans mf)) space
  refine ⟨_,store,?_⟩
  intro j jf
  change ((s.arrs "suffixStates").set k val)[j]?=_
  by_cases same : k=j
  · rw [←same];exact List.getElem?_set_self space
  · rw [List.getElem?_set_ne same];exact previous j (by omega)
theorem step_state_native {B k : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (s : Env)
    (input : LayerInput s (totalStep δ) w m z.val) (lim : Limits B q w.length m)
    (atLayer : s.vars "gpLayer"=k) (state : s.vars "decState"=(stateAt δ w z k).val) (live : k < w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B stepState s t 16 ∧ t.vars "decState"=(stateAt δ w z (k+1)).val := by
  let a := w[w.length-(k+1)]'(by omega)
  let old := stateAt δ w z k
  have cap : a.val*m+m < B := by rw [←Nat.succ_mul];exact (Nat.mul_le_mul_right m (show a.val+1 ≤ q+1 by have := a.isLt;omega)).trans_lt lim.lookup
  obtain ⟨u,init,base⟩ := choose_parents_native true (totalStep δ) w s input lim atLayer live
  have ui := input.after init (by decide)
  have prior := read_scalar ((init.frame_var _ (by decide)).trans state) (old.isLt.trans lim.width)
  have ptr := evalB_bin (op := .add) (read_scalar (show u.vars "gpParentBase"=a.val*m from base) (by omega)) prior
    (show a.val*m+old.val < B by have := old.isLt;omega)
  have read := evalB_get ptr (show (u.arrs "gapParents")[a.val*m+old.val]?=some (δ a old).val by simpa [totalStep,old.isLt] using ui.parent a old)
    ((δ a old).isLt.trans lim.width)
  exact ⟨_,(init.seq (Lax808846Proofs.Reasoning.Run.assign (x := "decState") read)).mono (by decide),by simp [state_step δ w z live,a,old]⟩
theorem build_states_native {B : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (s : Env)
    (input : LayerInput s (totalStep δ) w m z.val) (lim : Limits B q w.length m) (space : w.length+1 ≤ (s.arrs "suffixStates").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildStates s t (27*w.length+11) ∧
      Window t "suffixStates" (w.length+1) (fun i => (stateAt δ w z i.val).val) := by
  let I k (v : Env) := v.vars "gpLayer"=k ∧ LayerInput v (totalStep δ) w m z.val ∧ v.vars "decState"=(stateAt δ w z k).val ∧
    w.length+1 ≤ (v.arrs "suffixStates").length ∧ StatePrefix v δ w z k
  let a := s.setVar "decState" z.val
  have initReg := Lax808846Proofs.Reasoning.Run.assign (x := "decState") (read_scalar input.terminal (z.isLt.trans lim.width))
  have init : I 0 (a.setVar "gpLayer" 0) := ⟨by simp,(input.after initReg (by decide)).counter _,by simp [a,stateAt,back],space,by intro j hj;omega⟩
  have step k (live : k < w.length) v (inv : I k v) :
      ∃ t,Lax808846Proofs.Reasoning.Run B stateBody v t 19 ∧ t.vars "gpLayer"=k ∧ I (k+1) (t.setVar "gpLayer" (k+1)) := by
    obtain ⟨idx,vi,val,cap,past⟩ := inv
    obtain ⟨u,put,full⟩ := commit_state_native δ w z v idx val (by have := lim.text;omega) lim.width (by omega) past
    have ui := vi.after put (by decide)
    obtain ⟨t,move,result⟩ := step_state_native δ w z u ui lim ((put.frame_var _ (by decide)).trans idx) ((put.frame_var _ (by decide)).trans val) live
    have go := put.seq move
    exact ⟨t,go,(go.frame_var _ (by decide)).trans idx,by simp,(vi.after go (by decide)).counter _,by simpa using result,
      by change w.length+1 ≤ (t.arrs "suffixStates").length;rw [array_length go];exact cap,
      fun j jf => by change (t.arrs "suffixStates")[j]?=_;rw [move.frame_arr _ (by decide)];exact full j jf⟩
  obtain ⟨u,loop,idx,_,val,cap,past⟩ := for_range "gpLayer" "gpN" stateBody I (by have := lim.text;omega) (fun _ _ h => ⟨h.1,h.2.1.length⟩) step a init
  obtain ⟨t,store,done⟩ := commit_state_native δ w z u idx val (by have := lim.text;omega) lim.width (by omega) past
  exact ⟨t,(initReg.seq (loop.seq store)).mono (by change 2+((19+8)*w.length+6+3) ≤ _;omega),
    by rw [array_length store];exact cap,fun i => done i.val i.isLt⟩
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.ProbeLayout
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Repetition.IndexRAM
variable {q : ℕ}
abbrev States (r : Reg q) := Fin (2^(positions r).length)
def probeRegs := ["widthZ","textSize","cmpM"]
def probeBanks := portBanks zPort++["logs","powers","mirrorRanks","mirrorStarts","mirrorHeightMin","mirrorRankMin","prRows","suffixStates","cmpLetters"]
structure ProbeData (s : Env) (r : Reg q) (w : Word q) : Prop where
  masks : MaskView s r w
  count : s.vars "cmpM"=2^(positions r).length
  suffixes : SuffixTables s w mirrorNames
  powers : Window s "powers" (w.length.log2+1) (fun i => 2^i.val)
  priorityRows : Rows s "prRows" (PriorityRow (letterMask r) w) (w.length+1)
  states : Window s "suffixStates" (w.length+1) (fun i => (stateAt (letterMask r) w (finalMask r) i.val).val)
  letters : Window s "cmpLetters" (w.length+1) (fun i => charCode w i.val)
theorem ProbeData.copy {r : Reg q} {w : Word q} {s t : Env} (p : ProbeData s r w)
    (regs : ∀ name∈probeRegs,t.vars name=s.vars name) (mem : ∀ name∈probeBanks,t.arrs name=s.arrs name)
    (room : ∀ name,(t.arrs name).length=(s.arrs name).length) : ProbeData t r w :=
  ⟨⟨p.masks.index.copy (regs _ (by decide)) (fun name h => mem name (by exact List.mem_append_left _ h)),
    (regs _ (by decide)).trans p.masks.text,p.masks.logarithms.copy (mem _ (by decide)),fun name => by rw [room];exact p.masks.scratch _⟩,
   (regs _ (by decide)).trans p.count,
   ⟨p.suffixes.rank.copy (mem _ (by decide)),p.suffixes.order.copy (mem _ (by decide)),
    p.suffixes.heightMin.copy (mem _ (by decide)),p.suffixes.rankMin.copy (mem _ (by decide))⟩,
   p.powers.copy (mem _ (by decide)),p.priorityRows.copy (mem _ (by decide)),p.states.copy (mem _ (by decide)),p.letters.copy (mem _ (by decide))⟩
theorem ProbeData.frame {r : Reg q} {w : Word q} {B K : ℕ} {s t : Env} {c : Com} (p : ProbeData s r w)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c probeRegs probeBanks=true) : ProbeData t r w :=
  p.copy (preserve_vars run safe) (preserve_arrays run safe) (array_length run)
theorem ProbeData.scalar {r : Reg q} {w : Word q} {s : Env} (p : ProbeData s r w) (name : String) (v : ℕ) (safe : name∉probeRegs) :
    ProbeData (s.setVar name v) r w := p.copy (fun key mem => by have ne : key≠name := fun e => safe (e ▸ mem);simp [Env.setVar,ne])
      (fun _ _ => rfl) (fun _ => rfl)
theorem ProbeData.querySpace {r : Reg q} {w : Word q} {B : ℕ} {s : Env} (p : ProbeData s r w) (lim : ProbeLimits B r w.length)
    (length : s.vars "length"=w.length) (stride : s.vars "stride"=w.length+1) : QuerySpace B w.length s := by
  have cap : w.length+1 ≤ logCapacity w.length := Nat.lt_log2_self
  refine ⟨length,stride,⟨cap.trans p.masks.logarithms.size,fun i => p.masks.logarithms.get ⟨i.val,i.isLt.trans_le cap⟩⟩,
    p.powers,by have := lim.width;omega,lim.levels,lim.sparse⟩
def suffixState (r : Reg q) (w : Word q) (i : ℕ) := back (letterMask r) (w.drop i) (finalMask r)
theorem ProbeData.suffixCell {r : Reg q} {w : Word q} {s : Env} (p : ProbeData s r w) (i : ℕ) :
    (s.arrs "suffixStates")[w.length-i]?=some (suffixState r w i).val := by
  have h := p.states.get ⟨w.length-i,by omega⟩
  by_cases ok : i ≤ w.length
  · simpa only [stateAt,Nat.sub_sub_self ok,suffixState] using h
  · have out : w.length ≤ i := by omega
    simpa [suffixState,stateAt,Nat.sub_eq_zero_of_le out,List.drop_of_length_le out] using h
theorem char_fit (w : Word q) (i : ℕ) : charCode w i ≤ q := by
  cases e : w[i]? with
  | none => simp [charCode,e]
  | some a => simpa [charCode,e] using a.isLt
structure Arguments (s : Env) (r : Reg q) (w : Word q) (i j l : ℕ) (u : States r) : Prop where
  reference : s.vars "cmpI"=i
  candidate : s.vars "cmpJ"=j
  length : s.vars "cmpLen"=l
  mask : s.vars "cmpMask"=u.val
  start : s.vars "cmpStart"=(back (letterMask r) (slice w i l) u).val
def argRegs := ["cmpI","cmpJ","cmpLen","cmpMask","cmpStart"]
theorem Arguments.frame {r : Reg q} {w : Word q} {i j l B K : ℕ} {u : States r} {s t : Env} {c : Com} (p : Arguments s r w i j l u)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c argRegs []=true) : Arguments t r w i j l u :=
  ⟨(preserve_vars run safe _ (by decide)).trans p.reference,(preserve_vars run safe _ (by decide)).trans p.candidate,
   (preserve_vars run safe _ (by decide)).trans p.length,(preserve_vars run safe _ (by decide)).trans p.mask,(preserve_vars run safe _ (by decide)).trans p.start⟩
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.ProbeCoordinates
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Repetition.IndexRAM
variable {q : ℕ}
theorem locate_setup_native {B i j l : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env) (data : ProbeData s r w)
    (lim : ProbeLimits B r w.length) (args : Arguments s r w i j l u) (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command locateSlots) s t 11 ∧ t.vars "length"=w.length ∧
      t.vars "stride"=w.length+1 ∧ t.vars "queryI"=i ∧ t.vars "queryJ"=j := by
  have bound := lim.width
  let cert : List ScalarAssignments.Certificate := [
    ("length",.var "textSize",w.length),
    ("stride",.add (.var "textSize") (.lit 1),w.length+1),
    ("queryI",.var "cmpI",i),
    ("queryJ",.var "cmpJ",j)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact read_scalar data.masks.text (show w.length < B by omega)
    · exact evalB_bin (op := .add) (read_scalar data.masks.text (show w.length < B by omega)) (evalB_lit (show 1 < B by omega)) (show w.length+1 < B by omega)
    · exact read_scalar args.reference (show i < B by omega)
    · exact read_scalar args.candidate (show j < B by omega)
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent locateSlots=true;decide)
    (by change (locateSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run,results ("length",.var "textSize",w.length) (by simp [cert]),
    results ("stride",.add (.var "textSize") (.lit 1),w.length+1) (by simp [cert]),
    results ("queryI",.var "cmpI",i) (by simp [cert]),
    results ("queryJ",.var "cmpJ",j) (by simp [cert])⟩
noncomputable def commonLen (w : Word q) (i j l : ℕ) := min l (rankLCE w i j)
theorem locate_native {B i j l : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env) (data : ProbeData s r w)
    (lim : ProbeLimits B r w.length) (args : Arguments s r w i j l u) (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B locateCommon s t 69 ∧ t.vars "cmpK"=commonLen w i j l := by
  obtain ⟨v,init,len,stride,left,right⟩ := locate_setup_native r w u s data lim args ifit jfit
  have vi := data.frame init (by decide)
  obtain ⟨z,go,value⟩ := lce_native w v mirrorNames i j (by omega) jfit left right (vi.querySpace lim len stride) vi.suffixes
  have prep := init.seq go
  have lim' := lim.width
  have spec := (rank_lce_correct w i j (by omega) jfit).1.1
  have ref := read_scalar ((prep.frame_var _ (by decide)).trans args.length) (show l < B by omega)
  have minReg := read_scalar value (show rankLCE w i j < B by omega)
  have diff := evalB_bin (op := .sub) ref minReg (show l-rankLCE w i j < B by omega)
  have sub := evalB_bin (op := .sub) ref diff (show l-(l-rankLCE w i j) < B by omega)
  have capture := Lax808846Proofs.Reasoning.Run.assign (x := "cmpK") sub
  exact ⟨_,(init.seq (go.seq capture)).mono (by decide),by simp [commonLen];omega⟩
structure Located (s : Env) (i j l k : ℕ) : Prop where
  common : s.vars "cmpK"=k
  first : s.vars "cmpIK"=i+k
  second : s.vars "cmpJK"=j+k
  stop : s.vars "cmpEndJ"=j+l
theorem coordinate_native {B i j l k : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env) (lim : ProbeLimits B r w.length)
    (args : Arguments s r w i j l u) (common : s.vars "cmpK"=k) (kl : k ≤ l) (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command probeSlots) s t 23 ∧ Located t i j l k ∧
      t.vars "maskA"=i+k ∧ t.vars "maskB"=i+l ∧ t.vars "maskIn"=u.val := by
  have high := lim.width
  have left := read_scalar args.reference (show i < B by omega)
  have right := read_scalar args.candidate (show j < B by omega)
  have len := read_scalar args.length (show l < B by omega)
  have clip := read_scalar common (show k < B by omega)
  have ik := evalB_bin (op := .add) left clip (show i+k < B by omega)
  have jk := evalB_bin (op := .add) right clip (show j+k < B by omega)
  have jl := evalB_bin (op := .add) right len (show j+l < B by omega)
  have il := evalB_bin (op := .add) left len (show i+l < B by omega)
  let cert : List ScalarAssignments.Certificate := [
    ("cmpIK",.add (.var "cmpI") (.var "cmpK"),i+k),
    ("cmpJK",.add (.var "cmpJ") (.var "cmpK"),j+k),
    ("cmpEndJ",.add (.var "cmpJ") (.var "cmpLen"),j+l),
    ("maskA",.add (.var "cmpI") (.var "cmpK"),i+k),
    ("maskB",.add (.var "cmpI") (.var "cmpLen"),i+l),
    ("maskIn",.var "cmpMask",u.val)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ik
    · exact jk
    · exact jl
    · exact ik
    · exact il
    · exact read_scalar args.mask (u.isLt.trans lim.masks)
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent probeSlots=true;decide)
    (by change (probeSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run,⟨(run.frame_var _ (by change "cmpK"∉(ScalarAssignments.command probeSlots).wvars;decide)).trans common,
    results ("cmpIK",.add (.var "cmpI") (.var "cmpK"),i+k) (by simp [cert]),
    results ("cmpJK",.add (.var "cmpJ") (.var "cmpK"),j+k) (by simp [cert]),
    results ("cmpEndJ",.add (.var "cmpJ") (.var "cmpLen"),j+l) (by simp [cert])⟩,
    results ("maskA",.add (.var "cmpI") (.var "cmpK"),i+k) (by simp [cert]),
    results ("maskB",.add (.var "cmpI") (.var "cmpLen"),i+l) (by simp [cert]),
    results ("maskIn",.var "cmpMask",u.val) (by simp [cert])⟩
theorem middle_state_native {B i j l : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env) (data : ProbeData s r w) (lim : ProbeLimits B r w.length)
    (args : Arguments s r w i j l u) (ifit : i+l ≤ w.length) (jfit : j ≤ w.length) :
    let k := commonLen w i j l
    ∃ t,Lax808846Proofs.Reasoning.Run B middleState s t (69+23+segmentTime (positions r).length) ∧ Located t i j l k ∧
      t.vars "maskOut"=(back (letterMask r) (slice w (i+k) (l-k)) u).val := by
  intro k
  obtain ⟨v,search,common⟩ := locate_native r w u s data lim args ifit jfit
  have small : k ≤ l := Nat.min_le_left ..
  obtain ⟨a,coords,located,x,y,mask⟩ := coordinate_native r w u v lim (args.frame search (by decide)) common small ifit jfit
  have prep := search.seq coords
  obtain ⟨t,run,val⟩ := segment_mask_native r w u a (data.frame prep (by decide)).masks lim.matrix lim.masks x y mask (by omega) ifit
  refine ⟨t,(search.seq (coords.seq run)).mono (by omega),⟨(run.frame_var _ (by decide)).trans located.common,
    (run.frame_var _ (by decide)).trans located.first,(run.frame_var _ (by decide)).trans located.second,(run.frame_var _ (by decide)).trans located.stop⟩,?_⟩
  change t.vars "maskOut"=(back (letterMask r) (slice w (i+k) (i+l-(i+k))) u).val at val
  simpa only [show i+l-(i+k)=l-k by omega] using val
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.ProbeObservations
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Repetition.IndexRAM
variable {q : ℕ}
theorem read_state {B i : ℕ} {s : Env} (r : Reg q) (w : Word q) (data : ProbeData s r w) (lim : ProbeLimits B r w.length)
    {index : Lax808846Proofs.Imp.Expr} (ix : index.evalB B s=some i) : (stateExpr index).evalB B s=some (suffixState r w i).val := by
  have room := lim.width
  exact evalB_get (evalB_bin (op := .sub) (read_scalar data.masks.text (by omega)) ix (show w.length-i < B by omega)) (data.suffixCell i)
    ((suffixState r w i).isLt.trans lim.masks)
theorem read_priority {B i : ℕ} {s : Env} (r : Reg q) (w : Word q) (data : ProbeData s r w) (lim : ProbeLimits B r w.length)
    (u : States r) (index : s.vars "cmpIK"=i) (fit : i ≤ w.length) {term : Lax808846Proofs.Imp.Expr} (read : term.evalB B s=some u.val) :
    (priorityExpr term).evalB B s=some (PriorityRow (letterMask r) w i u) := by
  let M := 2^(positions r).length
  have cap : (i+1)*M < B := (Nat.mul_le_mul_right M (show i+1 ≤ w.length+1 by omega)).trans_lt lim.addresses
  rw [Nat.succ_mul] at cap
  have high := lim.width
  have prod := evalB_bin (op := .mul) (read_scalar index (by omega : i < B)) (read_scalar data.count lim.masks) (lt_of_le_of_lt (Nat.le_add_right (i*M) M) cap)
  have uf : u.val < M := u.isLt
  exact evalB_get (evalB_bin (op := .add) prod read ((Nat.add_lt_add_left uf (i*M)).trans cap)) (data.priorityRows i (by omega) u)
    ((ordinal_bound _ _).trans_lt lim.masks)
structure Observed (s : Env) (r : Reg q) (w : Word q) (i j l k : ℕ) (v : States r) : Prop where
  actual : s.vars "cmpActual"=(suffixState r w j).val
  other : s.vars "cmpOther"=(suffixState r w (j+k)).val
  tail : s.vars "cmpAfter"=(suffixState r w (j+l)).val
  pvirtual : s.vars "cmpPrV"=PriorityRow (letterMask r) w (i+k) v
  pother : s.vars "cmpPrW"=PriorityRow (letterMask r) w (i+k) (suffixState r w (j+k))
  left : s.vars "cmpCharA"=charCode w (i+k)
  right : s.vars "cmpCharB"=charCode w (j+k)
theorem observe_native {B i j l k : ℕ} (r : Reg q) (w : Word q) (u v : States r) (s : Env) (data : ProbeData s r w)
    (lim : ProbeLimits B r w.length) (args : Arguments s r w i j l u) (atCoord : Located s i j l k)
    (virtual : s.vars "maskOut"=v.val) (ifit : i+l ≤ w.length) (jfit : j+k ≤ w.length) (kl : k ≤ l) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command observeSlots) s t 55 ∧ Observed t r w i j l k v := by
  have bound := lim.width
  let other := suffixState r w (j+k)
  have actual := read_state r w data lim (read_scalar args.candidate (show j < B by omega))
  have otherBit := read_state r w data lim (read_scalar atCoord.second (show j+k < B by omega))
  have tailBit := read_state r w data lim (read_scalar atCoord.stop (show j+l < B by omega))
  have priorV := read_priority r w data lim v atCoord.first (by omega) (read_scalar virtual (v.isLt.trans lim.masks))
  have priorW := read_priority r w data lim other atCoord.first (by omega) otherBit
  have leftChar := evalB_get (read_scalar atCoord.first (show i+k < B by omega)) (data.letters.get ⟨i+k,by omega⟩) ((char_fit w (i+k)).trans_lt (lt_trans (Nat.lt_succ_self q) lim.alphabet))
  have rightChar := evalB_get (read_scalar atCoord.second (show j+k < B by omega)) (data.letters.get ⟨j+k,by omega⟩) ((char_fit w (j+k)).trans_lt (lt_trans (Nat.lt_succ_self q) lim.alphabet))
  let cert : List ScalarAssignments.Certificate := [
    ("cmpActual",stateExpr (.var "cmpJ"),(suffixState r w j).val),
    ("cmpOther",stateExpr (.var "cmpJK"),other.val),
    ("cmpAfter",stateExpr (.var "cmpEndJ"),(suffixState r w (j+l)).val),
    ("cmpPrV",priorityExpr (.var "maskOut"),PriorityRow (letterMask r) w (i+k) v),
    ("cmpPrW",priorityExpr (stateExpr (.var "cmpJK")),PriorityRow (letterMask r) w (i+k) other),
    ("cmpCharA",.get "cmpLetters" (.var "cmpIK"),charCode w (i+k)),
    ("cmpCharB",.get "cmpLetters" (.var "cmpJK"),charCode w (j+k))]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact actual
    · exact otherBit
    · exact tailBit
    · exact priorV
    · exact priorW
    · exact leftChar
    · exact rightChar
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent observeSlots=true;decide)
    (by change (observeSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run.mono (by change ScalarAssignments.cost observeSlots ≤ 55;decide),results ("cmpActual",stateExpr (.var "cmpJ"),(suffixState r w j).val) (by simp [cert]),
    results ("cmpOther",stateExpr (.var "cmpJK"),other.val) (by simp [cert]),
    results ("cmpAfter",stateExpr (.var "cmpEndJ"),(suffixState r w (j+l)).val) (by simp [cert]),
    results ("cmpPrV",priorityExpr (.var "maskOut"),PriorityRow (letterMask r) w (i+k) v) (by simp [cert]),
    results ("cmpPrW",priorityExpr (stateExpr (.var "cmpJK")),PriorityRow (letterMask r) w (i+k) other) (by simp [cert]),
    results ("cmpCharA",.get "cmpLetters" (.var "cmpIK"),charCode w (i+k)) (by simp [cert]),
    results ("cmpCharB",.get "cmpLetters" (.var "cmpJK"),charCode w (j+k)) (by simp [cert])⟩
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.ProbeComparisonMachine
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Repetition.IndexRAM RegisterComparisons
variable {q : ℕ}
theorem tests_agree {i j l : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env)
    (args : Arguments s r w i j l u) (coord : Located s i j l (commonLen w i j l))
    (num : s.vars "maskOut"=(back (letterMask r) (slice w (i+commonLen w i j l) (l-commonLen w i j l)) u).val)
    (obs : Observed s r w i j l (commonLen w i j l) (back (letterMask r) (slice w (i+commonLen w i j l) (l-commonLen w i j l)) u)) :
    (smallerTest.truth s,sameTest.truth s)=evenOrder (letterMask r) w (finalMask r) u i j l := by
  let k := commonLen w i j l
  have low : k ≤ l := Nat.min_le_left ..
  have full : k=l ↔ l ≤ rankLCE w i j := by dsimp [k,commonLen];omega
  have code (x : ℕ) : nextCode (slice w x (l-k))=if k=l then 0 else charCode w x := by
    rw [next_slice];by_cases eq : k=l
    · simp [eq]
    · simp [eq,show l-k≠0 by omega]
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr
  · simp only [smallerTest,Test.truth,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Prod.fst,evenOrder,
      args.start,args.length,coord.common,num,obs.actual,obs.pvirtual,obs.pother,obs.other,obs.left,obs.right]
    change _ ↔ _ ∨ _ ∨ (_ ∧ nextCode (slice w (i+k) (l-k)) < nextCode (slice w (j+k) (l-k)))
    rw [code,code]
    by_cases eq : k=l
    · simp only [if_pos eq,lt_irrefl,and_false,or_false,←Fin.ext_iff];aesop
    · have proper : k < l := by omega
      simp only [if_neg eq,←Fin.ext_iff];aesop
  · simp only [sameTest,Test.truth,Bool.and_eq_true,decide_eq_true_eq,Prod.snd,evenOrder,args.length,coord.common,obs.tail,args.mask]
    change (k=l ∧ _) ↔ _
    rw [full,Fin.ext_iff];rfl
def allCompared := ["cmpStart","cmpActual","cmpPrV","cmpPrW","maskOut","cmpOther","cmpK","cmpLen","cmpCharA","cmpCharB","cmpAfter","cmpMask"]
theorem answers_native {B i j l k : ℕ} (r : Reg q) (w : Word q) (u v : States r) (s : Env)
    (lim : ProbeLimits B r w.length) (args : Arguments s r w i j l u) (coord : Located s i j l k) (num : s.vars "maskOut"=v.val)
    (obs : Observed s r w i j l k v) (fit : i+l ≤ w.length) (kl : k ≤ l) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command answerSlots) s t 155 ∧
      t.vars "probePatLess"=(smallerTest.truth s).toNat ∧ t.vars "probePatEqual"=(sameTest.truth s).toNat := by
  have nf := lim.width
  have mfit (x : States r) : x.val < B := x.isLt.trans lim.masks
  have chr (x : ℕ) := (char_fit w x).trans_lt ((Nat.lt_succ_self q).trans lim.alphabet)
  have legal : ∀ name∈allCompared,s.vars name < B := by
    intro name h;simp only [allCompared,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [args.start];exact mfit _
    · rw [obs.actual];exact mfit _
    · rw [obs.pvirtual];exact (ordinal_bound _ _).trans_lt lim.masks
    · rw [obs.pother];exact (ordinal_bound _ _).trans_lt lim.masks
    · rw [num];exact mfit _
    · rw [obs.other];exact mfit _
    · rw [coord.common];omega
    · rw [args.length];omega
    · rw [obs.left];exact chr _
    · rw [obs.right];exact chr _
    · rw [obs.tail];exact mfit _
    · rw [args.mask];exact mfit _
  let cert : List ScalarAssignments.Certificate := [("probePatLess",smallerTest.compile,(smallerTest.truth s).toNat),("probePatEqual",sameTest.compile,(sameTest.truth s).toNat)]
  have read : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact eval_test s (by omega) smallerTest (fun n h => legal n (by
        simp only [smallerTest,Test.sources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,allCompared] at h ⊢;tauto))
    · exact eval_test s (by omega) sameTest (fun n h => legal n (by
        simp only [sameTest,Test.sources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,allCompared] at h ⊢;tauto))
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent answerSlots=true;decide)
    (by change (answerSlots.map Prod.fst).Nodup;decide) read
  exact ⟨t,run.mono (by change ScalarAssignments.cost answerSlots ≤ 155;decide),
    results ("probePatLess",smallerTest.compile,(smallerTest.truth s).toNat) (List.mem_cons_self ..),results ("probePatEqual",sameTest.compile,(sameTest.truth s).toNat) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
theorem compare_even_native {B i j l : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env) (data : ProbeData s r w)
    (lim : ProbeLimits B r w.length) (args : Arguments s r w i j l u) (fit : i+l ≤ w.length) (jf : j ≤ w.length) :
    let result := evenOrder (letterMask r) w (finalMask r) u i j l
    ∃ t,Lax808846Proofs.Reasoning.Run B compareEven s t (compareTime (positions r).length) ∧
      t.vars "probePatLess"=result.1.toNat ∧ t.vars "probePatEqual"=result.2.toNat := by
  intro result
  let k := commonLen w i j l
  let mid := back (letterMask r) (slice w (i+k) (l-k)) u
  have kl : k ≤ l := Nat.min_le_left ..
  have jr : j+k ≤ w.length := ((rank_lce_correct w i j (by omega) jf).1.shorten (Nat.min_le_right l _)).2.1
  obtain ⟨v,read,coord,num⟩ := middle_state_native r w u s data lim args fit jf
  obtain ⟨a,gather,values⟩ := observe_native r w u mid v (data.frame read (by decide)) lim (args.frame read (by decide)) coord num fit jr kl
  have begin := read.seq gather
  have aa := args.frame begin (by decide)
  have cc : Located a i j l k := ⟨(gather.frame_var _ (by decide)).trans coord.common,(gather.frame_var _ (by decide)).trans coord.first,
    (gather.frame_var _ (by decide)).trans coord.second,(gather.frame_var _ (by decide)).trans coord.stop⟩
  have atMid := (gather.frame_var _ (by decide)).trans num
  obtain ⟨t,close,x,y⟩ := answers_native r w u mid a lim aa cc atMid values fit kl
  have agreement := tests_agree r w u a aa cc atMid values
  exact ⟨t,(read.seq (gather.seq close)).mono (by dsimp [compareTime];omega),
    x.trans (congrArg (fun p : Bool × Bool => p.1.toNat) agreement),y.trans (congrArg (fun p : Bool × Bool => p.2.toNat) agreement)⟩
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.PrimarySearch
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries
open BoundaryHistory
variable {m q : ℕ}
def sideFlag (closed : Bool) (order : Bool × Bool) : Bool := if closed then !order.1 else !(order.1 || order.2)
def smallPrefix (closed : Bool) (actual pat : List ℕ) := if closed then decide (actual.take pat.length ≤ pat) else decide (actual.take pat.length < pat)
theorem order_flag (closed : Bool) (actual pat : List ℕ) : sideFlag closed (decide (pat < actual.take pat.length),decide (actual.take pat.length=pat))=smallPrefix closed actual pat := by
  apply Bool.eq_iff_iff.mpr
  cases closed
  · simp only [sideFlag,smallPrefix,Bool.false_eq_true,if_false,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
      not_lt,decide_eq_true_eq]
    exact lt_iff_le_and_ne.symm
  · simp [sideFlag,smallPrefix,not_lt]
theorem prefix_monotone (closed : Bool) {a b : List ℕ} (ab : a ≤ b) (pat : List ℕ) :
    smallPrefix closed b pat=true → smallPrefix closed a pat=true := by
  have le := LabelSearch.take_mono pat.length ab
  cases closed
  · exact fun h => decide_eq_true (le.trans_lt (of_decide_eq_true h))
  · exact fun h => decide_eq_true (le.trans (of_decide_eq_true h))
noncomputable def selectedBound (closed : Bool) (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) (i l : ℕ) :=
  let a := decorate δ w z
  let pat := weave δ (slice w i l) u
  LabelSearch.boundary (fun rank => smallPrefix closed (label a rank) pat) (a.length+1)
theorem rank_flag (closed : Bool) (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) {i l : ℕ} (fit : i+l ≤ w.length) (rank : ℕ) :
    let a := decorate δ w z
    let raw := startAt a rank
    sideFlag closed (suffixOrder δ w z u i l raw)=smallPrefix closed (label a rank) (weave δ (slice w i l) u) := by
  intro a raw
  have rf : raw ≤ 2*w.length+1 := (start_fits a rank).trans (decorate_length ..).le
  rw [suffix_order_correct δ w z u fit rf]
  exact order_flag .. 
theorem probe_threshold (closed : Bool) (δ : Fin q → Fin m → Fin m) (w : Word q) (z u : Fin m) (i l probe : ℕ) :
    let a := decorate δ w z
    let pat := weave δ (slice w i l) u
    (probe=0 ∨ (probe ≤ a.length+1 ∧ smallPrefix closed (label a (probe-1)) pat=true)) ↔ probe ≤ selectedBound closed δ w z u i l := by
  intro a pat
  exact LabelSearch.probe_iff _ _ (fun _ _ ab fit => prefix_monotone closed (label_sorted a ab fit) pat) _
end BackreferenceMatching.SubstringIndex.ContextQueries
end

-- BackreferenceMatching.PrimarySearchContext
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
structure Primary (s : Env) (r : Reg q) (w : Word q) (i l : ℕ) (u : States r) : Prop where
  data : ProbeData s r w
  size : s.vars "primarySize"=(coloured r w).length+1
  last : s.vars "primaryLast"=(coloured r w).length
  starts : Window s "starts" ((coloured r w).length+1) (fun k => startAt (coloured r w) k.val)
  first : s.vars "cmpI"=i
  len : s.vars "cmpLen"=l
  mask : s.vars "cmpMask"=u.val
  initial : s.vars "cmpStart"=(back (letterMask r) (slice w i l) u).val
def primaryRegs := ["primarySize","primaryLast","cmpI","cmpLen","cmpMask","cmpStart"]
theorem Primary.frame {B K i l : ℕ} {r : Reg q} {w : Word q} {u : States r} {s t : Env} {c : Com}
    (p : Primary s r w i l u) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (safe : preserves c probeRegs probeBanks=true) (fixed : preserves c primaryRegs ["starts"]=true) : Primary t r w i l u := by
  have regs := preserve_vars run fixed
  exact ⟨p.data.frame run safe,(regs _ (by decide)).trans p.size,(regs _ (by decide)).trans p.last,
    p.starts.copy (preserve_arrays run fixed _ (by decide)),(regs _ (by decide)).trans p.first,(regs _ (by decide)).trans p.len,
    (regs _ (by decide)).trans p.mask,(regs _ (by decide)).trans p.initial⟩
theorem Primary.scalar {i l : ℕ} {r : Reg q} {w : Word q} {u : States r} {s : Env} (p : Primary s r w i l u)
    (name : String) (val : ℕ) (free : name∉probeRegs++primaryRegs) : Primary (s.setVar name val) r w i l u := by
  have split : name∉probeRegs ∧ name∉primaryRegs := by simpa [not_or] using free
  have keep (x : String) (hit : x∈primaryRegs) : (s.setVar name val).vars x=s.vars x := by
    have ne : x≠name := fun e => split.2 (e ▸ hit);simp [Env.setVar,ne]
  exact ⟨p.data.scalar name val split.1,(keep _ (by decide)).trans p.size,(keep _ (by decide)).trans p.last,p.starts.setVar ..,
    (keep _ (by decide)).trans p.first,(keep _ (by decide)).trans p.len,(keep _ (by decide)).trans p.mask,(keep _ (by decide)).trans p.initial⟩
theorem choose_flag_native {B : ℕ} (closed : Bool) (s : Env) (v : Bool × Bool) (less : s.vars "probePatLess"=v.1.toNat)
    (same : s.vars "probePatEqual"=v.2.toNat) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (chooseFlag closed) s t 7 ∧ t.vars "probeOk"=(sideFlag closed v).toNat := by
  have l := read_scalar less (bool_word _ one)
  have e := read_scalar same (bool_word _ one)
  have combine := evalB_bin (op := .or) l e (by rw [or_word];exact bool_word _ one)
  have val (v : Bool) : 1-v.toNat=(!v).toNat := by cases v <;> decide
  cases closed
  · have sub := evalB_bin (op := .sub) (evalB_lit (σ := s) one) (combine.trans (congrArg some (or_word ..)))
      (show 1-(v.1 || v.2).toNat < B by rw [val];exact bool_word _ one)
    exact ⟨_,(Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") sub).mono (by decide),by simp [sideFlag,val]⟩
  · have sub := evalB_bin (op := .sub) (evalB_lit (σ := s) one) l (show 1-v.1.toNat < B by rw [val];exact bool_word _ one)
    exact ⟨_,(Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") sub).mono (by decide),by simp [sideFlag,val]⟩
theorem on_even_native {B i l raw : ℕ} (closed : Bool) (r : Reg q) (w : Word q) (u : States r) (s : Env) (info : Primary s r w i l u)
    (lim : ProbeLimits B r w.length) (fit : i+l ≤ w.length) (word : s.vars "rawProbe"=raw) (rf : raw ≤ 2*w.length+1) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (onEven closed) s t (compareTime (positions r).length+11) ∧
      t.vars "probeOk"=(sideFlag closed (evenOrder (letterMask r) w (finalMask r) u i (raw/2) l)).toNat := by
  have cap := lim.width
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "cmpJ") (evalB_bin (op := .div) (read_scalar word (by omega : raw < B))
    (evalB_lit (show 2 < B by omega)) (show raw/2 < B by omega))
  let a := s.setVar "cmpJ" (raw/2)
  have ai := info.scalar "cmpJ" (raw/2) (by decide)
  have args : Arguments a r w i (raw/2) l u := ⟨ai.first,by simp [a],ai.len,ai.mask,ai.initial⟩
  obtain ⟨v,cmp,lt,eq⟩ := compare_even_native r w u a ai.data lim args fit (by omega)
  obtain ⟨t,out,result⟩ := choose_flag_native (B := B) closed v _ lt eq (by omega)
  exact ⟨t,(set.seq (cmp.seq out)).mono (by change 4+(_+7) ≤ _;omega),result⟩
theorem raw_order_native {B i l raw : ℕ} (closed : Bool) (r : Reg q) (w : Word q) (u : States r) (s : Env) (info : Primary s r w i l u)
    (lim : ProbeLimits B r w.length) (fit : i+l ≤ w.length) (word : s.vars "rawProbe"=raw) (rf : raw ≤ 2*w.length+1) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (rawOrder closed) s t (compareTime (positions r).length+26) ∧
      t.vars "probeOk"=(sideFlag closed (suffixOrder (letterMask r) w (finalMask r) u i l raw)).toNat := by
  have cap := lim.width
  have n := decorate_length (letterMask r) w (finalMask r)
  have last : s.vars "primaryLast"=2*w.length+1 := info.last.trans n
  have val := read_scalar word (show raw < B by omega)
  have check := evalB_condEq val (read_scalar last (show 2*w.length+1 < B by omega))
  let rest := Com.ite (.eq (.and (.var "rawProbe") (.lit 1)) (.lit 0)) (onEven closed) (probeBit 0)
  by_cases endAt : raw=2*w.length+1
  · have put := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) (show 1 < B by omega))
    have go := Lax808846Proofs.Reasoning.Run.ite_true (d := rest) (check.trans (congrArg some (by simp [endAt]))) put
    exact ⟨_,go.mono (by change 4+2 ≤ _;omega),by cases closed <;> simp [sideFlag,suffixOrder,endAt]⟩
  · have e : raw&&&1=raw%2 := Nat.and_one_is_mod raw
    have odd := (evalB_bin (op := .and) val (evalB_lit (show 1 < B by omega)) (show raw&&&1 < B by rw [e];have := Nat.mod_lt raw (by decide : 0 < 2);omega)).trans (congrArg some e)
    have parity := evalB_condEq odd (evalB_lit (show 0 < B by omega))
    have wrap {t K} (r : Lax808846Proofs.Reasoning.Run B rest s t K) : Lax808846Proofs.Reasoning.Run B (rawOrder closed) s t (4+K) :=
      Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 1) (check.trans (congrArg some (by simp [endAt]))) r
    by_cases even : raw%2=0
    · obtain ⟨t,run,result⟩ := on_even_native closed r w u s info lim fit word rf
      have second := Lax808846Proofs.Reasoning.Run.ite_true (d := probeBit 0) (parity.trans (congrArg some (by simp [even]))) run
      exact ⟨t,(wrap second).mono (by change 4+(6+_) ≤ _;omega),by simpa only [suffixOrder,if_neg endAt,if_pos even] using result⟩
    · have put := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) (show 0 < B by omega))
      have second := Lax808846Proofs.Reasoning.Run.ite_false (c := onEven closed) (parity.trans (congrArg some (by simp [even]))) put
      exact ⟨_,(wrap second).mono (by change 4+(6+2) ≤ _;omega),by cases closed <;> simp [sideFlag,suffixOrder,endAt,even]⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.PrimaryBoundaryMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem read_rank_native {B i l t : ℕ} (closed : Bool) (r : Reg q) (w : Word q) (u : States r) (s : Env)
    (info : Primary s r w i l u) (lim : ProbeLimits B r w.length) (fit : i+l ≤ w.length)
    (probe : s.vars "probeLength"=t) (live : 0 < t) (upper : t ≤ (coloured r w).length+1) :
    ∃ v,Lax808846Proofs.Reasoning.Run B (readRank closed) s v (compareTime (positions r).length+31) ∧
      v.vars "probeOk"=(smallPrefix closed (label (coloured r w) (t-1)) (weave (letterMask r) (slice w i l) u)).toNat := by
  let a := coloured r w
  let raw := startAt a (t-1)
  have size : a.length=2*w.length+1 := decorate_length ..
  have cap := lim.width
  have tf : t < B := by change t ≤ a.length+1 at upper;omega
  have rank : t-1 < a.length+1 := by change t ≤ a.length+1 at upper;omega
  have rf : raw ≤ 2*w.length+1 := (start_fits a _).trans size.le
  have val := evalB_get (evalB_bin (op := .sub) (read_scalar probe tf) (evalB_lit (show 1 < B by omega)) (show t-1 < B by omega))
    (info.starts.get ⟨t-1,rank⟩) (show raw < B by omega)
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "rawProbe") val
  let p := s.setVar "rawProbe" raw
  obtain ⟨v,compare,out⟩ := raw_order_native closed r w u p (info.scalar _ _ (by decide)) lim fit (by simp [p]) rf
  have agreed := rank_flag closed (letterMask r) w (finalMask r) u fit (t-1)
  exact ⟨v,(set.seq compare).mono (by change 5+(_+26) ≤ _;omega),out.trans (congrArg Bool.toNat agreed)⟩
theorem primary_test_native {B i l t : ℕ} (closed : Bool) (r : Reg q) (w : Word q) (u : States r) (s : Env)
    (info : Primary s r w i l u) (lim : ProbeLimits B r w.length) (fit : i+l ≤ w.length) (probe : s.vars "probeLength"=t) (tf : t < B) :
    ∃ v,Lax808846Proofs.Reasoning.Run B (primaryTest closed) s v (primaryTime (positions r).length) ∧
      v.vars "probeOk"=(decide (t ≤ selectedBound closed (letterMask r) w (finalMask r) u i l)).toNat := by
  let a := coloured r w
  let target := selectedBound closed (letterMask r) w (finalMask r) u i l
  have size : a.length=2*w.length+1 := decorate_length ..
  have cap := lim.width
  have nf : a.length+1 < B := by omega
  have high := evalB_condLt (read_scalar info.size nf) (read_scalar probe tf)
  have low := evalB_condEq (read_scalar probe tf) (evalB_lit (show 0 < B by omega))
  have bound : target ≤ a.length+1 := LabelSearch.boundary_le _ _
  let rest := Com.ite (.eq (.var "probeLength") (.lit 0)) (probeBit 1) (readRank closed)
  by_cases out : a.length+1 < t
  · have outside : ¬t ≤ target := by omega
    have put := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) (show 0 < B by omega))
    have go := Lax808846Proofs.Reasoning.Run.ite_true (d := rest) (high.trans (congrArg some (by simpa [a] using (decide_eq_true out)))) put
    exact ⟨_,go.mono (by change 4+2 ≤ _;unfold primaryTime;omega),by change _=(decide (t ≤ target)).toNat;simp [outside]⟩
  · have good : t ≤ a.length+1 := by omega
    have wrap {K v} (run : Lax808846Proofs.Reasoning.Run B rest s v K) : Lax808846Proofs.Reasoning.Run B (primaryTest closed) s v (4+K) :=
      Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 0) (high.trans (congrArg some (by simpa [a] using (decide_eq_false out)))) run
    by_cases zero : t=0
    · have put := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) (show 1 < B by omega))
      have yes := Lax808846Proofs.Reasoning.Run.ite_true (d := readRank closed) (low.trans (congrArg some (by simp [zero]))) put
      exact ⟨_,(wrap yes).mono (by change 4+(4+2) ≤ _;unfold primaryTime;omega),by simp [zero]⟩
    · obtain ⟨v,read,val⟩ := read_rank_native closed r w u s info lim fit probe (by omega) good
      have go := Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 1) (low.trans (congrArg some (by simp [zero]))) read
      have criterion := probe_threshold closed (letterMask r) w (finalMask r) u i l t
      have test : smallPrefix closed (label a (t-1)) (weave (letterMask r) (slice w i l) u)=decide (t ≤ target) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change smallPrefix closed (label a (t-1)) (weave (letterMask r) (slice w i l) u)=true ↔ t ≤ target
        change (t=0 ∨ t ≤ a.length+1 ∧ smallPrefix closed (label a (t-1)) (weave (letterMask r) (slice w i l) u)=true) ↔ t ≤ target at criterion
        simpa only [zero,false_or,good,true_and] using criterion
      exact ⟨v,(wrap go).mono (by change 4+(4+(_+31)) ≤ _;unfold primaryTime;omega),val.trans (congrArg Bool.toNat test)⟩
theorem primary_bound_native {B i l R : ℕ} (closed : Bool) (r : Reg q) (w : Word q) (u : States r) (s : Env)
    (info : Primary s r w i l u) (lim : ProbeLimits B r w.length) (fit : i+l ≤ w.length)
    (rounds : s.vars "searchRounds"=R) (stride : s.vars "initialStride"=2^R) (rf : R < B)
    (range : (coloured r w).length+1 < 2^R) (room : (coloured r w).length+1+2^R < B) :
    ∃ v,Lax808846Proofs.Reasoning.Run B (boundaryCode (primaryTest closed)) s v (boundTime (positions r).length R) ∧
      Primary v r w i l u ∧ v.vars "searchBest"=selectedBound closed (letterMask r) w (finalMask r) u i l := by
  let target := selectedBound closed (letterMask r) w (finalMask r) u i l
  have small : target ≤ (coloured r w).length+1 := LabelSearch.boundary_le _ _
  apply boundary_native (primaryTest closed) (fun v => Primary v r w i l u) _ _ _ s info rounds stride (by omega) (small.trans_lt range) rf
    (by have := lim.width;omega)
  · intro v h key hk value
    apply h.scalar
    simp only [searchScalars,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> decide
  · intro key hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> cases closed <;> decide
  · intro v valid t p tf
    obtain ⟨z,run,result⟩ := primary_test_native closed r w u v valid lim fit p tf
    exact ⟨z,run,valid.frame run (by cases closed <;> decide) (by cases closed <;> decide),result⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.GapBottomMachine
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
theorem bottom_pass_native {B m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env)
    (input : LayerInput s δ w m f) (lim : Limits B q w.length m) (ff : f < m) (maps : ∀ a v,v < m → δ a v < m) :
    ∃ t,Lax808846Proofs.Reasoning.Run B bottomPass s t ((91*m+68)*w.length+25*m+25) ∧
      Rows t "gapWeights" (WidthRow δ m f w) (w.length+1) ∧ Rows t "gapLinks" (LinkRow δ m f w) w.length ∧
      Window t "groupEnds" m (WidthRow δ m f w w.length) := by
  let I k (v : Env) := v.vars "gpLayer"=k ∧ LayerInput v δ w m f ∧ Rows v "gapWeights" (WidthRow δ m f w) k ∧
    Rows v "gapLinks" (LinkRow δ m f w) k ∧ Window v "groupEnds" m (WidthRow δ m f w k)
  obtain ⟨v,mark,seed⟩ := marker_native s input.width input.terminal lim.width ff (input.room _)
  have init : I 0 (v.setVar "gpLayer" 0) := ⟨by simp,(input.after mark (by decide)).counter _,by intro k hk;omega,
    by intro k hk;omega,(seed.setVar "gpLayer" 0).map (fun c => by change pointWeight f _=reverseWidths δ m f w 0 _;rw [reverse_zero])⟩
  have step k (live : k < w.length) u (inv : I k u) :
      ∃ t,Lax808846Proofs.Reasoning.Run B bottomLevel u t (91*m+60) ∧ t.vars "gpLayer"=k ∧ I (k+1) (t.setVar "gpLayer" (k+1)) := by
    obtain ⟨ix,ui,ws,ls,row⟩ := inv
    obtain ⟨t,run,weights,links,next⟩ := bottom_level_native δ w u ui lim ix live ff maps ws ls row
    exact ⟨t,run,(run.frame_var _ (by decide)).trans ix,by simp,(ui.after run (by decide)).counter _,
      weights.copy rfl,links.copy rfl,next.setVar ..⟩
  obtain ⟨u,loop,ix,ui,weights,links,root⟩ := for_range "gpLayer" "gpN" bottomLevel I
    (by have := lim.text;omega) (fun _ _ h => ⟨h.1,h.2.1.length⟩) step v init
  obtain ⟨t,save,all,_⟩ := save_level_native "groupEnds" "gapWeights" (by decide) δ w u ui lim ix (le_refl w.length) _
    weights root (fun c => (width_bound δ m f w _ _ c.isLt ff maps).trans_lt lim.text)
  exact ⟨t,(mark.seq (loop.seq save)).mono (by simp only [Nat.add_mul];omega),all,links.copy (save.frame_arr _ (by decide)),root.copy (save.frame_arr _ (by decide))⟩
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.GapRootMachine
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem root_prefix_native {B m : ℕ} (size : ℕ → ℕ) (s : Env) (len : s.vars "length"=m) (mf : m < B)
    (root : Window s "groupEnds" m (fun c => size c.val)) (cap : rootOffset size m < B) (room : m ≤ (s.arrs "gapCurrent").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B makeRoot s t (18*m+8) ∧ Window t "gapCurrent" m (fun c => rootOffset size c.val) := by
  let I k (v : Env) := v.vars "gpC"=k ∧ v.vars "length"=m ∧ v.vars "gpSum"=rootOffset size k ∧
    Window v "groupEnds" m (fun c => size c.val) ∧ m ≤ (v.arrs "gapCurrent").length ∧
    ∀ i : Fin m,i.val < k → (v.arrs "gapCurrent")[i.val]?=some (rootOffset size i.val)
  let a := s.setVar "gpSum" 0
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "gpSum") (evalB_lit (σ := s) (show 0 < B by omega))
  have init : I 0 (a.setVar "gpC" 0) := ⟨by simp,by simpa [a] using len,by simp [a,rootOffset],
    (root.setVar "gpSum" 0).setVar "gpC" 0,room,by intro _ h; omega⟩
  have step k (live : k < m) v (inv : I k v) :
      ∃ t,Lax808846Proofs.Reasoning.Run B rootBody v t 10 ∧ t.vars "gpC"=k ∧ I (k+1) (t.setVar "gpC" (k+1)) := by
    obtain ⟨idx,length,total,values,space,past⟩ := inv
    have plus : rootOffset size (k+1)=rootOffset size k+size k := Finset.sum_range_succ _ _
    have fit := (offset_mono size (show k+1 ≤ m from live)).trans_lt cap
    have small : rootOffset size k < B := (offset_mono size live.le).trans_lt cap
    have put := Lax808846Proofs.Reasoning.Run.store (a := "gapCurrent") (read_scalar idx (live.trans mf))
      (read_scalar total small) (live.trans_le space)
    let u := v.setArr "gapCurrent" k (rootOffset size k)
    have add := Lax808846Proofs.Reasoning.Run.assign (x := "gpSum") (evalB_bin (op := .add)
      (read_scalar (show u.vars "gpSum"=rootOffset size k from total) small) (evalB_get
      (read_scalar (show u.vars "gpC"=k from idx) (live.trans mf)) ((values.other k (rootOffset size k) (by decide)).get ⟨k,live⟩)
      (show size k < B by omega)) (show rootOffset size k+size k < B by omega))
    let z := u.setVar "gpSum" (rootOffset size k+size k)
    have run : Lax808846Proofs.Reasoning.Run B rootBody v z 10 := (put.seq add).mono (by decide)
    refine ⟨z,run,(run.frame_var _ (by decide)).trans idx,by simp,by simpa using (run.frame_var _ (by decide)).trans length,
      by simp [z,plus],(values.copy (run.frame_arr _ (by decide))).setVar ..,?_,?_⟩
    · change m ≤ (z.arrs "gapCurrent").length;rw [array_length run];exact space
    · intro j before
      change ((v.arrs "gapCurrent").set k (rootOffset size k))[j.val]?=_
      by_cases eq : k=j.val
      · rw [eq];exact List.getElem?_set_self (j.isLt.trans_le space)
      · rw [List.getElem?_set_ne eq];exact past j (by omega)
  obtain ⟨t,loop,_,_,_,_,space,all⟩ := for_range "gpC" "length" rootBody I mf (fun _ _ h => ⟨h.1,h.2.1⟩) step a init
  exact ⟨t,(set.seq loop).mono (by change 2+((10+8)*m+6) ≤ _;omega),space,fun i => all i i.isLt⟩
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.GapTopStep
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
theorem link_base_native {B k m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env)
    (input : LayerInput s δ w m f) (lim : Limits B q w.length m) (atLayer : s.vars "gpLayer"=k) (live : k < w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B setLinkBase s t 8 ∧ t.vars "gpLinkBase"=(w.length-(k+1))*m := by
  have lf := lim.text
  have sub := evalB_bin (op := .sub) (read_scalar input.length (by omega)) (evalB_bin (op := .add) (read_scalar atLayer (by omega))
    (evalB_lit (show 1 < B by omega)) (show k+1 < B by omega)) (show w.length-(k+1) < B by omega)
  have addr := (Nat.mul_le_mul_right m (show w.length-(k+1) ≤ w.length+1 by omega)).trans_lt lim.table
  exact ⟨_,Lax808846Proofs.Reasoning.Run.assign (evalB_bin (op := .mul) sub (read_scalar input.width lim.width) addr),by simp⟩
theorem move_children_native {B k m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env)
    (input : LayerInput s δ w m f) (lim : Limits B q w.length m) (live : k < w.length) (ff : f < m)
    (maps : ∀ a v,v < m → δ a v < m) (parents : s.vars "gpParentBase"=(w[k]).val*m) (base : s.vars "gpLinkBase"=(w.length-(k+1))*m)
    (links : Rows s "gapLinks" (LinkRow δ m f w) w.length) (row : Window s "gapCurrent" m (BeginRow δ m f w k)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B moveChildren s t (21*m+6) ∧ Window t "gapNext" m (BeginRow δ m f w (k+1)) := by
  let a := w[k]
  let j := w.length-(k+1)
  have jf : j < w.length := by dsimp [j];omega
  have pcap : a.val*m+m < B := by rw [←Nat.succ_mul];exact (Nat.mul_le_mul_right m (show a.val+1 ≤ q+1 by have := a.isLt;omega)).trans_lt lim.lookup
  have rcap : j*m+m < B := by rw [←Nat.succ_mul];exact (Nat.mul_le_mul_right m (show j+1 ≤ w.length+1 by omega)).trans_lt lim.table
  have keys := ReadAt.scalar (B := B) (n := m) (dst := "gapNext") "gpParentBase" (a.val*m) (by decide) parents (by omega)
  have off := ReadAt.scalar (B := B) (n := m) (dst := "gapNext") "gpLinkBase" (j*m) (by decide) base (by omega)
  have ix := ReadAt.index (s := s) (dst := "gapNext") lim.width
  have pidx := ReadAt.bin .add keys ix (fun i => by change a.val*m+i.val < B;have := i.isLt;omega)
  have ridx := ReadAt.bin .add off ix (fun i => by change j*m+i.val < B;have := i.isLt;omega)
  let dest (i : Fin m) : Fin m := ⟨δ a i.val,maps _ _ i.isLt⟩
  have parent := pidx.load (show "gapParents"≠"gapNext" by decide) (input.parent a) (fun i => (dest i).isLt.trans lim.width)
  have starts (x : ℕ) (xf : x ≤ w.length) (i : Fin m) : BeginRow δ m f w x i < B := by
    have b := begin_bounded δ m f w xf ff maps i.val i.isLt
    exact (Nat.le_of_add_right_le b).trans_lt lim.text
  have beginRead := parent.get (idx := dest) row (by decide) (fun i => starts k live.le (dest i))
  have relatives := ridx.load (show "gapLinks"≠"gapNext" by decide) (links j jf)
    (fun i => (relative_bound δ m f w jf i.isLt ff maps).trans_lt lim.text)
  have add := ReadAt.bin .add beginRead relatives (fun i => by
    change startsAt δ m f w k (δ a i.val)+relativeAt δ m f w j i.val < B
    rw [←forward_step δ m f w live];exact starts (k+1) live i)
  obtain ⟨t,run,written⟩ := map_native "gapNext" _ childValue input.width lim.width (input.room _) add
  exact ⟨t,run.mono (by change (10+childValue.size)*m+6 ≤ _;exact Nat.add_le_add_right (Nat.mul_le_mul_right m (by decide)) _),
    written.map (fun i => (forward_step δ m f w live i.val).symm)⟩
theorem top_level_native {B k m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env) (input : LayerInput s δ w m f)
    (lim : Limits B q w.length m) (atLayer : s.vars "gpLayer"=k) (live : k < w.length) (ff : f < m) (maps : ∀ a v,v < m → δ a v < m)
    (past : Rows s "gapStart" (BeginRow δ m f w) k) (row : Window s "gapCurrent" m (BeginRow δ m f w k))
    (links : Rows s "gapLinks" (LinkRow δ m f w) w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B topLevel s t (47*m+42) ∧ Rows t "gapStart" (BeginRow δ m f w) (k+1) ∧
      Window t "gapCurrent" m (BeginRow δ m f w (k+1)) := by
  have fits (x : ℕ) (xf : x ≤ w.length) (i : Fin m) : BeginRow δ m f w x i < B :=
    (Nat.le_of_add_right_le (begin_bounded δ m f w xf ff maps _ i.isLt)).trans_lt lim.text
  obtain ⟨v,save,rows,_⟩ := save_level_native "gapCurrent" "gapStart" (by decide) δ w s input lim atLayer live.le _ past row (fits _ live.le)
  have vi := input.after save (by decide)
  obtain ⟨u,choose,pbase⟩ := choose_parents_native false δ w v vi lim ((save.frame_var _ (by decide)).trans atLayer) live
  have ui := vi.after choose (by decide)
  have before := save.seq choose
  obtain ⟨a,offset,rbase⟩ := link_base_native δ w u ui lim ((before.frame_var _ (by decide)).trans atLayer) live
  have prep := before.seq offset
  have ai := ui.after offset (by decide)
  obtain ⟨z,move,next⟩ := move_children_native δ w a ai lim live ff maps ((offset.frame_var _ (by decide)).trans pbase) rbase
    (links.copy (prep.frame_arr _ (by decide))) (row.copy (prep.frame_arr _ (by decide)))
  obtain ⟨t,copy,published⟩ := copy_range (show "gapNext"≠"gapCurrent" by decide) next (fits _ live)
    ((move.frame_var _ (by decide)).trans ai.width) lim.width (by rw [array_length move];exact ai.room _)
  have tail := choose.seq (offset.seq (move.seq copy))
  exact ⟨t,(save.seq tail).mono (by omega),rows.copy (tail.frame_arr _ (by decide)),published⟩
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.GapIndexMachine
section
namespace BackreferenceMatching.SubstringIndex.LayerGap.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
variable {q : ℕ}
theorem top_pass_native {B m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env) (input : LayerInput s δ w m f)
    (lim : Limits B q w.length m) (ff : f < m) (maps : ∀ a v,v < m → δ a v < m)
    (root : Window s "groupEnds" m (WidthRow δ m f w w.length)) (allLinks : Rows s "gapLinks" (LinkRow δ m f w) w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B topPass s t ((47*m+50)*w.length+32*m+25) ∧
      Rows t "gapStart" (BeginRow δ m f w) (w.length+1) := by
  let I k (v : Env) := v.vars "gpLayer"=k ∧ LayerInput v δ w m f ∧ Rows v "gapLinks" (LinkRow δ m f w) w.length ∧
    Rows v "gapStart" (BeginRow δ m f w) k ∧ Window v "gapCurrent" m (BeginRow δ m f w k)
  have words : Window s "groupEnds" m (fun c => weight δ m f w c.val) := root.map (fun i => by simp [WidthRow,reverseWidths,widths])
  have bound : rootOffset (weight δ m f w) m < B := by rw [show rootOffset (weight δ m f w) m=w.length+1 from weight_total δ m f w ff maps];exact lim.text
  obtain ⟨v,prefixRun,starts⟩ := root_prefix_native (weight δ m f w) s input.width lim.width words bound (input.room _)
  have init : I 0 (v.setVar "gpLayer" 0) := ⟨by simp,(input.after prefixRun (by decide)).counter _,
    allLinks.copy (prefixRun.frame_arr _ (by decide)),by intro k hk;omega,(starts.setVar "gpLayer" 0).map (fun i => by cases w <;> rfl)⟩
  have step k (live : k < w.length) u (inv : I k u) :
      ∃ t,Lax808846Proofs.Reasoning.Run B topLevel u t (47*m+42) ∧ t.vars "gpLayer"=k ∧ I (k+1) (t.setVar "gpLayer" (k+1)) := by
    obtain ⟨index,ui,links,past,row⟩ := inv
    obtain ⟨t,run,table,next⟩ := top_level_native δ w u ui lim index live ff maps past row links
    exact ⟨t,run,(run.frame_var _ (by decide)).trans index,by simp,(ui.after run (by decide)).counter _,
      links.copy (run.frame_arr _ (by decide)),table.copy rfl,next.setVar ..⟩
  obtain ⟨u,loop,ix,ui,_,rows,last⟩ := for_range "gpLayer" "gpN" topLevel I (by have := lim.text;omega)
    (fun _ _ h => ⟨h.1,h.2.1.length⟩) step v init
  obtain ⟨t,save,table,_⟩ := save_level_native "gapCurrent" "gapStart" (by decide) δ w u ui lim ix (le_refl w.length) _ rows last
    (fun i => (Nat.le_of_add_right_le (begin_bounded δ m f w (le_refl w.length) ff maps _ i.isLt)).trans_lt lim.text)
  exact ⟨t,(prefixRun.seq (loop.seq save)).mono (by simp only [Nat.add_mul];omega),table⟩
structure GapIndex (s : Env) (δ : Fin q → ℕ → ℕ) (w : Word q) (m f : ℕ) : Prop where
  widths : ∀ x,x ≤ w.length → ∀ c : Fin m,(s.arrs "gapWeights")[(w.length-x)*m+c.val]?=some (LayerGap.widths δ m f w x c.val)
  starts : ∀ x,x ≤ w.length → ∀ c : Fin m,(s.arrs "gapStart")[x*m+c.val]?=some (startsAt δ m f w x c.val)
/-- Construct both coordinates of every layered endpoint interval in two
passes over the input. Each layer uses linear work in the number of masks. -/
theorem build_gap_native {B m f : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env) (input : LayerInput s δ w m f)
    (lim : Limits B q w.length m) (ff : f < m) (maps : ∀ a v,v < m → δ a v < m) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildGap s t ((138*m+118)*w.length+57*m+50) ∧ GapIndex t δ w m f := by
  obtain ⟨u,left,ws,ls,root⟩ := bottom_pass_native δ w s input lim ff maps
  obtain ⟨t,right,index⟩ := top_pass_native δ w u (input.after left (by decide)) lim ff maps root ls
  refine ⟨t,(left.seq right).mono (by simp only [Nat.add_mul,Nat.mul_assoc];omega),?_,fun x xf c => index _ (by omega) c⟩
  intro x xf c
  rw [right.frame_arr _ (by decide)]
  have value := ws (w.length-x) (by omega) c
  simpa only [WidthRow,reverseWidths,Nat.sub_sub_self xf] using value
end BackreferenceMatching.SubstringIndex.LayerGap.Native
end

-- BackreferenceMatching.WaveletReadMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure Tables (s : Env) (H : ℕ) (w : List ℕ) : Prop where
  powers : ∀ h,h < H → (s.arrs "powers")[h]?=some (2^h)
  zeros : ∀ k,k < H → ∀ i,i ≤ w.length → (s.arrs "wvRows")[k*(w.length+1)+i]?=some (column H w k i)
structure Header (s : Env) (H n : ℕ) : Prop where
  height : s.vars "wvHeight"=H
  width : s.vars "wvWidth"=n+1
  length : s.vars "wvLen"=n
structure Registers (s : Env) (c : Cursor) : Prop where
  lo : s.vars "wvLo"=c.lo
  hi : s.vars "wvHi"=c.hi
  key : s.vars "wvKey"=c.key
  count : s.vars "wvCount"=c.count
structure Readings (s : Env) (p a b total : ℕ) : Prop where
  power : s.vars "wvP"=p
  lower : s.vars "wvLowZeros"=a
  upper : s.vars "wvHighZeros"=b
  total : s.vars "wvZeroEnd"=total
theorem load_native {B H k : ℕ} (w : List ℕ) (c : Cursor) (s : Env) (data : Tables s H w) (header : Header s H w.length)
    (regs : Registers s c) (step : s.vars "wvLevel"=k) (active : k < H)
    (lo : c.lo ≤ c.hi) (hi : c.hi ≤ w.length) (levels : H < B) (powerFit : 2^H < B)
    (capacity : (H+1)*(w.length+1) < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B loadRow s t 30 ∧ Readings t (2^(H-(k+1))) (column H w k c.lo)
      (column H w k c.hi) (column H w k w.length) := by
  let p := 2^(H-(k+1))
  let base := k*(w.length+1)
  have stepFit : k+1 < B := by omega
  have stride : w.length+1 < B := by rw [Nat.succ_mul] at capacity; omega
  have addr (i : ℕ) (ok : i ≤ w.length) : base+i < B := by
    have upper := Nat.mul_le_mul_right (w.length+1) (show k+1 ≤ H+1 by omega)
    rw [Nat.succ_mul] at upper
    dsimp [base]
    omega
  have pf : p < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le H (k+1))).trans_lt powerFit
  have next := evalB_bin (op := .add) (read_scalar step (by omega)) (evalB_lit (show 1 < B by omega)) stepFit
  have exponent := evalB_bin (op := .sub) (read_scalar header.height levels) next (show H-(k+1) < B by omega)
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "wvP") (evalB_get exponent (data.powers (H-(k+1)) (by omega)) pf)
  let a := s.setVar "wvP" p
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "wvRow") (evalB_bin (op := .mul)
    (read_scalar (show a.vars "wvLevel"=k by simpa [a] using step) (by omega))
    (read_scalar (show a.vars "wvWidth"=w.length+1 by simpa [a] using header.width) stride)
    (show base < B by simpa using addr 0 (Nat.zero_le _)))
  let t := a.setVar "wvRow" base
  have get (u : Env) (name : String) (i : ℕ) (inside : i ≤ w.length) (cell : u.vars name=i)
      (offset : u.vars "wvRow"=base) (mem : u.arrs "wvRows"=s.arrs "wvRows") :
      (zeroAt name).evalB B u=some (column H w k i) := by
    have lim := column_bound H w k i
    exact evalB_get (evalB_bin (op := .add) (read_scalar offset (by simpa using addr 0 (Nat.zero_le _)))
      (read_scalar cell (by omega)) (addr i inside)) (by rw [mem]; exact data.zeros _ active _ inside) (by omega)
  have third := Lax808846Proofs.Reasoning.Run.assign (x := "wvLowZeros")
    (get t "wvLo" c.lo (lo.trans hi) (by simpa [t,a] using regs.lo) (by simp [t]) rfl)
  let v := t.setVar "wvLowZeros" (column H w k c.lo)
  have fourth := Lax808846Proofs.Reasoning.Run.assign (x := "wvHighZeros")
    (get v "wvHi" c.hi hi (by simpa [v,t,a] using regs.hi) (by simp [v,t]) rfl)
  let z := v.setVar "wvHighZeros" (column H w k c.hi)
  have fifth := Lax808846Proofs.Reasoning.Run.assign (x := "wvZeroEnd")
    (get z "wvLen" w.length (le_refl _) (by simpa [z,v,t,a] using header.length) (by simp [z,v,t]) rfl)
  exact ⟨_,(first.seq (second.seq (third.seq (fourth.seq fifth)))).mono (by decide),
    by simp [z,v,t,a,p],by simp [z,v],by simp [z],by simp⟩
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.WaveletMoveMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem move_native {B p za zb total : ℕ} (c : Cursor) (s : Env) (regs : Registers s c) (reads : Readings s p za zb total)
    (lf : c.lo < B) (rf : c.hi < B) (kf : c.key < B) (cf : c.count < B) (pf : p < B)
    (af : za < B) (bf : zb < B) (tf : total < B) (mf : (move p za zb total c).count < B)
    (lout : (move p za zb total c).lo < B) (rout : (move p za zb total c).hi < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B moveCode s t 30 ∧ Registers t (move p za zb total c) := by
  have cmp := evalB_condLt (read_scalar regs.key kf) (read_scalar reads.power pf)
  by_cases lower : c.key < p
  · let a := s.setVar "wvLo" za
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "wvLo") (read_scalar reads.lower af)
    have second := Lax808846Proofs.Reasoning.Run.assign (x := "wvHi")
      (read_scalar (show a.vars "wvHighZeros"=zb by simpa [a] using reads.upper) bf)
    have run := Lax808846Proofs.Reasoning.Run.ite_true (d := upperHalf) (cmp.trans (congrArg some (by simp [lower]))) (first.seq second)
    exact ⟨_,run.mono (by decide),by simp [a,move,lower],by simp [move,lower],by simpa [a,move,lower] using regs.key,by simpa [a,move,lower] using regs.count⟩
  · simp only [move,if_neg lower] at mf lout rout
    let n := c.count+(zb-za)
    let a := s.setVar "wvCount" n
    let v := a.setVar "wvLo" (total+(c.lo-za))
    let z := v.setVar "wvHi" (total+(c.hi-zb))
    have count := Lax808846Proofs.Reasoning.Run.assign (x := "wvCount") (evalB_bin (op := .add) (read_scalar regs.count cf)
      (evalB_bin (op := .sub) (read_scalar reads.upper bf) (read_scalar reads.lower af) (show zb-za < B by omega)) mf)
    have onesRead (env : Env) (slot before : String) (i j : ℕ) (index : env.vars slot=i) (zeros : env.vars before=j)
        (anchor : env.vars "wvZeroEnd"=total) (ib : i < B) (jb : j < B) (out : total+(i-j) < B) :
        (positionInOnes slot before).evalB B env=some (total+(i-j)) :=
      evalB_bin (op := .add) (read_scalar anchor tf) (evalB_bin (op := .sub) (read_scalar index ib) (read_scalar zeros jb) (show i-j < B by omega)) out
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "wvLo") (onesRead a "wvLo" "wvLowZeros" c.lo za
      (by simpa [a] using regs.lo) (by simpa [a] using reads.lower) (by simpa [a] using reads.total) lf af lout)
    have second := Lax808846Proofs.Reasoning.Run.assign (x := "wvHi") (onesRead v "wvHi" "wvHighZeros" c.hi zb
      (by simpa [a,v] using regs.hi) (by simpa [a,v] using reads.upper) (by simpa [a,v] using reads.total) rf bf rout)
    have key := Lax808846Proofs.Reasoning.Run.assign (x := "wvKey") (evalB_bin (op := .sub)
      (read_scalar (show z.vars "wvKey"=c.key by simpa [z,v,a] using regs.key) kf)
      (read_scalar (show z.vars "wvP"=p by simpa [z,v,a] using reads.power) pf) (show c.key-p < B by omega))
    have run := Lax808846Proofs.Reasoning.Run.ite_false (c := lowerHalf) (cmp.trans (congrArg some (by simp [lower]))) (count.seq (first.seq (second.seq key)))
    exact ⟨_,run.mono (by decide),by simp [z,v,move,lower],by simp [z,move,lower],by simp [move,lower],by simp [z,v,a,n,move,lower]⟩
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.WaveletQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem keepRegs {s t : Env} {c : Cursor} (r : Registers s c)
    (eq : ∀ z∈["wvLo","wvHi","wvKey","wvCount"],t.vars z=s.vars z) : Registers t c :=
  ⟨(eq _ (by decide)).trans r.lo,(eq _ (by decide)).trans r.hi,(eq _ (by decide)).trans r.key,(eq _ (by decide)).trans r.count⟩
private theorem keepHead {s t : Env} {h n : ℕ} (r : Header s h n)
    (eq : ∀ z∈["wvHeight","wvWidth","wvLen"],t.vars z=s.vars z) : Header t h n :=
  ⟨(eq _ (by decide)).trans r.height,(eq _ (by decide)).trans r.width,(eq _ (by decide)).trans r.length⟩
private theorem keepData {s t : Env} {H : ℕ} {w : List ℕ} (r : Tables s H w) (eq : ∀ z,t.arrs z=s.arrs z) : Tables t H w :=
  ⟨fun h hf => by rw [eq]; exact r.powers _ hf,fun k kf i lim => by rw [eq]; exact r.zeros _ kf _ lim⟩
theorem finish_native {B : ℕ} (c : Cursor) (s : Env) (r : Registers s c) (lf : c.lo < B) (hf : c.hi < B)
    (key : c.key < B) (count : c.count+c.hi < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B finishCode s t 10 ∧ t.vars "wvCount"=c.count+(if c.key=0 then 0 else c.hi-c.lo) := by
  have cmp := evalB_condEq (read_scalar r.key key) (evalB_lit (show 0 < B by omega))
  by_cases zero : c.key=0
  · have go := Lax808846Proofs.Reasoning.Run.ite_true (d := Com.assign "wvCount" (.add (.var "wvCount") (.sub (.var "wvHi") (.var "wvLo"))))
      (cmp.trans (congrArg some (by simp [zero]))) Lax808846Proofs.Reasoning.Run.skip
    exact ⟨_,go.mono (by decide),by simpa [zero] using r.count⟩
  · have set := Lax808846Proofs.Reasoning.Run.assign (x := "wvCount") (evalB_bin (op := .add) (read_scalar r.count (by omega))
      (evalB_bin (op := .sub) (read_scalar r.hi hf) (read_scalar r.lo lf) (show c.hi-c.lo < B by omega))
      (show c.count+(c.hi-c.lo) < B by omega))
    have go := Lax808846Proofs.Reasoning.Run.ite_false (c := .skip) (cmp.trans (congrArg some (by simp [zero]))) set
    exact ⟨_,go.mono (by decide),by simp [zero,Bop.apply]⟩
/-- Range counting on the physical prefix tables executes one bounded RAM
iteration per bit of the point's second coordinate. -/
theorem query_native {B H : ℕ} (w : List ℕ) (initial : Cursor) (s : Env) (data : Tables s H w) (header : Header s H w.length)
    (ready : Registers s initial) (start : initial.count=0) (ordered : initial.lo ≤ initial.hi) (fits : initial.hi ≤ w.length)
    (key : initial.key < B) (levels : H < B) (power : 2^H < B) (capacity : (H+1)*(w.length+1) < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B queryCode s t (68*H+16) ∧ t.vars "wvCount"=below H w initial.lo initial.hi initial.key := by
  let I k (v : Env) := v.vars "wvLevel"=k ∧ Header v H w.length ∧ Tables v H w ∧
    ∃ c,Registers v c ∧ c.lo ≤ c.hi ∧ c.hi ≤ w.length ∧ c.key ≤ initial.key ∧ c.count ≤ k*w.length ∧
      answer H w k c=below H w initial.lo initial.hi initial.key
  have init : I 0 (s.setVar "wvLevel" 0) := ⟨by simp,keepHead header (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz; rcases hz with rfl|rfl|rfl <;> simp),
    keepData data (fun _ => rfl),initial,keepRegs ready (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz; rcases hz with rfl|rfl|rfl|rfl <;> simp),
    ordered,fits,le_refl _,by simp [start],by simp [answer,rowAt,start]⟩
  have bound {k : ℕ} (kf : k ≤ H) : k*w.length+w.length < B := by
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul (show k+1 ≤ H+1 by omega) (show w.length ≤ w.length+1 by omega)).trans_lt capacity
  have body k (act : k < H) v (inv : I k v) :
      ∃ t,Lax808846Proofs.Reasoning.Run B levelCode v t 60 ∧ t.vars "wvLevel"=k ∧ I (k+1) (t.setVar "wvLevel" (k+1)) := by
    obtain ⟨index,head,tables,c,r,ab,bf,yf,acc,spec⟩ := inv
    let z := nextCursor H w k c
    obtain ⟨d,read,words⟩ := load_native w c v tables head r index act ab bf levels power capacity
    have regs := keepRegs r (t := d) (by intro a mem; apply read.frame_var; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl|rfl <;> decide)
    have size := bound act.le
    have after := move_fits H w k c ab bf
    change z.lo ≤ z.hi ∧ z.hi ≤ w.length ∧ z.key ≤ c.key ∧ z.count ≤ c.count+w.length at after
    have pf : 2^(H-(k+1)) < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le H _)).trans_lt power
    have small (i : ℕ) : column H w k i < B := (column_bound H w k i).trans_lt ((Nat.min_le_right _ _).trans_lt (by omega : w.length < B))
    obtain ⟨t,move,regOut⟩ := move_native c d regs words (by omega) (by omega) (by omega) (by omega) pf (small _) (small _) (small _)
      (show z.count < B by omega) (show z.lo < B by omega) (show z.hi < B by omega)
    have both := read.seq move
    have free := both.frame_var "wvLevel" (by decide)
    have nextHead := keepHead head (t := t) (by intro a mem; apply both.frame_var; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl <;> decide)
    have nextTables := keepData tables (t := t) (fun a => both.frame_arr a (by change a∉([] : List String); simp))
    refine ⟨t,both,free.trans index,by simp,keepHead nextHead ?_,keepData nextTables (fun _ => rfl),z,keepRegs regOut ?_,
      after.1,after.2.1,after.2.2.1.trans yf,?_,(move_correct H w k c act).trans spec⟩
    · intro a mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl <;> simp
    · intro a mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl|rfl <;> simp
    · rw [Nat.succ_mul]; omega
  obtain ⟨v,run,_,_,_,c,regs,ab,bf,yf,acc,spec⟩ := for_range "wvLevel" "wvHeight" levelCode I levels (fun _ _ h => ⟨h.1,h.2.1.height⟩) body s init
  have enough := bound (le_refl H)
  obtain ⟨t,last,out⟩ := finish_native (B := B) c v regs (by omega) (by omega) (by omega) (by omega)
  exact ⟨t,(run.seq last).mono (by change (60+8)*H+6+10 ≤ 68*H+16; omega),out.trans (by simpa [answer,below] using spec)⟩
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.WaveletPrefixMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem zeros_succ (p : ℕ) (w : List ℕ) (i : Fin w.length) :
    zeros p w (i.val+1) = zeros p w i.val + (if w[i.val] < p then 1 else 0) := by
  have split : w.take (i.val+1)=w.take i.val++[w[i.val]] := by simpa [List.getElem?_eq_getElem i.isLt] using List.take_concat_get w i
  rw [zeros,split,low_append,List.length_append]
  by_cases lt : w[i.val] < p <;> simp [zeros,low,lt]
theorem prefix_native {B p : ℕ} (w : List ℕ) (s : Env) (size : s.vars "wvLen"=w.length) (bit : s.vars "wvP"=p)
    (pf : p < B) (cap : w.length+1 < B) (words : ∀ v∈w,v < B) (values : Window s "wvValues" w.length (fun i => w[i.val]))
    (space : w.length+1 ≤ (s.arrs "wvCounts").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B makePrefix s t (30*w.length+15) ∧
      Window t "wvCounts" (w.length+1) (fun i => zeros p w i.val) := by
  let I k (v : Env) := v.vars "wvScan"=k ∧ v.vars "wvLen"=w.length ∧ v.vars "wvP"=p ∧ v.vars "wvSum"=zeros p w k ∧
    Window v "wvValues" w.length (fun i => w[i.val]) ∧ w.length+1 ≤ (v.arrs "wvCounts").length ∧
    ∀ j,j < k → (v.arrs "wvCounts")[j]?=some (zeros p w j)
  let a := s.setVar "wvSum" 0
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "wvSum") (evalB_lit (σ := s) (show 0 < B by omega))
  have start : I 0 (a.setVar "wvScan" 0) := ⟨by simp,by simpa [a] using size,by simpa [a] using bit,by simp [a,zeros,low],(values.setVar ..).setVar ..,space,fun _ h => by omega⟩
  have small (i : ℕ) : zeros p w i ≤ w.length := by
    exact (List.length_filter_le _ _).trans (by simp)
  have step k (live : k < w.length) v (inv : I k v) :
      ∃ u,Lax808846Proofs.Reasoning.Run B prefixBody v u 16 ∧ u.vars "wvScan"=k ∧ I (k+1) (u.setVar "wvScan" (k+1)) := by
    obtain ⟨idx,count,power,old,row,room,previous⟩ := inv
    let i : Fin w.length := ⟨k,live⟩
    let b := v.setArr "wvCounts" k (zeros p w k)
    have zf := (small k).trans_lt (show w.length < B by omega)
    have store := Lax808846Proofs.Reasoning.Run.store (a := "wvCounts") (read_scalar idx (by omega : k < B)) (read_scalar old zf)
      (show k < (v.arrs "wvCounts").length by omega)
    have ch := evalB_get (read_scalar (show b.vars "wvScan"=k from idx) (by omega : k < B))
      (show (b.arrs "wvValues")[k]?=some w[k] by simpa [b] using row.get i) (words _ (List.getElem_mem ..))
    have flag := evalB_condLt ch (read_scalar (show b.vars "wvP"=p from power) pf)
    have kept (j : ℕ) (jl : j < k+1) : (b.arrs "wvCounts")[j]?=some (zeros p w j) := by
      by_cases eq : k=j
      · subst j; exact List.getElem?_set_self (by omega)
      · change ((v.arrs "wvCounts").set k (zeros p w k))[j]?=_
        rw [List.getElem?_set_ne eq]; exact previous j (by omega)
    have newRoom : w.length+1 ≤ (b.arrs "wvCounts").length := by simpa [b] using room
    have newRow : Window b "wvValues" w.length (fun i => w[i.val]) := row.copy (by simp [b])
    have increment := zeros_succ p w i
    by_cases yes : w[k] < p
    · have eq : zeros p w (k+1)=zeros p w k+1 := by simpa [i,yes] using increment
      have f := advance (B := B) b "wvSum" (zeros p w k) old (by rw [←eq]; exact (small _).trans_lt (by omega))
      have cond := Lax808846Proofs.Reasoning.Run.ite_true (d := .skip) (flag.trans (congrArg some (by simp [yes]))) f
      exact ⟨_,(store.seq cond).mono (by decide),by simpa [b] using idx,by simp,by simpa [b] using count,by simpa [b] using power,
        by simp [eq],(newRow.setVar ..).setVar ..,newRoom,kept⟩
    · have eq : zeros p w (k+1)=zeros p w k := by simpa [i,yes] using increment
      have cond := Lax808846Proofs.Reasoning.Run.ite_false (c := next "wvSum") (flag.trans (congrArg some (by simp [yes]))) Lax808846Proofs.Reasoning.Run.skip
      exact ⟨_,(store.seq cond).mono (by decide),idx,by simp,by simpa [b] using count,by simpa [b] using power,
        by simpa [b,eq] using old,newRow.setVar ..,newRoom,kept⟩
  obtain ⟨v,run,_,len,_,cur,_,room,stored⟩ := for_range "wvScan" "wvLen" prefixBody I (by omega : w.length < B) (fun _ _ h => ⟨h.1,h.2.1⟩) step a start
  have put := Lax808846Proofs.Reasoning.Run.store (a := "wvCounts") (read_scalar len (by omega : w.length < B))
    (read_scalar cur ((small _).trans_lt (by omega))) (show w.length < (v.arrs "wvCounts").length by omega)
  refine ⟨_,(zero.seq (run.seq put)).mono (by change 2+((16+8)*w.length+6+3) ≤ 30*w.length+15;omega),?_,?_⟩
  · simpa using room
  · intro i
    change ((v.arrs "wvCounts").set w.length (zeros p w w.length))[i.val]?=_
    by_cases eq : i.val=w.length
    · rw [eq]; exact List.getElem?_set_self (by omega)
    · rw [List.getElem?_set_ne (Ne.symm eq)]
      exact stored i.val (by have := i.isLt; omega)
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.WaveletScatter
section
namespace BackreferenceMatching.SubstringIndex.Wavelet
def slot (p : ℕ) (w : List ℕ) (i : Fin w.length) :=
  if w[i.val] < p then zeros p w i.val else (low p w).length+(i.val-zeros p w i.val)
def residual (p v : ℕ) := if v < p then v else v-p
theorem slot_cell (p : ℕ) (w : List ℕ) (i : Fin w.length) :
    (rearrange p w)[slot p w i]?=some (residual p w[i.val]) := by
  let l := w.take i.val
  let r := w.drop (i.val+1)
  let a := w[i.val]
  have split : l++a::r=w := by
    change w.take i.val++w[i.val]::w.drop (i.val+1)=w
    rw [←List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have eqL : l.length=i.val := by simp [l,Nat.min_eq_left i.isLt.le]
  have move (A B : List ℕ) (v : ℕ) : (A++v::B)[A.length]?=some v := by simp
  have z : zeros p w i.val=(low p l).length := rfl
  by_cases small : a < p
  · have seq : rearrange p w=low p l++a::(low p r++high p w) := by
      unfold rearrange
      rw [show low p w=low p l++a::low p r by rw [←split,low_append]; simp [low,small]]
      simp [List.append_assoc]
    change (rearrange p w)[if a < p then zeros p w i.val else _]?=some (if a < p then a else _)
    rw [if_pos small,if_pos small,z,seq,move]
  · have large := Nat.le_of_not_gt small
    have seq : rearrange p w=(low p w++high p l)++(a-p)::high p r := by
      unfold rearrange
      rw [show high p w=high p l++(a-p)::high p r by rw [←split,high_append]; simp [high,large]]
      simp [List.append_assoc]
    have count := lengths p l
    have addr : (low p w).length+(i.val-zeros p w i.val)=(low p w++high p l).length := by rw [z,List.length_append]; omega
    change (rearrange p w)[if a < p then _ else _]?=some (if a < p then _ else a-p)
    rw [if_neg small,if_neg small,addr,seq,move]
theorem slot_bound (p : ℕ) (w : List ℕ) (i : Fin w.length) : slot p w i < w.length := by
  simpa using (List.getElem?_eq_some_iff.mp (slot_cell p w i)).choose
theorem slot_injective (p : ℕ) (w : List ℕ) : Function.Injective (slot p w) := by
  have limits (i : Fin w.length) := count_parts p w (le_refl (i.val+1)) i.isLt
  have lowSide (i : Fin w.length) (h : w[i.val] < p) : zeros p w i.val < (low p w).length := by
    have s := Native.zeros_succ p w i
    rw [if_pos h] at s
    have hi := (limits i).2.1
    omega
  have apart (i j : Fin w.length) (lt : i.val < j.val) : slot p w i≠slot p w j := by
    have step := Native.zeros_succ p w i
    have order := count_parts p w (show i.val+1 ≤ j.val from lt) j.isLt.le
    by_cases left : w[i.val] < p <;> by_cases right : w[j.val] < p
    · simp only [slot,if_pos left,if_pos right]; rw [if_pos left] at step; omega
    · simp only [slot,if_pos left,if_neg right]; have below := lowSide i left; omega
    · simp only [slot,if_neg left,if_pos right]; have below := lowSide j right; omega
    · simp only [slot,if_neg left,if_neg right]; rw [if_neg left] at step
      have width : zeros p w i.val ≤ i.val := (List.length_filter_le _ _).trans (by simp)
      omega
  intro i j equal
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact (apart _ _ lt equal).elim
  · exact Fin.ext eq
  · exact (apart _ _ gt equal.symm).elim
theorem slot_onto (p : ℕ) (w : List ℕ) (j : Fin w.length) : ∃ i,slot p w i=j.val := by
  let target (i : Fin w.length) : Fin w.length := ⟨slot p w i,slot_bound p w i⟩
  have bij := Finite.injective_iff_bijective.mp (show Function.Injective target from fun _ _ eq => slot_injective p w (congrArg Fin.val eq))
  obtain ⟨i,same⟩ := bij.2 j
  exact ⟨i,congrArg Fin.val same⟩
end BackreferenceMatching.SubstringIndex.Wavelet
end

-- BackreferenceMatching.WaveletScatterMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem top_bit {p v : ℕ} (pos : 0 < p) (lim : v < p+p) : v/p=if v < p then 0 else 1 := by
  by_cases small : v < p
  · simp [small,Nat.div_eq_of_lt small]
  · rw [if_neg small]
    exact Nat.div_eq_of_lt_le (by omega : 1*p ≤ v) (by simpa [Nat.mul_two,Nat.two_mul] using lim)
theorem scatter_native {B p : ℕ} (w : List ℕ) (s : Env) (bit : s.vars "wvP"=p) (len : s.vars "length"=w.length)
    (total : s.vars "wvSum"=(low p w).length) (pf : p < B) (pos : 0 < p) (nf : w.length < B) (one : 1 < B)
    (words : ∀ i : Fin w.length,w[i.val] < p+p ∧ w[i.val] < B)
    (row : Window s "wvValues" w.length (fun i => w[i.val])) (counts : Window s "wvCounts" (w.length+1) (fun i => zeros p w i.val))
    (space : w.length ≤ (s.arrs "wvNext").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B scatterRow s t (55*w.length+6) ∧
      Window t "wvNext" w.length (fun i => (rearrange p w)[i.val]'(by simpa using i.isLt)) := by
  have read (i : Fin w.length) (t : Env) (index : t.vars "index"=i.val) (same : Unchanged s t "wvNext") :
      atSlot.evalB B t=some (slot p w i) ∧ atResidual.evalB B t=some (residual p w[i.val]) := by
    let z := zeros p w i.val
    let all := (low p w).length
    have zf : z < B := (List.length_filter_le _ _).trans_lt (by simp [z,Nat.lt_of_le_of_lt i.isLt.le nf])
    have tf : all < B := (List.length_filter_le _ _).trans_lt nf
    have ix := read_scalar index (i.isLt.trans nf)
    have cc := evalB_get ix (show (t.arrs "wvCounts")[i.val]?=some z by rw [same.array _ (by decide)]; exact counts.get ⟨i.val,by have := i.isLt; omega⟩) zf
    have dat := evalB_get ix (show (t.arrs "wvValues")[i.val]?=some w[i.val] by rw [same.array _ (by decide)]; exact row.get i) (words i).2
    have pow := read_scalar ((same.scalar _ (by decide)).trans bit) pf
    have tot := read_scalar ((same.scalar _ (by decide)).trans total) tf
    let high := if w[i.val] < p then 0 else 1
    have hle : high ≤ 1 := by dsimp [high]; split <;> omega
    have e := top_bit pos (words i).1
    have flag : highBit.evalB B t=some high := (evalB_bin (op := .div) dat pow (show w[i.val]/p < B by rw [e]; exact hle.trans_lt one)).trans (congrArg some e)
    have neg := evalB_bin (op := .sub) (evalB_lit (σ := t) one) flag (show 1-high < B by omega)
    have skip := evalB_bin (op := .sub) ix cc (show i.val-z < B by have := i.isLt;omega)
    have data := count_parts p w (le_refl i.val) i.isLt.le
    have far : all+(i.val-z) < B := data.2.2.2.trans_lt nf
    have target := evalB_bin (op := .add) tot skip far
    have left := evalB_bin (op := .mul) neg cc (show (1-high)*z < B by have h := Nat.mul_le_mul_right z (Nat.sub_le 1 high); simpa using h.trans_lt (by simpa using zf))
    have right := evalB_bin (op := .mul) flag target (show high*(all+(i.val-z)) < B by simpa using (Nat.mul_le_mul_right _ hle).trans_lt (by simpa using far))
    have actual : (1-high)*z+high*(all+(i.val-z))=slot p w i := by dsimp [high,z,all,slot]; split <;> simp_all
    have addr := evalB_bin (op := .add) left right (show (1-high)*z+high*(all+(i.val-z)) < B by rw [actual];exact (slot_bound p w i).trans nf)
    have scaled := evalB_bin (op := .mul) flag pow (show high*p < B by simpa using (Nat.mul_le_mul_right _ hle).trans_lt (by simpa using pf))
    have num := evalB_bin (op := .sub) dat scaled (show w[i.val]-high*p < B from (Nat.sub_le ..).trans_lt (words i).2)
    have reduced : w[i.val]-high*p=residual p w[i.val] := by dsimp [high,residual]; split <;> simp_all
    exact ⟨addr.trans (congrArg some actual),num.trans (congrArg some reduced)⟩
  obtain ⟨t,run,written,_⟩ := tabulate_native "wvNext" atSlot atResidual s (slot p w) (fun i => residual p w[i.val]) len nf
    (fun i => (slot_bound _ _ _).trans_le space) (slot_injective _ _) read
  refine ⟨t,run.mono (by change (9+atSlot.size+atResidual.size)*w.length+6 ≤ _; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _),
    by rw [array_length run];exact space,?_⟩
  intro j
  obtain ⟨i,e⟩ := slot_onto p w j
  have writtenAt := written i
  have cell := slot_cell p w i
  rw [e,List.getElem?_eq_getElem (by simpa using j.isLt)] at cell
  rw [e] at writtenAt
  exact writtenAt.trans cell.symm
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.WaveletArchiveMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
def ArchiveRows (s : Env) (H : ℕ) (w : List ℕ) (k : ℕ) := Rows s "wvRows" (fun j (i : Fin (w.length+1)) => column H w j i.val) k
def RowValues (s : Env) (row : List ℕ) := Window s "wvValues" row.length (fun i => row[i.val])
theorem setup_level_native {B H n k : ℕ} (s : Env) (header : Header s H n) (index : s.vars "wvLevel"=k)
    (live : k < H) (levels : H < B) (pf : 2^H < B) (cap : (H+1)*(n+1) < B)
    (powers : ∀ j,j < H → (s.arrs "powers")[j]?=some (2^j)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B levelSetup s t 14 ∧ t.vars "wvP"=2^(H-(k+1)) ∧
      t.vars "rowStart"=k*(n+1) ∧ t.vars "length"=n+1 := by
  have nf : n+1 < B := by rw [Nat.succ_mul] at cap; omega
  have base : k*(n+1) < B := (Nat.mul_le_mul_right _ (show k ≤ H+1 by omega)).trans_lt cap
  have fit : 2^(H-(k+1)) < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans_lt pf
  have succK := evalB_bin (op := .add) (read_scalar index (by omega)) (evalB_lit (show 1 < B by omega)) (show k+1 < B by omega)
  have exponent := evalB_bin (op := .sub) (read_scalar header.height levels) succK (show H-(k+1) < B by omega)
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "wvP") (evalB_get exponent (powers (H-(k+1)) (by omega)) fit)
  let a := s.setVar "wvP" (2^(H-(k+1)))
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_bin (op := .mul)
    (read_scalar (show a.vars "wvLevel"=k by simpa [a] using index) (by omega))
    (read_scalar (show a.vars "wvWidth"=n+1 by simpa [a] using header.width) nf) base)
  let v := a.setVar "rowStart" (k*(n+1))
  have third := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar (show v.vars "wvWidth"=n+1 by simpa [v,a] using header.width) nf)
  exact ⟨_,(first.seq (second.seq third)).mono (by decide),by simp [v,a],by simp [v],by simp⟩
theorem row_fits {H : ℕ} (w : List ℕ) (fit : ∀ z∈w,z < 2^H) {k : ℕ} (live : k ≤ H) :
    ∀ z∈rowAt H w k,z < 2^(H-k) := by
  induction k with
  | zero => simpa [rowAt] using fit
  | succ k ih =>
    have old := ih (show k ≤ H by omega)
    have e : H-k=(H-(k+1))+1 := by omega
    exact rearrange_fits _ (by simpa only [e,pow_succ,Nat.mul_two] using old)
theorem archive_native {B H k : ℕ} (w : List ℕ) (s : Env) (header : Header s H w.length) (index : s.vars "wvLevel"=k)
    (live : k < H) (words : ∀ z∈w,z < 2^H) (levels : H < B) (pf : 2^H < B) (cap : (H+1)*(w.length+1) < B)
    (powers : ∀ j,j < H → (s.arrs "powers")[j]?=some (2^j)) (values : RowValues s (rowAt H w k))
    (past : ArchiveRows s H w k) (space : (H+1)*(w.length+1) ≤ (s.arrs "wvRows").length) (scratch : w.length+1 ≤ (s.arrs "wvCounts").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B archive s t (50*(w.length+1)+40) ∧ ArchiveRows t H w (k+1) ∧
      Window t "wvCounts" (w.length+1) (fun i => column H w k i.val) ∧ t.vars "wvP"=2^(H-(k+1)) := by
  let r := rowAt H w k
  let p := 2^(H-(k+1))
  have size : r.length=w.length := row_length .. 
  have sizeFit : w.length+1 < B := by rw [Nat.succ_mul] at cap;omega
  have pFit : p < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans_lt pf
  have f w' (mem : w'∈r) := (row_fits w words live.le w' mem).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  obtain ⟨v,openRow,pow,base,len⟩ := setup_level_native s header index live levels pf cap powers
  have data : RowValues v r := values.copy (openRow.frame_arr _ (by decide))
  obtain ⟨u,scan,out⟩ := prefix_native r v ((openRow.frame_var _ (by decide)).trans (header.length.trans size.symm)) pow pFit
    (by rwa [size]) (fun z mem => lt_trans (f z mem) pf) data (by rw [array_length openRow,size];exact scratch)
  have row : Window u "wvCounts" (w.length+1) (fun i => column H w k i.val) := by
    constructor
    · rw [array_length scan,array_length openRow];exact scratch
    · intro i;exact out.get ⟨i.val,by rw [size];exact i.isLt⟩
  have small (i : Fin (w.length+1)) : column H w k i.val < B := (column_bound H w k i.val).trans_lt ((Nat.min_le_right _ _).trans_lt (by omega))
  have room := Nat.mul_le_mul_right (w.length+1) (show k+1 ≤ H+1 by omega)
  have before : ArchiveRows u H w k := past.copy ((scan.frame_arr _ (by decide)).trans (openRow.frame_arr _ (by decide)))
  obtain ⟨t,store,rows⟩ := copy_row "wvCounts" "wvRows" (by decide) (fun j (i : Fin (w.length+1)) => column H w j i.val) sizeFit
    ((scan.frame_var _ (by decide)).trans len) ((scan.frame_var _ (by decide)).trans base) (room.trans_lt cap) row small before
    (by rw [array_length scan,array_length openRow];exact room.trans space)
  refine ⟨t,(openRow.seq (scan.seq store)).mono ?_,rows,row.copy (store.frame_arr _ (by decide)),
    (store.frame_var _ (by decide)).trans ((scan.frame_var _ (by decide)).trans pow)⟩
  change 14+(30*r.length+15+(14*(w.length+1)+6)) ≤ _
  rw [size];omega
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.WaveletBuildMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
structure BuildSpace (s : Env) (H n : ℕ) : Prop where
  rows : (H+1)*(n+1) ≤ (s.arrs "wvRows").length
  counts : n+1 ≤ (s.arrs "wvCounts").length
  next : n ≤ (s.arrs "wvNext").length
  values : n ≤ (s.arrs "wvValues").length
theorem build_level_native {B H k : ℕ} (w : List ℕ) (s : Env) (header : Header s H w.length) (index : s.vars "wvLevel"=k)
    (live : k < H) (words : ∀ z∈w,z < 2^H) (levels : H < B) (pf : 2^H < B) (cap : (H+1)*(w.length+1) < B)
    (powers : ∀ j,j < H → (s.arrs "powers")[j]?=some (2^j)) (values : RowValues s (rowAt H w k))
    (past : ArchiveRows s H w k) (space : BuildSpace s H w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildLevel s t (130*(w.length+1)+60) ∧ ArchiveRows t H w (k+1) ∧
      RowValues t (rowAt H w (k+1)) := by
  let r := rowAt H w k
  let p := 2^(H-(k+1))
  have size : r.length=w.length := row_length ..
  have nFit : w.length+1 < B := by rw [Nat.succ_mul] at cap;omega
  have bitFit : p < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le H (k+1))).trans_lt pf
  have twice : 2^(H-k)=p+p := by dsimp only [p]; rw [show H-k=(H-(k+1))+1 by omega,pow_succ,Nat.mul_two]
  have bounded (i : Fin r.length) : r[i.val] < p+p ∧ r[i.val] < B := by
    have lim := row_fits w words live.le r[i.val] (List.getElem_mem i.isLt)
    exact ⟨by rwa [←twice],lt_of_lt_of_le lim ((Nat.pow_le_pow_right (by decide) (Nat.sub_le H k)).trans pf.le)⟩
  let tlen := (low p r).length
  have lenFit : tlen < B := (List.length_filter_le _ _).trans_lt (by omega : r.length < B)
  obtain ⟨v,record,rows,counts,bit⟩ := archive_native w s header index live words levels pf cap powers values past space.rows space.counts
  have len := (record.frame_var "wvLen" (by decide)).trans header.length
  have e1 := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar len (by omega : w.length < B))
  let av := v.setVar "length" w.length
  have e2 := Lax808846Proofs.Reasoning.Run.assign (x := "wvSum") (evalB_get
    (read_scalar (show av.vars "wvLen"=w.length by simpa [av] using len) (by omega : w.length < B))
    (show (av.arrs "wvCounts")[w.length]?=some tlen by
      simpa only [av,Env.setVar,row_end,tlen,p,r] using counts.get ⟨w.length,by omega⟩) lenFit)
  let u := av.setVar "wvSum" tlen
  have setup : Lax808846Proofs.Reasoning.Run B scatterSetup v u 5 := e1.seq e2
  have localVals : RowValues u r := values.copy ((setup.frame_arr _ (by decide)).trans (record.frame_arr _ (by decide)))
  have localCounts : Window u "wvCounts" (r.length+1) (fun i => zeros p r i.val) := by
    constructor
    · rw [array_length setup,array_length record,size];exact space.counts
    · intro i;exact counts.get ⟨i.val,by rw [←size];exact i.isLt⟩
  obtain ⟨z,shuffle,nextRow⟩ := scatter_native (p := p) r u (bit := (setup.frame_var _ (by decide)).trans bit)
    (len := by simp [u,av,size]) (total := by simp [u,tlen,p]) bitFit (Nat.pow_pos (by decide))
    (by omega) (by omega) bounded localVals localCounts (by rw [array_length setup,array_length record,size];exact space.next)
  have nextFits (i : Fin r.length) : (rearrange p r)[i.val]'(by simpa using i.isLt) < B := by
    have lim := rearrange_fits r (p := p) (by intro x hx; rw [←twice];exact row_fits w words live.le x hx)
    exact lt_trans (lim _ (List.getElem_mem _)) bitFit
  obtain ⟨t,publish,out⟩ := copy_range (show "wvNext"≠"wvValues" by decide) nextRow nextFits
    ((shuffle.frame_var _ (by decide)).trans (show u.vars "length"=r.length by simp [u,av,size]))
    (by omega) (by rw [array_length shuffle,array_length setup,array_length record,size];exact space.values)
  refine ⟨t,(record.seq (setup.seq (shuffle.seq publish))).mono ?_,
    rows.copy ((publish.frame_arr _ (by decide)).trans ((shuffle.frame_arr _ (by decide)).trans (setup.frame_arr _ (by decide)))),?_⟩
  · change 50*(w.length+1)+40+(5+(55*r.length+6+(12*r.length+6))) ≤ _
    rw [size];omega
  · constructor
    · simpa only [row_length,←size] using out.size
    · intro i
      exact out.get ⟨i.val,by simpa only [size,row_length] using i.isLt⟩
/-- Building all prefix rows and the stable partitions takes linear work per bit. -/
theorem build_wavelet_native {B H : ℕ} (w : List ℕ) (s : Env) (header : Header s H w.length)
    (words : ∀ z∈w,z < 2^H) (levels : H < B) (pf : 2^H < B) (cap : (H+1)*(w.length+1) < B)
    (powers : ∀ j,j < H → (s.arrs "powers")[j]?=some (2^j)) (values : RowValues s w) (space : BuildSpace s H w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildWavelet s t ((130*(w.length+1)+68)*H+6) ∧ Tables t H w := by
  let I k (v : Env) := v.vars "wvLevel"=k ∧ Header v H w.length ∧ BuildSpace v H w.length ∧
    (∀ j,j < H → (v.arrs "powers")[j]?=some (2^j)) ∧ RowValues v (rowAt H w k) ∧ ArchiveRows v H w k
  have init : I 0 (s.setVar "wvLevel" 0) := ⟨by simp,⟨by simpa using header.height,by simpa using header.width,by simpa using header.length⟩,
    ⟨space.rows,space.counts,space.next,space.values⟩,powers,values.copy rfl,by intro j hj;omega⟩
  have item k (live : k < H) v (inv : I k v) :
      ∃ z,Lax808846Proofs.Reasoning.Run B buildLevel v z (130*(w.length+1)+60) ∧ z.vars "wvLevel"=k ∧ I (k+1) (z.setVar "wvLevel" (k+1)) := by
    obtain ⟨idx,head,sp,pp,val,row⟩ := inv
    obtain ⟨t,run,newRows,newVals⟩ := build_level_native w v head idx live words levels pf cap pp val row sp
    refine ⟨t,run,(run.frame_var _ (by decide)).trans idx,by simp,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,newVals.copy rfl,newRows.copy rfl⟩
    · simpa using (run.frame_var "wvHeight" (by decide)).trans head.height
    · simpa using (run.frame_var "wvWidth" (by decide)).trans head.width
    · simpa using (run.frame_var "wvLen" (by decide)).trans head.length
    · simpa only [Env.setVar,array_length run] using sp.rows
    · simpa only [Env.setVar,array_length run] using sp.counts
    · simpa only [Env.setVar,array_length run] using sp.next
    · simpa only [Env.setVar,array_length run] using sp.values
    · intro j jf;change (t.arrs "powers")[j]?=some _;rw [run.frame_arr _ (by decide)];exact pp j jf
  obtain ⟨t,run,_,_,_,power,_,all⟩ := for_range "wvLevel" "wvHeight" buildLevel I levels (fun _ _ h => ⟨h.1,h.2.1.height⟩) item s init
  exact ⟨t,run,⟨power,fun j jf i ib => all _ jf ⟨i,by omega⟩⟩⟩
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.RectanglePointMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine LayerGap.Native
open Wavelet.Native
variable {q Q : ℕ}
theorem create_points_native {B m f : ℕ} (bank : String) (other : bank≠"wvValues") (δ : Fin q → ℕ → ℕ)
    (w : Word q) (a : Word Q) (lw : a.length=2*w.length+1) (s : Env) (idx : GapIndex s δ w m f)
    (order : Window s bank (a.length+1) (fun i => startAt a i.val)) (len : s.vars "length"=a.length+1)
    (width : s.vars "gapM"=m) (seed : s.vars "gapSeed"=f) (text : s.vars "textSize"=w.length)
    (ff : f < m) (maps : ∀ u v,v < m → δ u v < m) (wide : a.length+1 < B) (room : (w.length+1)*m < B)
    (space : a.length+1 ≤ (s.arrs "wvValues").length) :
    let pts := pointRow a w.length (fun j => LayerGap.startsAt δ m f w j f)
    ∃ t,Lax808846Proofs.Reasoning.Run B (createPoints bank) s t (42*(a.length+1)+6) ∧ RowValues t pts := by
  intro pts
  have plen : pts.length=a.length+1 := pointRow_length ..
  have mf : m < B := by rw [Nat.succ_mul] at room;omega
  have one : 1 < B := by omega
  let pos := fun j => LayerGap.startsAt δ m f w j f
  let coord := fun (i : Fin (a.length+1)) => gapCoordinate w.length pos (startAt a i.val)
  have read : ReadAt B "wvValues" s (pointExpr bank) coord := by
    intro i u ix frame
    let raw := startAt a i.val
    let j := raw/2
    have rf : raw ≤ 2*w.length+1 := (start_fits a i.val).trans lw.le
    have jf : j ≤ w.length := by dsimp [j];omega
    have val := evalB_get (read_scalar ix (i.isLt.trans wide)) (show (u.arrs bank)[i.val]?=some raw by rw [frame.array _ other];exact order.get i)
      (show raw < B by omega)
    have modTwo := Nat.mod_lt raw (show 0 < 2 by decide)
    have par : (parity bank).evalB B u=some (raw%2) := by
      have eq : raw&&&1=raw%2 := Nat.and_one_is_mod _
      exact (evalB_bin (op := .and) val (evalB_lit one) (show raw&&&1 < B by rw [eq];omega)).trans (congrArg some eq)
    have half := evalB_bin (op := .div) val (evalB_lit (show 2 < B by omega)) (show j < B by omega)
    have cap := Nat.mul_le_mul_right m (show j+1 ≤ w.length+1 by omega)
    rw [Nat.succ_mul] at cap
    have product := evalB_bin (op := .mul) half (read_scalar ((frame.scalar _ (by decide)).trans width) mf) (show j*m < B by omega)
    have adr := evalB_bin (op := .add) product (read_scalar ((frame.scalar _ (by decide)).trans seed) (ff.trans mf)) (show j*m+f < B by omega)
    have low := LayerGap.begin_bounded δ m f w jf ff maps f ff
    have yf : pos j < B := (Nat.le_of_add_right_le low).trans_lt (by omega)
    have y := evalB_get adr (show (u.arrs "gapStart")[j*m+f]?=some (pos j) by rw [frame.array _ (by decide)];exact idx.starts j jf ⟨f,ff⟩) yf
    have outside := evalB_bin (op := .add) (read_scalar ((frame.scalar _ (by decide)).trans text) (by omega : w.length < B))
      (evalB_lit one) (show w.length+1 < B by omega)
    have inv := evalB_bin (op := .sub) (evalB_lit (σ := u) one) par (show 1-raw%2 < B by omega)
    by_cases eq : raw%2=0
    · have l := evalB_bin (op := .mul) inv y (show (1-raw%2)*pos j < B by simpa [eq] using yf)
      have r := evalB_bin (op := .mul) par outside (show raw%2*(w.length+1) < B by simp [eq];omega)
      have sum := evalB_bin (op := .add) l r
        (show (1-raw%2)*pos j+raw%2*(w.length+1) < B by simpa [eq] using yf)
      change (pointExpr bank).evalB B u=some ((1-raw%2)*pos j+raw%2*(w.length+1)) at sum
      apply sum.trans;congr 1
      change _=if raw%2=0 then pos j else w.length+1
      simp [eq]
    · have e : raw%2=1 := by omega
      have l := evalB_bin (op := .mul) inv y (show (1-raw%2)*pos j < B by simp [e];omega)
      have r := evalB_bin (op := .mul) par outside (show raw%2*(w.length+1) < B by simp [e];omega)
      have sum := evalB_bin (op := .add) l r
        (show (1-raw%2)*pos j+raw%2*(w.length+1) < B by simp [e];omega)
      change (pointExpr bank).evalB B u=some ((1-raw%2)*pos j+raw%2*(w.length+1)) at sum
      apply sum.trans;congr 1
      change _=if raw%2=0 then pos j else w.length+1
      simp [e]
  obtain ⟨t,run,points⟩ := map_native "wvValues" coord (pointExpr bank) len wide space read
  refine ⟨t,run.mono ?_,?_,?_⟩
  · change (10+(pointExpr "").size)*(a.length+1)+6 ≤ _
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _
  · simpa only [plen] using points.size
  · intro i
    have k : i.val < a.length+1 := by rw [←plen];exact i.isLt
    simpa only [pts,pointRow,List.getElem_ofFn,coord,pos] using points.get ⟨i.val,k⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.WaveletRectangleMachine
section
namespace BackreferenceMatching.SubstringIndex.Wavelet.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
theorem start_count_native {B a b y : ℕ} (hi : Bool) (s : Env) (left : s.vars "rxLo"=a) (right : s.vars "rxHi"=b)
    (key : s.vars (if hi then "rxTop" else "rxBottom")=y) (af : a < B) (bf : b < B) (yf : y < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command (countSlots hi)) s t 9 ∧ Registers t ⟨a,b,y,0⟩ := by
  let cert : List ScalarAssignments.Certificate := [("wvLo",.var "rxLo",a),("wvHi",.var "rxHi",b),
    ("wvKey",.var (if hi then "rxTop" else "rxBottom"),y),("wvCount",.lit 0,0)]
  have reads : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp;simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact read_scalar left af
    · exact read_scalar right bf
    · exact read_scalar key yf
    · exact evalB_lit (show 0 < B by omega)
  obtain ⟨t,run,data⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent (countSlots hi)=true;cases hi <;> decide)
    (by change ((countSlots hi).map Prod.fst).Nodup;cases hi <;> decide) reads
  exact ⟨t,run,data _ (List.mem_cons_self ..),data ("wvHi",.var "rxHi",b) (by simp [cert]),
    data ("wvKey",.var (if hi then "rxTop" else "rxBottom"),y) (by simp [cert]),data ("wvCount",.lit 0,0) (by simp [cert])⟩
theorem box_count_native {B H a b y : ℕ} (w : List ℕ) (hi : Bool) (s : Env) (tables : Tables s H w) (head : Header s H w.length)
    (left : s.vars "rxLo"=a) (right : s.vars "rxHi"=b) (key : s.vars (if hi then "rxTop" else "rxBottom")=y)
    (ab : a ≤ b) (bf : b ≤ w.length) (yf : y < B) (levels : H < B) (power : 2^H < B) (cap : (H+1)*(w.length+1) < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (boxCount hi) s t (68*H+25) ∧ t.vars "wvCount"=below H w a b y := by
  have nf : w.length+1 < B := by rw [Nat.succ_mul] at cap;omega
  obtain ⟨v,init,regs⟩ := start_count_native hi s left right key (by omega) (by omega) yf
  have keep (bank : String) : v.arrs bank=s.arrs bank := init.frame_arr _ (by cases hi <;> change bank∉([] : List String) <;> simp)
  have vt : Tables v H w := ⟨fun j jf => by rw [keep];exact tables.powers j jf,fun j jf c cf => by rw [keep];exact tables.zeros j jf c cf⟩
  have vh : Header v H w.length := ⟨(init.frame_var _ (by cases hi <;> decide)).trans head.height,
    (init.frame_var _ (by cases hi <;> decide)).trans head.width,(init.frame_var _ (by cases hi <;> decide)).trans head.length⟩
  obtain ⟨t,go,out⟩ := query_native w _ v vt vh regs rfl ab bf yf levels power cap
  exact ⟨t,(init.seq go).mono (by omega),out⟩
theorem box_native {B H a b lower upper : ℕ} (w : List ℕ) (s : Env) (tables : Tables s H w) (head : Header s H w.length)
    (left : s.vars "rxLo"=a) (right : s.vars "rxHi"=b) (lo : s.vars "rxBottom"=lower) (hi : s.vars "rxTop"=upper)
    (ab : a ≤ b) (bf : b ≤ w.length) (lf : lower < B) (uf : upper < B) (levels : H < B) (power : 2^H < B)
    (cap : (H+1)*(w.length+1) < B) (words : ∀ x∈w,x < 2^H) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B boxCode s t (136*H+60) ∧ t.vars "rxHit"=(rectangle H w a b lower upper).toNat := by
  have nf : w.length+1 < B := by rw [Nat.succ_mul] at cap;omega
  have fit (key : ℕ) : below H w a b key < B := by
    rw [below_slice H w a b key ab bf words]
    have len := List.countP_le_length (p := fun x => decide (x < key)) (l := slice w a (b-a))
    simp only [slice,List.length_take,List.length_drop] at len
    change (List.countP _ (slice w a (b-a))) < B
    exact (List.countP_le_length ..).trans_lt (by simp [slice];omega)
  obtain ⟨v,low,nlo⟩ := box_count_native w false s tables head left right lo ab bf lf levels power cap
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "rxBefore") (read_scalar nlo (fit lower))
  let a' := v.setVar "rxBefore" (below H w a b lower)
  have first := low.seq save
  have keep (bank : String) : a'.arrs bank=s.arrs bank := first.frame_arr _ (by change bank∉([] : List String);simp)
  have dt : Tables a' H w := ⟨fun j jf => by rw [keep];exact tables.powers j jf,fun j jf c cf => by rw [keep];exact tables.zeros j jf c cf⟩
  have hd : Header a' H w.length := ⟨(first.frame_var _ (by decide)).trans head.height,(first.frame_var _ (by decide)).trans head.width,
    (first.frame_var _ (by decide)).trans head.length⟩
  obtain ⟨u,high,nhi⟩ := box_count_native w true a' dt hd ((first.frame_var _ (by decide)).trans left)
    ((first.frame_var _ (by decide)).trans right) ((first.frame_var _ (by decide)).trans hi) ab bf uf levels power cap
  have prior := (high.frame_var "rxBefore" (by decide)).trans (show a'.vars "rxBefore"=below H w a b lower by simp [a'])
  have last := Lax808846Proofs.Reasoning.Run.assign (x := "rxHit") (RegisterComparisons.less_bit (read_scalar prior (fit lower)) (read_scalar nhi (fit upper)) one)
  exact ⟨_,(low.seq (save.seq (high.seq last))).mono (by change 68*H+25+(2+(68*H+25+8)) ≤ _;omega),by simp [rectangle]⟩
end BackreferenceMatching.SubstringIndex.Wavelet.Native
end

-- BackreferenceMatching.RectangleBoundsMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem search_interval_native {B i l R : ℕ} (r : Reg q) (w : Word q) (u : States r) (s : Env)
    (info : Primary s r w i l u) (lim : ProbeLimits B r w.length) (fit : i+l ≤ w.length)
    (rounds : s.vars "searchRounds"=R) (stride : s.vars "initialStride"=2^R) (rf : R < B)
    (range : (coloured r w).length+1 < 2^R) (room : (coloured r w).length+1+2^R < B) :
    let bounds := LabelSearch.Bounds ((coloured r w).length+1) (label (coloured r w)) (weave (letterMask r) (slice w i l) u)
    ∃ t,Lax808846Proofs.Reasoning.Run B searchInterval s t (2*boundTime (positions r).length R+4) ∧
      t.vars "rxLo"=bounds.1 ∧ t.vars "rxHi"=bounds.2 := by
  intro bounds
  have low : bounds.1 ≤ (coloured r w).length+1 := LabelSearch.boundary_le ..
  have high : bounds.2 ≤ (coloured r w).length+1 := LabelSearch.boundary_le ..
  obtain ⟨v,left,vi,lval⟩ := primary_bound_native false r w u s info lim fit rounds stride rf range room
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "rxLo") (read_scalar (show v.vars "searchBest"=bounds.1 from lval) (by omega : bounds.1 < B))
  let a := v.setVar "rxLo" bounds.1
  have first := left.seq save
  obtain ⟨b,right,_,rval⟩ := primary_bound_native true r w u a (vi.scalar "rxLo" bounds.1 (by decide)) lim fit
    ((first.frame_var _ (by decide)).trans rounds) ((first.frame_var _ (by decide)).trans stride) rf range room
  have put := Lax808846Proofs.Reasoning.Run.assign (x := "rxHi") (read_scalar (show b.vars "searchBest"=bounds.2 from rval) (by omega : bounds.2 < B))
  have final := right.seq put
  exact ⟨_,(left.seq (save.seq (right.seq put))).mono (by change _+(2+(_+2)) ≤ _;omega),
    (final.frame_var _ (by decide)).trans (show a.vars "rxLo"=bounds.1 by simp [a]),by simp⟩
theorem gap_interval_native {B M f x c : ℕ} (δ : Fin q → ℕ → ℕ) (w : Word q) (s : Env) (index : LayerGap.Native.GapIndex s δ w M f)
    (input : s.vars "textSize"=w.length) (atX : s.vars "gapX"=x) (mask : s.vars "gapColour"=c) (dim : s.vars "gapM"=M)
    (xf : x ≤ w.length) (cf : c < M) (ff : f < M) (maps : ∀ a v,v < M → δ a v < M) (cap : (w.length+1)*M < B) (nf : w.length+1 < B) :
    let lower := LayerGap.startsAt δ M f w x c
    let upper := lower+LayerGap.widths δ M f w x c
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command gapSlots) s t 26 ∧ t.vars "rxBottom"=lower ∧ t.vars "rxTop"=upper := by
  intro lower upper
  have mf : M < B := by have h := cap;rw [Nat.succ_mul] at h;omega
  have high := LayerGap.begin_bounded δ M f w xf ff maps c cf
  have highFit : upper < B := high.trans_lt nf
  have lowerFit : lower < B := (Nat.le_of_add_right_le high).trans_lt nf
  have widthFit : LayerGap.widths δ M f w x c < B := (LayerGap.width_bound δ M f w x c cf ff maps).trans_lt nf
  have base {y : ℕ} {e : Lax808846Proofs.Imp.Expr} (h : y ≤ w.length) (get : e.evalB B s=some y) :
      (Lax808846Proofs.Imp.Expr.add (.mul e (.var "gapM")) (.var "gapColour")).evalB B s=some (y*M+c) := by
    have r := (Nat.mul_le_mul_right M (show y+1 ≤ w.length+1 by omega)).trans_lt cap
    rw [Nat.succ_mul] at r
    exact evalB_bin (op := .add) (evalB_bin (op := .mul) get (read_scalar dim mf) (show y*M < B by omega))
      (read_scalar mask (cf.trans mf)) (show y*M+c < B by omega)
  have xval := read_scalar atX (show x < B by omega)
  have xptr := base xf xval
  have rptr := base (Nat.sub_le w.length x) (evalB_bin (op := .sub) (read_scalar input (by omega)) xval (show w.length-x < B by omega))
  have lo := evalB_get xptr (index.starts x xf ⟨c,cf⟩) lowerFit
  have wid := evalB_get rptr (index.widths x xf ⟨c,cf⟩) widthFit
  let cert : List ScalarAssignments.Certificate := [("rxBottom",.get "gapStart" startAddr,lower),
    ("rxTop",.add (.get "gapStart" startAddr) (.get "gapWeights" widthAddr),upper)]
  have reads : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp;simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp;rcases hp with rfl|rfl
    · exact lo
    · exact evalB_bin (op := .add) lo wid highFit
  obtain ⟨t,run,data⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent gapSlots=true;decide)
    (by change (gapSlots.map Prod.fst).Nodup;decide) reads
  exact ⟨t,run.mono (by change ScalarAssignments.cost gapSlots ≤ 26;decide),data _ (List.mem_cons_self ..),
    data _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RectangleMatchMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem gap_points_fit (C D : Reg q) (w : Word q) (v : ℕ) (mem : v ∈ gapPoints C D w) :
    v < 2^((w.length+1).log2+1) := by
  let a := coloured D w
  let f := (finalMask C).val
  let pos := fun j => LayerGap.startsAt (natStep C) (maskCount C) f w j f
  have bound (j : ℕ) (jf : j ≤ w.length) : pos j ≤ w.length := by
    have h := LayerGap.rank_bounded (natStep C) (maskCount C) f w j jf (finalMask C).isLt (fun z y _ => nat_step_small C z y)
    simpa only [pos,LayerGap.startsAt,LayerGap.endpointRank,LayerGap.positions_point _ _ _ _ _ jf] using h
  obtain ⟨r,eq⟩ := List.mem_iff_get.mp mem
  have same : gapCoordinate w.length pos (startAt a r.val)=v := by
    change (gapPoints C D w)[r.val]=v at eq
    simpa only [gapPoints,pointRow,List.getElem_ofFn] using eq
  rw [←same]
  have fit := start_fits a r.val
  have size : a.length=2*w.length+1 := decorate_length ..
  have power := Nat.lt_log2_self (n := w.length+1)
  unfold gapCoordinate
  split
  · exact (bound _ (by omega)).trans_lt (by omega)
  · exact power
structure RectangleTables (s : Env) (C D : Reg q) (w : Word q) : Prop where
  gap : LayerGap.Native.GapIndex s (natStep C) w (maskCount C) (finalMask C).val
  wavelet : Wavelet.Native.Tables s ((w.length+1).log2+1) (gapPoints C D w)
  header : Wavelet.Native.Header s ((w.length+1).log2+1) (gapPoints C D w).length
def tableRegs := ["wvHeight","wvWidth","wvLen"]
def tableBanks := ["gapWeights","gapStart","powers","wvRows"]
theorem RectangleTables.copy {C D : Reg q} {w : Word q} {s t : Env} (data : RectangleTables s C D w)
    (regs : ∀ k ∈ tableRegs,t.vars k=s.vars k) (banks : ∀ k ∈ tableBanks,t.arrs k=s.arrs k) : RectangleTables t C D w := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨(regs _ (by decide)).trans data.header.height,(regs _ (by decide)).trans data.header.width,
    (regs _ (by decide)).trans data.header.length⟩⟩
  · intro x xf c;rw [banks _ (by decide)];exact data.gap.widths _ xf c
  · intro x xf c;rw [banks _ (by decide)];exact data.gap.starts _ xf c
  · intro j jf;rw [banks _ (by decide)];exact data.wavelet.powers _ jf
  · intro j jf k kf;rw [banks _ (by decide)];exact data.wavelet.zeros _ jf _ kf
theorem RectangleTables.frame {C D : Reg q} {w : Word q} {B K : ℕ} {s t : Env} {code : Com} (data : RectangleTables s C D w)
    (run : Lax808846Proofs.Reasoning.Run B code s t K) (safe : preserves code tableRegs tableBanks=true) : RectangleTables t C D w :=
  data.copy (preserve_vars run safe) (preserve_arrays run safe)
theorem hit_native {B i l x R : ℕ} (C D : Reg q) (w : Word q) (c : States C) (u : States D) (s : Env)
    (primary : Primary s D w i l u) (data : RectangleTables s C D w) (lim : ProbeLimits B D w.length)
    (budget : BoxLimits B C D w R) (fit : i+l ≤ w.length) (xf : x ≤ w.length)
    (atX : s.vars "gapX"=x) (colour : s.vars "gapColour"=c.val) (width : s.vars "gapM"=maskCount C)
    (rounds : s.vars "searchRounds"=R) (stride : s.vars "initialStride"=2^R) :
    ∃ t,Lax808846Proofs.Reasoning.Run B hitCode s t (hitTime (positions D).length R ((w.length+1).log2+1)) ∧
      t.vars "rxHit"=(hitRectangle (letterMask D) (finalMask D) (natStep C) (maskCount C) (finalMask C).val w (slice w i l) x c.val u).toNat := by
  let a := coloured D w
  let pat := weave (letterMask D) (slice w i l) u
  let bounds := LabelSearch.Bounds (a.length+1) (label a) pat
  let low := LayerGap.startsAt (natStep C) (maskCount C) (finalMask C).val w x c.val
  let upper := low+LayerGap.widths (natStep C) (maskCount C) (finalMask C).val w x c.val
  have nf : w.length+1 < B := by have := lim.width;omega
  have ub : upper ≤ w.length+1 := LayerGap.begin_bounded _ _ _ _ xf (finalMask C).isLt (fun z v _ => nat_step_small C z v) _ c.isLt
  have lf : low < B := (Nat.le_of_add_right_le ub).trans_lt nf
  have sorted : bounds.1 ≤ bounds.2 := by
    dsimp only [bounds,LabelSearch.Bounds]
    apply boundary_mono
    intro j _ h
    exact decide_eq_true ((show (label a j).take pat.length < pat from of_decide_eq_true h).le)
  have fits : bounds.2 ≤ (gapPoints C D w).length := by rw [pointRow_length];exact LabelSearch.boundary_le .. 
  obtain ⟨v,search,left,right⟩ := search_interval_native D w u s primary lim fit rounds stride budget.rounds budget.range budget.stride
  have vd := data.frame search (by decide)
  obtain ⟨z,gaps,ylo,yhi⟩ := gap_interval_native (natStep C) w v vd.gap ((search.frame_var _ (by decide)).trans primary.data.masks.text)
    ((search.frame_var _ (by decide)).trans atX) ((search.frame_var _ (by decide)).trans colour) ((search.frame_var _ (by decide)).trans width)
    xf c.isLt (finalMask C).isLt (fun a v _ => nat_step_small C a v) budget.gap nf
  have zd := vd.frame gaps (by decide)
  obtain ⟨t,box,result⟩ := Wavelet.Native.box_native (gapPoints C D w) z zd.wavelet zd.header
    ((gaps.frame_var _ (by decide)).trans left) ((gaps.frame_var _ (by decide)).trans right) ylo yhi
    sorted fits lf (ub.trans_lt nf) budget.levels budget.power budget.capacity (gap_points_fit C D w) (by omega)
  exact ⟨t,(search.seq (gaps.seq box)).mono (by unfold hitTime;omega),result⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RectangleArguments
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
structure QueryIndex (s : Env) (C D : Reg q) (w : Word q) (R : ℕ) : Prop where
  probe : ProbeData s D w
  tables : RectangleTables s C D w
  size : s.vars "primarySize"=(coloured D w).length+1
  last : s.vars "primaryLast"=(coloured D w).length
  starts : Window s "starts" ((coloured D w).length+1) (fun k => startAt (coloured D w) k.val)
  width : s.vars "gapM"=maskCount C
  rounds : s.vars "searchRounds"=R
  stride : s.vars "initialStride"=2^R
def queryRegs := probeRegs++tableRegs++["primarySize","primaryLast","gapM","searchRounds","initialStride"]
def queryBanks := probeBanks++tableBanks++["starts"]
theorem QueryIndex.copy {C D : Reg q} {w : Word q} {R : ℕ} {s t : Env} (h : QueryIndex s C D w R)
    (regs : ∀ k ∈ queryRegs,t.vars k=s.vars k) (banks : ∀ k ∈ queryBanks,t.arrs k=s.arrs k)
    (lengths : ∀ k,(t.arrs k).length=(s.arrs k).length) : QueryIndex t C D w R := by
  have pr (k) (mem : k∈probeRegs) := regs k (show k∈queryRegs by simp [queryRegs,mem])
  have pb (k) (mem : k∈probeBanks) := banks k (show k∈queryBanks by simp [queryBanks,mem])
  have tr (k) (mem : k∈tableRegs) := regs k (show k∈queryRegs by simp [queryRegs,mem])
  have tb (k) (mem : k∈tableBanks) := banks k (show k∈queryBanks by simp [queryBanks,mem])
  exact ⟨h.probe.copy pr pb lengths,h.tables.copy tr tb,(regs _ (by decide)).trans h.size,(regs _ (by decide)).trans h.last,
    h.starts.copy (banks _ (by decide)),(regs _ (by decide)).trans h.width,(regs _ (by decide)).trans h.rounds,(regs _ (by decide)).trans h.stride⟩
theorem QueryIndex.frame {C D : Reg q} {w : Word q} {R B K : ℕ} {s t : Env} {code : Com} (h : QueryIndex s C D w R)
    (run : Lax808846Proofs.Reasoning.Run B code s t K) (safe : preserves code queryRegs queryBanks=true) : QueryIndex t C D w R :=
  h.copy (preserve_vars run safe) (preserve_arrays run safe) (array_length run)
theorem QueryIndex.set {C D : Reg q} {w : Word q} {R : ℕ} {s : Env} (h : QueryIndex s C D w R) (name : String) (v : ℕ)
    (free : name∉queryRegs) : QueryIndex (s.setVar name v) C D w R := by
  apply h.copy (t := s.setVar name v) _ (fun _ _ => rfl) (fun _ => rfl)
  intro k mem
  have ne : k≠name := fun eq => free (eq ▸ mem)
  simp [Env.setVar,ne]
structure QueryPosition (s : Env) (i l x : ℕ) : Prop where
  left : s.vars "cmpI"=i
  len : s.vars "cmpLen"=l
  gap : s.vars "gapX"=x
def positionRegs := ["cmpI","cmpLen","gapX"]
theorem QueryPosition.copy {i l x : ℕ} {s t : Env} (p : QueryPosition s i l x) (regs : ∀ k∈positionRegs,t.vars k=s.vars k) :
    QueryPosition t i l x := ⟨(regs _ (by decide)).trans p.left,(regs _ (by decide)).trans p.len,(regs _ (by decide)).trans p.gap⟩
theorem QueryPosition.frame {i l x B K : ℕ} {s t : Env} {code : Com} (p : QueryPosition s i l x)
    (run : Lax808846Proofs.Reasoning.Run B code s t K) (safe : preserves code positionRegs []=true) :
    QueryPosition t i l x := p.copy (preserve_vars run safe)
theorem QueryPosition.set {i l x : ℕ} {s : Env} (p : QueryPosition s i l x) (name : String) (v : ℕ) (free : name∉positionRegs) :
    QueryPosition (s.setVar name v) i l x := by
  apply p.copy;intro k mem
  have ne : k≠name := fun eq => free (eq ▸ mem)
  simp [Env.setVar,ne]
theorem pattern_regs_native {B i l : ℕ} (D : Reg q) (w : Word q) (u : States D) (s : Env) (lim : ProbeLimits B D w.length)
    (fit : i+l ≤ w.length) (left : s.vars "cmpI"=i) (len : s.vars "cmpLen"=l) (mask : s.vars "cmpMask"=u.val) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command patternSlots) s t 9 ∧ t.vars "maskA"=i ∧ t.vars "maskB"=i+l ∧ t.vars "maskIn"=u.val := by
  have cap := lim.width
  let cert : List ScalarAssignments.Certificate := [
    ("maskA",.var "cmpI",i),
    ("maskB",.add (.var "cmpI") (.var "cmpLen"),i+l),
    ("maskIn",.var "cmpMask",u.val)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact read_scalar left (show i < B by omega)
    · exact evalB_bin (op := .add) (read_scalar left (show i < B by omega)) (read_scalar len (show l < B by omega)) (show i+l < B by omega)
    · exact read_scalar mask (u.isLt.trans lim.masks)
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent patternSlots=true;decide)
    (by change (patternSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run,results ("maskA",.var "cmpI",i) (by simp [cert]),
    results ("maskB",.add (.var "cmpI") (.var "cmpLen"),i+l) (by simp [cert]),
    results ("maskIn",.var "cmpMask",u.val) (by simp [cert])⟩
theorem start_pattern_native {B i l x R : ℕ} (C D : Reg q) (w : Word q) (u : States D) (s : Env) (ctx : QueryIndex s C D w R)
    (pos : QueryPosition s i l x) (lim : ProbeLimits B D w.length) (fit : i+l ≤ w.length) (mask : s.vars "cmpMask"=u.val) :
    ∃ t,Lax808846Proofs.Reasoning.Run B startPattern s t (segmentTime (positions D).length+11) ∧ Primary t D w i l u := by
  obtain ⟨v,init,a,b,m⟩ := pattern_regs_native D w u s lim fit pos.left pos.len mask
  have vc := ctx.frame init (by decide)
  obtain ⟨z,compute,val⟩ := segment_mask_native D w u v vc.probe.masks lim.matrix lim.masks a b m (by omega) fit
  have out : z.vars "maskOut"=(back (letterMask D) (slice w i l) u).val := by simpa only [Nat.add_sub_cancel_left] using val
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "cmpStart") (read_scalar out ((back (letterMask D) (slice w i l) u).isLt.trans lim.masks))
  have all := init.seq (compute.seq save)
  have tc := ctx.frame all (by decide)
  exact ⟨_,all.mono (by change 9+(_+2) ≤ _;omega),tc.probe,tc.size,tc.last,tc.starts,(all.frame_var _ (by decide)).trans pos.left,
    (all.frame_var _ (by decide)).trans pos.len,(all.frame_var _ (by decide)).trans mask,by simp⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RectangleMaskScan
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem filter_mask_native {B m : ℕ} (mask flag : String) (s : Env) (b : Bool) (word : s.vars mask=m) (result : s.vars flag=b.toNat)
    (mf : m < B) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (filterMask mask flag) s t 8 ∧ t.vars flag=(m.testBit 0 && b).toNat := by
  have bit := read_bit_native (read_scalar word mf) (evalB_lit (show 0 < B by omega)) one
  have resultBit := evalB_bin (op := .and) bit (read_scalar result (bool_word _ one)) (by rw [and_word];exact bool_word _ one)
  rw [and_word] at resultBit
  exact ⟨_,Lax808846Proofs.Reasoning.Run.assign resultBit,by simp⟩
noncomputable def acceptsPair (C D : Reg q) (w : Word q) (i l x : ℕ) (c : States C) (u : States D) :=
  u.val.testBit 0 && hitRectangle (letterMask D) (finalMask D) (natStep C) (maskCount C) (finalMask C).val w (slice w i l) x c.val u
theorem mask_candidate_native {B i l x R : ℕ} (C D : Reg q) (w : Word q) (c : States C) (u : States D) (s : Env)
    (ctx : QueryIndex s C D w R) (p : QueryPosition s i l x) (lim : ProbeLimits B D w.length) (bud : BoxLimits B C D w R)
    (fit : i+l ≤ w.length) (xf : x ≤ w.length) (colour : s.vars "gapColour"=c.val) (mask : s.vars "cmpMask"=u.val) :
    ∃ t,Lax808846Proofs.Reasoning.Run B maskCandidate s t (maskTime (positions D).length R ((w.length+1).log2+1)) ∧
      t.vars "rxHit"=(acceptsPair C D w i l x c u).toNat := by
  obtain ⟨v,build,primary⟩ := start_pattern_native C D w u s ctx p lim fit mask
  have vc := ctx.frame build (by decide)
  obtain ⟨z,hit,val⟩ := hit_native C D w c u v primary vc.tables lim bud fit xf ((build.frame_var _ (by decide)).trans p.gap)
    ((build.frame_var _ (by decide)).trans colour) vc.width vc.rounds vc.stride
  obtain ⟨t,accept,val'⟩ := filter_mask_native "cmpMask" "rxHit" z _ ((hit.frame_var _ (by decide)).trans primary.mask) val (u.isLt.trans lim.masks)
    (by have := lim.width;omega)
  exact ⟨t,(build.seq (hit.seq accept)).mono (by unfold maskTime;omega),val'⟩
theorem suffix_scan_native {B i l x R : ℕ} (C D : Reg q) (w : Word q) (c : States C) (s : Env) (ctx : QueryIndex s C D w R)
    (p : QueryPosition s i l x) (lim : ProbeLimits B D w.length) (bud : BoxLimits B C D w R) (fit : i+l ≤ w.length) (xf : x ≤ w.length)
    (colour : s.vars "gapColour"=c.val) :
    ∃ t,Lax808846Proofs.Reasoning.Run B suffixScan s t (suffixTime (positions D).length R ((w.length+1).log2+1)) ∧
      t.vars "suffixHit"=((List.finRange (maskCount D)).any (acceptsPair C D w i l x c)).toNat := by
  let P (t : Env) := QueryIndex t C D w R ∧ QueryPosition t i l x ∧ t.vars "gapColour"=c.val
  have one : 1 < B := by have := lim.width;omega
  obtain ⟨t,loop,_,out⟩ := scan_answers_native "cmpMask" "cmpM" "suffixHit" "rxHit" maskCandidate P s (acceptsPair C D w i l x c)
    lim.masks one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨ctx,p,colour⟩ ctx.probe.count
    (fun v props name eq n => by rcases eq with rfl|rfl <;> exact ⟨props.1.set _ _ (by decide),props.2.1.set _ _ (by decide),by simp [props.2.2]⟩)
    (fun u v props mask => by
      obtain ⟨z,run,ok⟩ := mask_candidate_native C D w c u v props.1 props.2.1 lim bud fit xf props.2.2 mask
      exact ⟨z,run,⟨props.1.frame run (by decide),props.2.1.frame run (by decide),(run.frame_var _ (by decide)).trans props.2.2⟩,ok⟩)
  exact ⟨t,loop,out⟩
theorem regex_query_native {B i l x R : ℕ} (C D : Reg q) (w : Word q) (s : Env) (ctx : QueryIndex s C D w R)
    (p : QueryPosition s i l x) (lim : ProbeLimits B D w.length) (bud : BoxLimits B C D w R) (fit : i+l ≤ w.length) (xf : x ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B regexQuery s t (regexTime (positions C).length (positions D).length R ((w.length+1).log2+1)) ∧
      t.vars "regexHit"=(regRectangle C D w (slice w i l) x).toNat := by
  let P (v : Env) := QueryIndex v C D w R ∧ QueryPosition v i l x
  let f (c : States C) := c.val.testBit 0 && (List.finRange (maskCount D)).any (acceptsPair C D w i l x c)
  have one : 1 < B := by have := lim.width;omega
  have small : maskCount C < B := by have h := bud.gap;rw [Nat.succ_mul] at h;omega
  obtain ⟨t,loop,_,out⟩ := scan_answers_native (K := suffixTime (positions D).length R ((w.length+1).log2+1)+8)
    "gapColour" "gapM" "regexHit" "suffixHit" gapCandidate P s f small one
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨ctx,p⟩ ctx.width
    (fun v props name eq n => by rcases eq with rfl|rfl <;> exact ⟨props.1.set _ _ (by decide),props.2.set _ _ (by decide)⟩)
    (fun c v props colour => by
      obtain ⟨z,search,val⟩ := suffix_scan_native C D w c v props.1 props.2 lim bud fit xf colour
      obtain ⟨t,keep,result⟩ := filter_mask_native "gapColour" "suffixHit" z _ ((search.frame_var _ (by decide)).trans colour) val (c.isLt.trans small) one
      have go := search.seq keep
      exact ⟨t,go,⟨props.1.frame go (by decide),props.2.frame go (by decide)⟩,result⟩)
  exact ⟨t,loop,out⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.OrientedCandidateMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem prepared_candidate_native {B cap R i l : ℕ} (A E C D : Reg q) (w : Word q) (s : Env)
    (front : MatchContext cap 1 A E D w s) (idx : QueryIndex s C D w R) (p : QueryPosition s i l (i+l))
    (sides : MatchLimits B cap 1 A E D w.length) (lim : ProbeLimits B D w.length) (bud : BoxLimits B C D w R) (fit : i+l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B preparedCandidate s t (preparedTime (positions A).length (positions E).length (positions C).length
      (positions D).length R ((w.length+1).log2+1)) ∧ t.vars "candidateOK"=(candidate A E C D w i l).toNat := by
  obtain ⟨v,test,pos⟩ := front_native A E D w s front sides p.left p.gap fit
  obtain ⟨z,find,hit⟩ := regex_query_native C D w v (idx.frame test (by decide)) (p.frame test (by decide)) lim bud fit fit
  have kept := (find.frame_var _ (by decide)).trans pos
  have one : 1 < B := by have := lim.width;omega
  have both := evalB_bin (op := .and) (read_scalar kept (bool_word _ one)) (read_scalar hit (bool_word _ one))
    (by rw [and_word];exact bool_word _ one)
  rw [and_word] at both
  have put := Lax808846Proofs.Reasoning.Run.assign (x := "candidateOK") both
  exact ⟨_,(test.seq (find.seq put)).mono (by change _+(_+4) ≤ _;unfold preparedTime;omega),by simp [candidate,fit]⟩
def positionValue (back : Bool) (n raw l : ℕ) := if back then n-(raw+l) else raw
theorem candidate_slots_native {B n raw l : ℕ} (back : Bool) (s : Env) (size : s.vars "textSize"=n)
    (start : s.vars "candRaw"=raw) (len : s.vars "candHeight"=l) (fit : raw+l ≤ n) (nf : n < B) :
    let i := positionValue back n raw l
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command (candidateSlots back)) s t 25 ∧ QueryPosition t i l (i+l) := by
  intro i
  have room : i+l ≤ n := by dsimp [i,positionValue];split <;> omega
  have heightVal := read_scalar len (show l < B by omega)
  have rawVal := read_scalar start (show raw < B by omega)
  have add := evalB_bin (op := .add) rawVal heightVal (show raw+l < B by omega)
  have selected : (positionExpr back).evalB B s=some i := by
    cases back
    · exact rawVal
    · exact evalB_bin (op := .sub) (read_scalar size nf) add (show n-(raw+l) < B by omega)
  let cert : List ScalarAssignments.Certificate := [
    ("cmpI",positionExpr back,i),
    ("cmpLen",.var "candHeight",l),
    ("gapX",.add (positionExpr back) (.var "candHeight"),i+l)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact selected
    · exact heightVal
    · exact evalB_bin (op := .add) selected heightVal (show i+l < B by omega)
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent (candidateSlots back)=true;cases back <;> decide)
    (by change ((candidateSlots back).map Prod.fst).Nodup;cases back <;> decide) verified
  exact ⟨t,run.mono (by change ScalarAssignments.cost (candidateSlots back) ≤ 25;cases back <;> decide),results ("cmpI",positionExpr back,i) (by simp [cert]),
    results ("cmpLen",.var "candHeight",l) (by simp [cert]),
    results ("gapX",.add (positionExpr back) (.var "candHeight"),i+l) (by simp [cert])⟩
noncomputable def itemResult (back : Bool) (A E C D : Reg q) (v : Word q) (raw l : ℕ) :=
  decide (raw+l ≤ v.length) && candidate A E C D v (positionValue back v.length raw l) l
theorem oriented_item_native {B cap R raw l : ℕ} (back : Bool) (A E C D : Reg q) (w : Word q) (s : Env)
    (front : MatchContext cap 1 A E D w s) (idx : QueryIndex s C D w R) (sides : MatchLimits B cap 1 A E D w.length)
    (lim : ProbeLimits B D w.length) (bud : BoxLimits B C D w R) (start : s.vars "candRaw"=raw) (length : s.vars "candHeight"=l)
    (rf : raw ≤ w.length) (lf : l ≤ w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (orientedItem back) s t (itemTime (positions A).length (positions E).length (positions C).length
      (positions D).length R ((w.length+1).log2+1)) ∧ t.vars "candidateOK"=(itemResult back A E C D w raw l).toNat := by
  have cap := lim.width
  have add := evalB_bin (op := .add) (read_scalar start (by omega : raw < B)) (read_scalar length (by omega : l < B)) (show raw+l < B by omega)
  have cond := evalB_condLt (read_scalar front.textSize (by omega)) add
  by_cases fit : raw+l ≤ w.length
  · obtain ⟨v,prep,pos⟩ := candidate_slots_native back s front.textSize start length fit (by omega : w.length < B)
    have endOk : positionValue back w.length raw l+l ≤ w.length := by unfold positionValue;split <;> omega
    obtain ⟨t,test,result⟩ := prepared_candidate_native A E C D w v (front.frame prep (by cases back <;> decide)) (idx.frame prep (by cases back <;> decide))
      pos sides lim bud endOk
    have go := Lax808846Proofs.Reasoning.Run.ite_false (c := Com.assign "candidateOK" (.lit 0)) (cond.trans (congrArg some (decide_eq_false (show ¬w.length < raw+l by omega)))) (prep.seq test)
    exact ⟨t,go.mono (by change 6+(25+_) ≤ _;unfold itemTime;omega),by simpa only [itemResult,decide_eq_true fit,Bool.true_and] using result⟩
  · have put := Lax808846Proofs.Reasoning.Run.assign (x := "candidateOK") (evalB_lit (σ := s) (show 0 < B by omega))
    have go := Lax808846Proofs.Reasoning.Run.ite_true (d := Com.seq (ScalarAssignments.command (candidateSlots back)) preparedCandidate)
      (cond.trans (congrArg some (decide_eq_true (show w.length < raw+l by omega)))) put
    exact ⟨_,go.mono (by change 6+2 ≤ _;unfold itemTime;omega),by simp [itemResult,fit]⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.CutScanCost
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open BoundaryHistory
variable {q : ℕ}
@[simp] theorem oriented_length (back : Bool) (w : Word q) : (orientedText back w).length=w.length := by cases back <;> simp [orientedText]
theorem item_agrees (back : Bool) (A E C D : Reg q) (w : Word q) (raw l : ℕ) :
    itemResult back A E C D (orientedText back w) raw l=
      (if back then decide (raw+l ≤ w.length) && candidate A E C D w.reverse (w.length-(raw+l)) l else candidate A E C D w raw l) := by
  cases back
  · by_cases h : raw+l ≤ w.length <;> simp [itemResult,orientedText,positionValue,candidate,h]
  · simp [itemResult,orientedText,positionValue]
theorem any_offsets (f : ℕ → Bool) (base count : ℕ) :
    (List.finRange count).any (fun i => f (base+i.val))=(List.range' base count).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and,List.mem_range']
  constructor
  · rintro ⟨j,hit⟩;exact ⟨_,⟨j.val,j.isLt,by simp⟩,hit⟩
  · rintro ⟨r,⟨j,jf,eq⟩,h⟩
    simp only [Nat.one_mul] at eq
    exact ⟨⟨j,jf⟩,by simpa [eq] using h⟩
theorem count_sum (v : ℕ → ℕ) (n : ℕ) : (∑ i ∈ Finset.range n,lightCount v n i) ≤ (n+1)*(n+1).log2 := by
  have lists (f : ℕ → ℕ) (k : ℕ) : (∑ i ∈ Finset.range k,f i)=((List.range k).map f).sum := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  rw [lists,List.range_eq_range']
  exact all_cuts_budget v n
theorem scan_cost (v : ℕ → ℕ) (work n : ℕ) :
    2+((∑ i ∈ Finset.range n,(26+((work+17)*lightCount v n i+8)+12))+6) ≤ cutScanTime work n := by
  have each (i : ℕ) : 26+((work+17)*lightCount v n i+8)+12=(work+17)*lightCount v n i+46 := by omega
  simp only [each,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have bound := Nat.mul_le_mul_left (work+17) (count_sum v n)
  unfold cutScanTime
  change 2+((work+17)*(∑ i ∈ Finset.range n,lightCount v n i)+n*46+6) ≤ _
  omega
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.CutRowScan
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
structure ScanData (s : Env) (cap R : ℕ) (A E C D : Reg q) (w v : Word q) : Prop where
  front : MatchContext cap 1 A E D v s
  query : QueryIndex s C D v R
  cuts : CutTables s w
theorem ScanData.frame {w v : Word q} {A E C D : Reg q} {cap R B K : ℕ} {s t : Env} {code : Com} (h : ScanData s cap R A E C D w v)
    (run : Lax808846Proofs.Reasoning.Run B code s t K) (f : preserves code coreRegs coreBanks=true)
    (r : preserves code queryRegs queryBanks=true) (c : preserves code [] cutBanks=true) : ScanData t cap R A E C D w v :=
  ⟨h.front.frame run f,h.query.frame run r,h.cuts.frame run c⟩
theorem ScanData.set {w v : Word q} {A E C D : Reg q} {cap R : ℕ} {s : Env} (h : ScanData s cap R A E C D w v)
    (name : String) (value : ℕ) (f : name∉coreRegs) (r : name∉queryRegs) : ScanData (s.setVar name value) cap R A E C D w v :=
  ⟨h.front.set name value f,h.query.set name value r,h.cuts.copy (fun _ _ => rfl)⟩
def rowRegs := ["candBase","candCount","candHeight"]
theorem LightRow.copy {w : Word q} {k : ℕ} {s t : Env} (h : LightRow s w k) (regs : ∀ a∈rowRegs,t.vars a=s.vars a) : LightRow t w k :=
  ⟨(regs _ (by decide)).trans h.base,(regs _ (by decide)).trans h.count,(regs _ (by decide)).trans h.height⟩
theorem LightRow.set {w : Word q} {k : ℕ} {s : Env} (h : LightRow s w k) (name : String) (v : ℕ) (f : name∉rowRegs) :
    LightRow (s.setVar name v) w k := h.copy (fun a ha => by have ne : a≠name := fun eq => f (eq ▸ ha);simp [Env.setVar,ne])
noncomputable def rowAnswer (back : Bool) (A E C D : Reg q) (w v : Word q) (k : ℕ) :=
  (lightRanks (heightAt w) w.length k).any fun r => itemResult back A E C D v (startAt w r) (heightAt w k)
theorem probe_cut_native {B cap R : ℕ} (back : Bool) (A E C D : Reg q) (w v : Word q) (k : Fin w.length) (s : Env)
    (data : ScanData s cap R A E C D w v) (bud : ScanLimits B cap R A E C D v) (same : v.length=w.length) (row : LightRow s w k.val) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (probeCut back) s t ((workPerCandidate A E C D R v.length+17)*lightCount (heightAt w) w.length k.val+8) ∧
      t.vars "rowHit"=(rowAnswer back A E C D w v k.val).toNat := by
  let P (a : Env) := ScanData a cap R A E C D w v ∧ LightRow a w k.val
  let base := lightStart (heightAt w) w.length k.val
  let m := lightCount (heightAt w) w.length k.val
  let f (r : ℕ) := itemResult back A E C D v (startAt w r) (heightAt w k.val)
  have cap' := bud.probe.width
  have nf : w.length+1 < B := by omega
  have degrees := reaches (heightAt w) k.isLt
  have kf := k.isLt
  have small : m < B := by dsimp [m,lightCount];omega
  obtain ⟨t,loop,_,out⟩ := scan_answers_native (K := 5+workPerCandidate A E C D R v.length)
    "cutOffset" "candCount" "rowHit" "candidateOK" (offsetItem back) P s (fun j : Fin m => f (base+j.val)) small (by omega)
    (by decide) (by decide) (by decide) (by cases back <;> decide) (by cases back <;> decide) (by cases back <;> decide) ⟨data,row⟩ row.count
    (fun a h name eq val => by rcases eq with rfl|rfl <;> exact ⟨h.1.set _ _ (by decide) (by decide),h.2.set _ _ (by decide)⟩)
    (fun j a inv off => by
      obtain ⟨u,loadRaw,raw⟩ := raw_at_offset_native w k j a inv.1.cuts inv.2 off nf
      have info := inv.1.frame loadRaw (by decide) (by decide) (by decide)
      have bounded := ((heights_ok w k.val _).mp (le_refl _)).1
      obtain ⟨z,test,bit⟩ := oriented_item_native back A E C D v u info.front info.query bud.front bud.probe bud.box raw
        ((loadRaw.frame_var _ (by decide)).trans inv.2.height) (by rw [same];apply start_fits) (by omega)
      have all := loadRaw.seq test
      exact ⟨z,all,⟨inv.1.frame all (by cases back <;> decide) (by cases back <;> decide) (by cases back <;> decide),
        inv.2.copy (preserve_vars all (regs := rowRegs) (banks := []) (by cases back <;> decide))⟩,bit⟩)
  have result := any_offsets f base m
  rw [result] at out
  refine ⟨t,loop.mono ?_,out⟩
  rw [show 5+workPerCandidate A E C D R v.length+12=workPerCandidate A E C D R v.length+17 by omega]
theorem row_item_native {B cap R : ℕ} (back : Bool) (A E C D : Reg q) (w v : Word q) (k : Fin w.length) (s : Env)
    (data : ScanData s cap R A E C D w v) (bud : ScanLimits B cap R A E C D v) (same : v.length=w.length) (atRow : s.vars "cutRow"=k.val) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (rowItem back) s t (26+((workPerCandidate A E C D R v.length+17)*lightCount (heightAt w) w.length k.val+8)) ∧
      t.vars "rowHit"=(rowAnswer back A E C D w v k.val).toNat := by
  obtain ⟨u,read,row⟩ := read_light_native w k s data.cuts atRow (by have := bud.probe.width;omega : w.length+1 < B)
  obtain ⟨t,go,out⟩ := probe_cut_native back A E C D w v k u (data.frame read (by decide) (by decide) (by decide)) bud same row
  exact ⟨t,read.seq go,out⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.OrientedCutMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem oriented_scan_native {B cap R : ℕ} (back : Bool) (A E C D : Reg q) (w : Word q) (s : Env)
    (data : ScanData s cap R A E C D w (orientedText back w)) (lim : ScanLimits B cap R A E C D (orientedText back w)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (orientedScan back) s t (cutScanTime (workPerCandidate A E C D R w.length) w.length) ∧
      t.vars "orientationHit"=(scanOriented back A E C D w).toNat := by
  let v := orientedText back w
  let f := rowAnswer back A E C D w v
  let W := workPerCandidate A E C D R w.length
  let cost (i : ℕ) := 26+((W+17)*lightCount (heightAt w) w.length i+8)
  let P (z : Env) := ScanData z cap R A E C D w v
  have same : v.length=w.length := oriented_length .. 
  have cap' := lim.probe.width
  change 2*v.length+3 < B at cap'
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "orientationHit") (evalB_lit (σ := s) (show 0 < B by omega))
  let a := s.setVar "orientationHit" 0
  have ad : P a := data.set _ _ (by decide) (by decide)
  obtain ⟨t,scan,_,answer⟩ := weighted_disjunction (B := B) "cutRow" "textSize" "orientationHit" "rowHit" (rowItem back) P a false
    (fun i : Fin w.length => f i.val) cost (by omega) (by omega) (by decide) (by decide) (by decide)
    (by cases back <;> decide) (by cases back <;> decide) (by cases back <;> decide) ad (ad.front.textSize.trans same) (by simp [a])
    (fun z h name eq val => by rcases eq with rfl|rfl <;> exact h.set _ _ (by decide) (by decide))
    (fun i z h atRow => by
      obtain ⟨v',step,out⟩ := row_item_native back A E C D w v i z h lim same atRow
      refine ⟨v',?_,h.frame step (by cases back <;> decide) (by cases back <;> decide) (by cases back <;> decide),out⟩
      simpa only [cost,W,same] using step)
  have full : (List.range w.length).any f=scanOriented back A E C D w := by
    unfold scanOriented cutScan
    apply congrArg (List.any (List.range w.length))
    funext k
    unfold f rowAnswer
    apply congrArg (List.any (lightRanks (heightAt w) w.length k))
    funext r
    exact item_agrees back A E C D w _ _
  exact ⟨t,(zero.seq scan).mono (scan_cost _ _ _),by simpa only [Bool.false_or,fin_any_range,full] using answer⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.JobTextSource
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
def sourceBanks := ["sourceLetters","sourceReverse"]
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

-- BackreferenceMatching.BranchTextTables
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
def baseRegisters := ["originalLength","numRecords"]
def baseArrays := sourceBanks++cutBanks++recordBanks
theorem BaseText.frame {B K : ℕ} {s t : Env} {c : Com} {w : Word q} (h : BaseText s w) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (safe : preserves c baseRegisters baseArrays=true) : BaseText t w := by
  have scalar := preserve_vars run safe
  have arr := preserve_arrays run safe
  exact ⟨⟨(scalar _ (by decide)).trans h.source.length,h.source.forward.copy (arr _ (by decide)),h.source.backward.copy (arr _ (by decide))⟩,
    h.cuts.copy (fun k hk => arr k (by simp [baseArrays,hk])),
    h.repetitions.frame (scalar _ (by decide)) (fun k hk => arr k (by simp [baseArrays,hk]))⟩
theorem OriginalSuffix.frame {B K : ℕ} {s t : Env} {c : Com} {w : Word q} (h : OriginalSuffix s w) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (safe : preserves c [] (suffixBanks nativeNames)=true) : OriginalSuffix t w :=
  ⟨table_frame h.index run safe,h.logs.copy (preserve_arrays run safe _ (by decide)),h.powers.copy (preserve_arrays run safe _ (by decide))⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RunShortJob
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
theorem run_short_job_native {B cap base : ℕ} (p : Branch q) (w : Word q) (s : Env) (src : TextSource s w) (suffix : OriginalSuffix s w)
    (atJob : JobAt s base (shortJob p)) (ptr : s.vars "patternPtr"=firstOffset base) (lim : ShortJobLimits B cap base p w) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (runShortJob q) s t (runShortTime p w.length) ∧ t.vars "jobHit"=(shortMatcher (directBranchIndices p w)).toNat := by
  have fit := lim.lookup.text
  obtain ⟨u,orient,_,size,letters,_⟩ := orient_text_native (B := B) false w s src (by omega) lim.alphabet (fun k => lim.textRoom.trans (room k))
  have suf := suffix.frame orient (by decide)
  have data : InstallationData u w cap := ⟨size,letters,suf.logs,fun k => by rw [array_length orient];exact room k⟩
  obtain ⟨v,prepare,ctx⟩ := short_prepare_native p w u data (atJob.copyTo (orient.frame_arr _ (by decide)))
    ((orient.frame_var _ (by decide)).trans ptr) suf.index suf.powers lim.tables lim.alphabet lim.bound (by omega)
  obtain ⟨z,scan,answer⟩ := first_scan_native p w v ctx lim.lookup
  have out := Lax808846Proofs.Reasoning.Run.assign (x := "jobHit") (read_scalar answer (bool_word _ (show 1 < B by omega)))
  exact ⟨_,(orient.seq (prepare.seq (scan.seq out))).mono (by change _+(_+(_+2)) ≤ _;unfold runShortTime;omega),by simp⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.HistoryPriorityTables
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine LayerGap.Native
variable {q m : ℕ}
theorem build_priorities_native {B f : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (s : Env)
    (input : LayerInput s (totalStep δ) w m f) (lim : Limits B q w.length m) (radix : s.vars "radix"=alphabetRange m)
    (rf : alphabetRange m < B) (hist : alphabetRange m ≤ (s.arrs "hist").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildPriorities s t ((29*alphabetRange m+77*m+68)*w.length+27*m+22) ∧
      Rows t "prRows" (PriorityRow δ w) (w.length+1) := by
  let I k (v : Env) := v.vars "gpLayer"=k ∧ LayerInput v (totalStep δ) w m f ∧ v.vars "radix"=alphabetRange m ∧
    alphabetRange m ≤ (v.arrs "hist").length ∧ Rows v "prRows" (PriorityRow δ w) k ∧ Window v "prCurrent" m (PriorityRow δ w k)
  obtain ⟨v,start,seed⟩ := initial_native δ w s input.width lim.width (by have := lim.text;omega) (input.room _)
  have init : I 0 (v.setVar "gpLayer" 0) := ⟨by simp,(input.after start (by decide)).counter _,
    by simpa using (start.frame_var _ (by decide)).trans radix,by change alphabetRange m ≤ (v.arrs "hist").length;rw [array_length start];exact hist,
    by intro k hk;omega,seed.setVar ..⟩
  have step k (live : k < w.length) u (inv : I k u) :
      ∃ t,Lax808846Proofs.Reasoning.Run B priorityLevel u t (29*alphabetRange m+77*m+60) ∧ t.vars "gpLayer"=k ∧ I (k+1) (t.setVar "gpLayer" (k+1)) := by
    obtain ⟨idx,ui,range,space,past,row⟩ := inv
    obtain ⟨t,run,table,next⟩ := priority_layer_native δ w u ui lim live idx range rf space past row
    exact ⟨t,run,(run.frame_var _ (by decide)).trans idx,by simp,(ui.after run (by decide)).counter _,
      by simpa using (run.frame_var _ (by decide)).trans range,by change alphabetRange m ≤ (t.arrs "hist").length;rw [array_length run];exact space,
      table.copy rfl,next.setVar ..⟩
  obtain ⟨u,loop,idx,ui,_,_,rows,row⟩ := for_range "gpLayer" "gpN" priorityLevel I (by have := lim.text;omega) (fun _ _ h => ⟨h.1,h.2.1.length⟩) step v init
  obtain ⟨t,save,all,_⟩ := save_level_native "prCurrent" "prRows" (by decide) (totalStep δ) w u ui lim idx (le_refl _) _ rows row
    (fun i => (ordinal_bound _ _).trans_lt lim.width)
  exact ⟨t,(start.seq (loop.seq save)).mono (by simp only [Nat.add_mul];omega),all⟩
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.WeaveTableMachine
section
namespace BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine LayerGap.Native
variable {q m : ℕ}
theorem even_cell (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) {j : ℕ} (jf : j ≤ w.length) :
    (decorate δ w z)[2*j]?=some (colour (back δ (w.drop j) z)) := by
  have eq := congrArg (fun a : Word (m+q) => a[0]?) (drop_boundary δ w z jf)
  simp only [List.getElem?_drop,Nat.add_zero] at eq
  rw [eq]
  cases w.drop j <;> rfl
theorem odd_cell (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) {j : ℕ} (jf : j < w.length) :
    (decorate δ w z)[2*j+1]?=some (letter w[j]) := by
  have eq := congrArg (fun a : Word (m+q) => a[1]?) (drop_boundary δ w z jf.le)
  simp only [List.getElem?_drop] at eq
  rw [eq,List.drop_eq_getElem_cons jf]
  rfl
theorem weave_native {B : ℕ} (δ : Fin q → Fin m → Fin m) (w : Word q) (z : Fin m) (s : Env)
    (input : LayerInput s (totalStep δ) w m z.val) (lim : Limits B q w.length m) (lenFit : 2*w.length+2 < B)
    (alph : m+q < B) (states : Window s "suffixStates" (w.length+1) (fun i => (stateAt δ w z i.val).val))
    (space : 2*w.length+1 ≤ (s.arrs "decValues").length) :
    let a := decorate δ w z
    ∃ t,Lax808846Proofs.Reasoning.Run B makeWeave s t (38*(w.length+1)+20) ∧ Window t "decValues" a.length (fun i => a[i.val].val) := by
  intro a
  let n := w.length
  have nf : n+1 < B := lim.text
  have one : 1 < B := by omega
  have nf' : w.length < B := by have := lim.text;omega
  let v := s.setVar "length" (n+1)
  have pre := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .add) (read_scalar input.length nf') (evalB_lit one) nf)
  have evenRead (i : Fin (n+1)) (u : Env) (idx : u.vars "index"=i.val) (same : Unchanged v u "decValues") :
      twiceIndex.evalB B u=some (2*i.val) ∧
      (Lax808846Proofs.Imp.Expr.get "suffixStates" (.sub (.var "gpN") (.var "index"))).evalB B u=some (back δ (w.drop i.val) z).val := by
    have f : i.val ≤ w.length := Nat.le_of_lt_succ i.isLt
    have ix := read_scalar idx (i.isLt.trans nf)
    have ptr := evalB_bin (op := .sub) (read_scalar ((same.scalar _ (by decide)).trans (show v.vars "gpN"=n by simpa [v,n] using input.length)) nf') ix (show n-i.val < B by omega)
    have eq := states.get ⟨n-i.val,by dsimp [n];omega⟩
    have value : (u.arrs "suffixStates")[n-i.val]?=some (back δ (w.drop i.val) z).val := by
      rw [same.array _ (by decide)];simpa only [v,n,Env.setVar,stateAt,Nat.sub_sub_self f] using eq
    exact ⟨evalB_bin (op := .mul) (evalB_lit (show 2 < B by omega)) ix (by change 2*i.val < B;omega),
      evalB_get ptr value ((back δ _ z).isLt.trans lim.width)⟩
  obtain ⟨u,even,ev,_⟩ := tabulate_native "decValues" _ _ v (fun i : Fin (n+1) => 2*i.val) (fun i => (back δ (w.drop i.val) z).val)
    (by simp [v]) nf (fun i => by change 2*i.val < (s.arrs "decValues").length;have := i.isLt;dsimp [n] at *;omega)
    (fun i j eq => Fin.ext (by change 2*i.val=2*j.val at eq;omega)) evenRead
  have en : u.vars "gpN"=n := (even.frame_var _ (by decide)).trans (by simpa [v,n] using input.length)
  let y := u.setVar "length" n
  have mid := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar en nf')
  have first := pre.seq (even.seq mid)
  have oddRead (i : Fin n) (t : Env) (ix : t.vars "index"=i.val) (same : Unchanged y t "decValues") :
      (Lax808846Proofs.Imp.Expr.add twiceIndex (.lit 1)).evalB B t=some (2*i.val+1) ∧
      (Lax808846Proofs.Imp.Expr.add (.var "pieces") (.get "gapText" (.var "index"))).evalB B t=some (m+(w[i.val]).val) := by
    have f : i.val < w.length := i.isLt
    have index := read_scalar ix (f.trans nf')
    have word := evalB_get index (show (t.arrs "gapText")[i.val]?=some (w[i.val]).val by
      rw [same.array _ (by decide),first.frame_arr _ (by decide)];exact input.text.get i) ((w[i.val]).isLt.trans lim.alphabet)
    exact ⟨evalB_bin (op := .add) (evalB_bin (op := .mul) (evalB_lit (show 2 < B by omega)) index (show 2*i.val < B by omega))
      (evalB_lit one) (show 2*i.val+1 < B by omega),evalB_bin (op := .add) (read_scalar ((same.scalar _ (by decide)).trans
        ((first.frame_var _ (by decide)).trans input.pieces)) lim.width) word ((Nat.add_lt_add_left (w[i.val]).isLt m).trans alph)⟩
  obtain ⟨t,odd,od,unchanged⟩ := tabulate_native "decValues" _ _ y (fun i : Fin n => 2*i.val+1) (fun i => m+(w[i.val]).val)
    (by simp [y]) nf' (fun i => by rw [array_length first];have f : i.val < w.length := i.isLt;omega)
    (fun i j eq => Fin.ext (by change 2*i.val+1=2*j.val+1 at eq;omega)) oddRead
  refine ⟨t,(pre.seq (even.seq (mid.seq odd))).mono ?_,?_,?_⟩
  · change 4+((9+twiceIndex.size+4)*(n+1)+6+(2+((9+5+4)*n+6))) ≤ _
    dsimp [twiceIndex,Lax808846Proofs.Imp.Expr.size,n];omega
  · rw [array_length odd,array_length first];simpa only [a,decorate_length] using space
  · intro i
    have ifit : i.val < 2*w.length+1 := by simpa only [a,decorate_length] using i.isLt
    by_cases isEven : i.val%2=0
    · let j : Fin (n+1) := ⟨i.val/2,by dsimp [n];omega⟩
      have jf : j.val ≤ w.length := Nat.le_of_lt_succ j.isLt
      have pos : 2*j.val=i.val := by dsimp [j];omega
      have elem := even_cell δ w z jf
      rw [pos,List.getElem?_eq_getElem i.isLt,Option.some_inj] at elem
      rw [unchanged i.val (fun k h => by omega)]
      have entry := ev j
      rw [pos] at entry
      exact entry.trans (congrArg (fun x : Fin (m+q) => some x.val) elem.symm)
    · let j : Fin n := ⟨i.val/2,by dsimp [n];omega⟩
      have jf : j.val < w.length := j.isLt
      have pos : 2*j.val+1=i.val := by dsimp [j];omega
      have elem := odd_cell δ w z jf
      rw [pos,List.getElem?_eq_getElem i.isLt,Option.some_inj] at elem
      have entry := od j
      rw [pos] at entry
      exact entry.trans (congrArg (fun x : Fin (m+q) => some x.val) elem.symm)
end BackreferenceMatching.SubstringIndex.BoundaryHistory.Native
end

-- BackreferenceMatching.MaskTransitionCell
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Functional
variable {q : ℕ}
structure ParentHeader (s : Env) (r : Reg q) (off : ℕ) : Prop where
  pattern : PatternAt s off r
  width : s.vars "dim"=(positions r).length
  cells : s.vars "cells"=(positions r).length*(positions r).length
  offset : s.vars "transBase"=off+1+(positions r).length
  count : s.vars "parentM"=maskCount r
  total : s.vars "parentCells"=q*maskCount r
def letterAt (r : Reg q) (i : Fin (q*maskCount r)) : Fin q :=
  ⟨i.val/maskCount r,(Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos _)).mpr i.isLt⟩
theorem parent_slots_native {B off : ℕ} (r : Reg q) (i : Fin (q*maskCount r)) (s : Env) (header : ParentHeader s r off)
    (lim : ParentLimits B off r) (index : s.vars "itemIndex"=i.val) :
    let d := (positions r).length
    let a := letterAt r i
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command parentSlots) s t 24 ∧
      t.vars "sourcePtr"=off+1+d+a.val*(d*d) ∧ t.vars "targetPtr"=0 ∧ t.vars "length"=d*d ∧ t.vars "maskIn"=i.val%maskCount r := by
  intro d a
  let M := maskCount r
  have word := lim.states
  have ix := read_scalar index (i.isLt.trans lim.pairs)
  have mval := read_scalar header.count word
  have aval := evalB_bin (op := .div) ix mval (show a.val < B by exact (Nat.div_le_self ..).trans_lt (i.isLt.trans lim.pairs))
  have cellsVal := read_scalar header.cells lim.cells
  have all := lim.packed
  rw [pattern_words_length] at all
  have block := Nat.mul_le_mul_right (d*d) (show a.val+1 ≤ q from a.isLt)
  rw [Nat.succ_mul] at block
  change off+(1+d+q*(d*d)) < B at all
  have src := evalB_bin (op := .add) (read_scalar header.offset (show off+1+d < B by omega))
    (evalB_bin (op := .mul) aval cellsVal (show a.val*(d*d) < B by omega)) (show off+1+d+a.val*(d*d) < B by omega)
  have blockStart : a.val*M ≤ i.val := Nat.div_mul_le_self .. 
  have mul := evalB_bin (op := .mul) aval mval (blockStart.trans_lt (i.isLt.trans lim.pairs))
  have remEq : i.val-a.val*M=i.val%M := by
    have eq := Nat.mod_add_div i.val M
    rw [Nat.mul_comm M (i.val/M)] at eq
    change i.val%M+a.val*M=i.val at eq
    omega
  have remainder := (evalB_bin (op := .sub) ix mul (show i.val-a.val*M < B from (Nat.sub_le ..).trans_lt (i.isLt.trans lim.pairs))).trans (congrArg some remEq)
  let cert : List ScalarAssignments.Certificate := [
    ("sourcePtr",.add (.var "transBase") (.mul letterQuotient (.var "cells")),off+1+d+a.val*(d*d)),
    ("targetPtr",.lit 0,0),
    ("length",.var "cells",d*d),
    ("maskIn",parentRemainder,i.val%M)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact src
    · exact evalB_lit (show 0 < B by omega)
    · exact cellsVal
    · exact remainder
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent parentSlots=true;decide)
    (by change (parentSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run.mono (by change ScalarAssignments.cost parentSlots ≤ 24;decide),results ("sourcePtr",.add (.var "transBase") (.mul letterQuotient (.var "cells")),off+1+d+a.val*(d*d)) (by simp [cert]),
    results ("targetPtr",.lit 0,0) (by simp [cert]),
    results ("length",.var "cells",d*d) (by simp [cert]),
    results ("maskIn",parentRemainder,i.val%M) (by simp [cert])⟩
theorem parent_cell_native {B off : ℕ} (r : Reg q) (i : Fin (q*maskCount r)) (s : Env) (header : ParentHeader s r off)
    (lim : ParentLimits B off r) (index : s.vars "itemIndex"=i.val) (matrixSpace : (positions r).length*(positions r).length ≤ (s.arrs "maskMatrix").length)
    (input : (positions r).length ≤ (s.arrs "maskDigits").length) (output : (positions r).length ≤ (s.arrs "imageDigits").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B parentCell s t (parentTime (positions r).length) ∧
      t.vars "maskOut"=natStep r (letterAt r i) (i.val%maskCount r) := by
  let d := (positions r).length
  let a := letterAt r i
  have all := lim.packed
  rw [pattern_words_length] at all
  have block := Nat.mul_le_mul_right (d*d) (show a.val+1 ≤ q from a.isLt)
  rw [Nat.succ_mul] at block
  change off+(1+d+q*(d*d)) < B at all
  have one : 1 < B := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt lim.states
  obtain ⟨v,init,src,dst,len,mask⟩ := parent_slots_native r i s header lim index
  have table := (header.pattern.edge a).copy (init.frame_arr "returnWords" (by decide))
  obtain ⟨z,move,mat,_⟩ := move_block v "returnWords" "maskMatrix" _ (by decide) len src dst table
    (by change off+1+d+a.val*(d*d)+d*d < B;omega) (by simpa using lim.cells) one (by simpa [array_length init] using matrixSpace)
  have prep := init.seq move
  have mf := (Nat.mod_lt i.val (show 0 < maskCount r from Nat.two_pow_pos _)).trans lim.states
  obtain ⟨t,applyM,result⟩ := apply_mask_native "maskMatrix" _ z mat ((prep.frame_var _ (by decide)).trans header.width)
    ((move.frame_var _ (by decide)).trans mask) mf lim.width lim.states lim.cells (by decide)
    (by rwa [array_length prep]) (by rwa [array_length prep])
  exact ⟨t,(init.seq (move.seq applyM)).mono (by unfold parentTime;omega),result⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.WorkspaceTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine BackreferenceMatching.Repetition.IndexRAM
structure WorkspaceFrame (s t : Env) (regs banks : List String) : Prop where
  scalar : ∀ k∈regs,t.vars k=s.vars k
  array : ∀ k∈banks,t.arrs k=s.arrs k
  sizes : ∀ k,(t.arrs k).length=(s.arrs k).length
theorem WorkspaceFrame.set {s t : Env} {regs banks : List String} (h : WorkspaceFrame s t regs banks) (key : String) (v : ℕ)
    (free : key∉regs) : WorkspaceFrame s (t.setVar key v) regs banks :=
  ⟨fun k hk => by have ne : k≠key := fun eq => free (eq ▸ hk);simpa [Env.setVar,ne] using h.scalar k hk,h.array,h.sizes⟩
theorem computed_table {B n K : ℕ} (kernel : Com) (dst limit value : String) (regs banks : List String) (f : Fin n → ℕ) (s : Env)
    (length : s.vars limit=n) (nf : n < B) (space : n ≤ (s.arrs dst).length) (noIndex : "itemIndex"∉regs) (lenReg : limit∈regs)
    (safe : preserves kernel ("itemIndex"::regs) (dst::banks)=true) (noWrite : dst∉banks) (fits : ∀ i,f i < B)
    (entry : ∀ i : Fin n,∀ u,u.vars "itemIndex"=i.val → WorkspaceFrame s u regs banks →
      ∃ v,Lax808846Proofs.Reasoning.Run B kernel u v K ∧ v.vars value=f i) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (computedMap kernel dst limit value) s t ((K+11)*n+6) ∧ Window t dst n f := by
  let P k (u : Env) := u.vars "itemIndex"=k ∧ WorkspaceFrame s u regs banks ∧ ∀ i : Fin n,i.val < k → (u.arrs dst)[i.val]?=some (f i)
  have base : WorkspaceFrame s s regs banks := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  have init : P 0 (s.setVar "itemIndex" 0) := ⟨by simp,base.set _ _ noIndex,by intro _ h;omega⟩
  have item k (live : k < n) u (h : P k u) :
      ∃ z,Lax808846Proofs.Reasoning.Run B (mapBody kernel dst value) u z (K+3) ∧ z.vars "itemIndex"=k ∧ P (k+1) (z.setVar "itemIndex" (k+1)) := by
    let i : Fin n := ⟨k,live⟩
    obtain ⟨ix,p,old⟩ := h
    obtain ⟨v,go,result⟩ := entry i u ix p
    have kept := preserve_vars go safe
    have mem := preserve_arrays go safe
    have key := (kept _ (List.mem_cons_self ..)).trans ix
    have fit : k < (v.arrs dst).length := by rw [array_length go,p.sizes];omega
    have put := Lax808846Proofs.Reasoning.Run.store (a := dst) (read_scalar key (live.trans nf)) (read_scalar result (fits i)) fit
    let z := v.setArr dst k (f i)
    have both := go.seq put
    have remain : WorkspaceFrame s z regs banks := ⟨fun k hk => (kept k (List.mem_cons_of_mem _ hk)).trans (p.scalar _ hk),
      fun k hk => by have ne : k≠dst := fun eq => noWrite (eq ▸ hk)
                     simpa [z,Env.setArr,ne] using (mem k (List.mem_cons_of_mem _ hk)).trans (p.array _ hk),
      fun k => (array_length both k).trans (p.sizes _)⟩
    refine ⟨z,both,key,by simp,remain.set _ _ noIndex,?_⟩
    intro j before
    change (z.arrs dst)[j.val]?=_
    rw [show z.arrs dst=(v.arrs dst).set k (f i) by simp [z,Env.setArr]]
    by_cases eq : j=i
    · subst j;exact List.getElem?_set_self fit
    · have diff : k≠j.val := fun e => eq (Fin.ext e.symm)
      rw [List.getElem?_set_ne diff,mem _ (List.mem_cons_self ..)]
      exact old j (by omega)
  obtain ⟨t,loop,h⟩ := for_range "itemIndex" limit (mapBody kernel dst value) P nf (fun _ _ h => ⟨h.1,(h.2.1.scalar _ lenReg).trans length⟩) item s init
  exact ⟨t,loop,by rw [array_length loop];exact space,fun i => h.2.2 i i.isLt⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.MaskTransitionTable
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Functional
variable {q : ℕ}
def parentRegs := ["dim","cells","transBase","parentM","parentCells"]
def parentBanks := ["returnWords"]
theorem tab_parents_native {B off : ℕ} (r : Reg q) (s : Env) (input : ParentHeader s r off) (lim : ParentLimits B off r)
    (matrixSpace : (positions r).length*(positions r).length ≤ (s.arrs "maskMatrix").length)
    (digits : (positions r).length ≤ (s.arrs "maskDigits").length) (out : (positions r).length ≤ (s.arrs "imageDigits").length)
    (room : q*maskCount r ≤ (s.arrs "gapParents").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B tabParents s t ((parentTime (positions r).length+11)*(q*maskCount r)+6) ∧
      ∀ a : Fin q,∀ j : Fin (maskCount r),(t.arrs "gapParents")[a.val*maskCount r+j.val]?=some (natStep r a j.val) := by
  let M := maskCount r
  let f (i : Fin (q*M)) := natStep r (letterAt r i) (i.val%M)
  obtain ⟨t,run,entries⟩ := computed_table parentCell "gapParents" "parentCells" "maskOut" parentRegs parentBanks f s input.total lim.pairs room
    (by decide) (by decide) (by decide) (by decide) (fun i => (nat_step_small ..).trans lim.states)
    (fun i u ix frame => by
      have ui : ParentHeader u r off := ⟨input.pattern.copy (frame.array _ (by decide)),(frame.scalar _ (by decide)).trans input.width,
        (frame.scalar _ (by decide)).trans input.cells,(frame.scalar _ (by decide)).trans input.offset,(frame.scalar _ (by decide)).trans input.count,
        (frame.scalar _ (by decide)).trans input.total⟩
      exact parent_cell_native r i u ui lim ix (by rw [frame.sizes];exact matrixSpace) (by rw [frame.sizes];exact digits) (by rw [frame.sizes];exact out))
  refine ⟨t,run,?_⟩
  intro a j
  have hf := Nat.mul_le_mul_right M (show a.val+1 ≤ q from a.isLt)
  rw [Nat.succ_mul] at hf
  have jf : j.val < M := j.isLt
  let k : Fin (q*M) := ⟨a.val*M+j.val,by omega⟩
  have mp : 0 < M := Nat.two_pow_pos _
  have div : k.val/M=a.val := by change (a.val*M+j.val)/M=a.val;rw [Nat.mul_comm a.val M,Nat.mul_add_div mp,Nat.div_eq_of_lt jf,Nat.add_zero]
  have mod : k.val%M=j.val := by simp [k,Nat.add_mod,Nat.mod_eq_of_lt jf]
  have val : letterAt r k=a := Fin.ext div
  simpa only [f,val,mod] using entries.get k
theorem parents_header_native {B off : ℕ} (r : Reg q) (s : Env) (pattern : PatternAt s off r) (ptr : s.vars "patternPtr"=off)
    (lim : ParentLimits B off r) (qf : q < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (startParents q) s t 35 ∧ ParentHeader t r off := by
  obtain ⟨v,read,dim,cells,_,base,_⟩ := read_header_native s r pattern ptr qf lim.packed lim.cells
  have one : 1 < B := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt lim.states
  have pow : 1*2^(positions r).length=maskCount r := Nat.one_mul _
  have expr := evalB_bin (op := .shiftl) (evalB_lit (σ := v) one) (read_scalar dim lim.width) (show 1*2^(positions r).length < B by rw [pow];exact lim.states)
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "parentM") (expr.trans (congrArg some pow))
  let a := v.setVar "parentM" (maskCount r)
  have m := read_scalar (show a.vars "parentM"=maskCount r by simp [a]) lim.states
  have total := Lax808846Proofs.Reasoning.Run.assign (x := "parentCells") (evalB_bin (op := .mul) (evalB_lit (σ := a) qf) m lim.pairs)
  have saved := set.seq total
  have all := read.seq saved
  exact ⟨_,(read.seq (set.seq total)).mono (by change 25+(4+4) ≤ 35;decide),pattern.copy (all.frame_arr _ (by change "returnWords"∉([] : List String);decide)),(saved.frame_var _ (by change "dim"∉["parentM","parentCells"];decide)).trans dim,
    (saved.frame_var _ (by change "cells"∉["parentM","parentCells"];decide)).trans cells,(saved.frame_var _ (by change "transBase"∉["parentM","parentCells"];decide)).trans base,by simp [a],by simp⟩
theorem read_final_mask_native {B off : ℕ} (r : Reg q) (s : Env) (input : ParentHeader s r off) (lim : ParentLimits B off r)
    (ptr : s.vars "patternPtr"=off) (space : (positions r).length ≤ (s.arrs "terminalDigits").length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B readFinalMask s t (36*(positions r).length+16) ∧ t.vars "maskOut"=(finalMask r).val := by
  let d := (positions r).length
  let f (i : ℕ) := if h : i < d then (continuation r ⟨i,h⟩).matchEpsilon else false
  obtain ⟨v,copy,vals⟩ := nullable_native s r "terminalDigits" (by decide) input.pattern input.width ptr lim.packed space
  have bits : Window v "terminalDigits" d (fun i => (f i.val).toNat) := vals.map (fun i => by simp [f,i.isLt])
  obtain ⟨t,packRun,result⟩ := pack_native "terminalDigits" v f ((copy.frame_var _ (by decide)).trans input.width) bits lim.width lim.states
  exact ⟨t,(copy.seq packRun).mono (by omega),result⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MaskLayerInput
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Automata.ResidualMask.Native Functional BoundaryHistory BoundaryHistory.Native LayerGap.Native Repetition.IndexRAM
variable {q : ℕ}
theorem layer_slots_native {B off : ℕ} (r : Reg q) (w : Word q) (s : Env) (lim : ParentLimits B off r) (nf : w.length < B)
    (terminal : s.vars "maskOut"=(finalMask r).val) (count : s.vars "parentM"=maskCount r) (text : s.vars "textSize"=w.length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command layerSlots) s t 9 ∧ t.vars "length"=maskCount r ∧
      t.vars "pieces"=maskCount r ∧ t.vars "gpFinal"=(finalMask r).val ∧ t.vars "gpN"=w.length := by
  let cert : List ScalarAssignments.Certificate := [
    ("length",.var "parentM",maskCount r),
    ("pieces",.var "parentM",maskCount r),
    ("gpFinal",.var "maskOut",(finalMask r).val),
    ("gpN",.var "textSize",w.length)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact read_scalar count lim.states
    · exact read_scalar count lim.states
    · exact read_scalar terminal ((finalMask r).isLt.trans lim.states)
    · exact read_scalar text nf
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent layerSlots=true;decide)
    (by change (layerSlots.map Prod.fst).Nodup;decide) verified
  exact ⟨t,run,results ("length",.var "parentM",maskCount r) (by simp [cert]),
    results ("pieces",.var "parentM",maskCount r) (by simp [cert]),
    results ("gpFinal",.var "maskOut",(finalMask r).val) (by simp [cert]),
    results ("gpN",.var "textSize",w.length) (by simp [cert])⟩
theorem ParentHeader.copy {r : Reg q} {off : ℕ} {s t : Env} (p : ParentHeader s r off)
    (regs : ∀ k∈parentRegs,t.vars k=s.vars k) (mem : t.arrs "returnWords"=s.arrs "returnWords") : ParentHeader t r off :=
  ⟨p.pattern.copy mem,(regs _ (by decide)).trans p.width,(regs _ (by decide)).trans p.cells,(regs _ (by decide)).trans p.offset,
    (regs _ (by decide)).trans p.count,(regs _ (by decide)).trans p.total⟩
theorem prepare_masks_native {B off : ℕ} (r : Reg q) (w : Word q) (s : Env) (pattern : PatternAt s off r)
    (ptr : s.vars "patternPtr"=off) (lim : ParentLimits B off r) (qf : q < B) (nf : w.length < B)
    (txt : s.vars "textSize"=w.length) (letters : Window s "gapText" w.length (fun i => w[i.val].val))
    (space : ∀ bank,(w.length+1)*maskCount r+q*maskCount r+(positions r).length*(positions r).length+(positions r).length ≤ (s.arrs bank).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareMasks q) s t (maskTableTime q (positions r).length) ∧
      LayerInput t (natStep r) w (maskCount r) (finalMask r).val := by
  obtain ⟨v,header,view⟩ := parents_header_native r s pattern ptr lim qf
  have enough (bank) := (show (w.length+1)*maskCount r+q*maskCount r+(positions r).length*(positions r).length+(positions r).length ≤
    (v.arrs bank).length by rw [array_length header];exact space _)
  obtain ⟨u,table,parents⟩ := tab_parents_native r v view lim (by have := enough "maskMatrix";omega)
    (by have := enough "maskDigits";omega) (by have := enough "imageDigits";omega) (by have := enough "gapParents";omega)
  have first := header.seq table
  have ui := view.copy (preserve_vars table (regs := parentRegs) (banks := []) (by decide)) (table.frame_arr _ (by decide))
  obtain ⟨z,read,term⟩ := read_final_mask_native r u ui lim ((first.frame_var _ (by change "patternPtr"∉((startParents 0).seq tabParents).wvars;decide)).trans ptr)
    (by rw [array_length table];have := enough "terminalDigits";omega)
  have prep := first.seq read
  obtain ⟨t,install,len,pieces,zf,n⟩ := layer_slots_native r w z lim nf term ((read.frame_var _ (by decide)).trans ui.count)
    ((prep.frame_var _ (by change "textSize"∉(((startParents 0).seq tabParents).seq readFinalMask).wvars;decide)).trans txt)
  have rest := read.seq install
  have all := header.seq (table.seq rest)
  refine ⟨t,all.mono (by unfold maskTableTime maskCount;omega),len,pieces,zf,n,letters.copy (all.frame_arr _ (by change "gapText"∉(prepareMasks 0).warrs;decide)),?_,?_⟩
  · intro a i;rw [rest.frame_arr _ (by decide)];exact parents a i
  · intro name;rw [array_length all];have := space name;omega
theorem mask_layer_finite {w : Word q} {r : Reg q} {s : Env} (data : LayerInput s (natStep r) w (maskCount r) (finalMask r).val) :
    LayerInput s (totalStep (letterMask r)) w (maskCount r) (finalMask r).val :=
  ⟨data.width,data.pieces,data.terminal,data.length,data.text,fun a i => by
    have inside : i.val < 2^(positions r).length := i.isLt
    simpa only [totalStep,dif_pos inside,letterMask,natStep] using data.parent a i,data.capacity⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.BoundaryHistoryIndex
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native LayerGap.Native
variable {q : ℕ}
structure HistoryIndex (s : Env) (r : Reg q) (w : Word q) : Prop where
  count : s.vars "cmpM"=maskCount r
  priorities : Rows s "prRows" (PriorityRow (letterMask r) w) (w.length+1)
  states : Window s "suffixStates" (w.length+1) (fun i => (stateAt (letterMask r) w (finalMask r) i.val).val)
  stream : Window s "decValues" (decorate (letterMask r) w (finalMask r)).length (fun i => (decorate (letterMask r) w (finalMask r))[i.val].val)
  letters : Window s "cmpLetters" (w.length+1) (fun i => charCode w i.val)
theorem build_history_native {B : ℕ} (r : Reg q) (w : Word q) (s : Env) (data : LayerInput s (natStep r) w (maskCount r) (finalMask r).val)
    (lim : Limits B q w.length (maskCount r)) (rf : alphabetRange (maskCount r) < B) (nf : 2*w.length+2 < B) (alph : maskCount r+q < B)
    (space : ∀ bank,alphabetRange (maskCount r)+(2*w.length+2) ≤ (s.arrs bank).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildHistory s t (historyTime (maskCount r) w.length) ∧ HistoryIndex t r w := by
  let M := maskCount r
  have base := mask_layer_finite data
  have one : 1 < B := by omega
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "cmpM") (read_scalar data.pieces lim.width)
  let a := s.setVar "cmpM" M
  have m := read_scalar (show a.vars "pieces"=M by simpa [a,M] using data.pieces) lim.width
  have large : M*M+M+1 < B := rf
  have radix := evalB_bin (op := .add) (evalB_bin (op := .add) (evalB_bin (op := .mul) m m (show M*M < B by omega)) m (show M*M+M < B by omega))
    (evalB_lit (σ := a) one) large
  have store := Lax808846Proofs.Reasoning.Run.assign (x := "radix") radix
  let a' := a.setVar "radix" (alphabetRange M)
  have seed := count.seq store
  have av : LayerInput a' (totalStep (letterMask r)) w M (finalMask r).val := base.after seed (by decide)
  obtain ⟨v,priorities,rows⟩ := build_priorities_native (letterMask r) w a' av lim (show a'.vars "radix"=alphabetRange M by simp [a']) rf ((Nat.le_add_right ..).trans (space "hist"))
  have before := seed.seq priorities
  have vi := av.after priorities (by decide)
  obtain ⟨z,states,ends⟩ := build_states_native (letterMask r) w (finalMask r) v vi lim
    (by rw [array_length before];have := space "suffixStates";omega)
  have statePass := before.seq states
  have zi := vi.after states (by decide)
  obtain ⟨u,weaveRun,enc⟩ := weave_native (letterMask r) w (finalMask r) z zi lim nf alph ends
    (by rw [array_length statePass];have := space "decValues";omega)
  have n := (weaveRun.frame_var _ (by decide)).trans zi.length
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar n (by omega : w.length < B))
  let a'' := u.setVar "length" w.length
  have upto := statePass.seq (weaveRun.seq reset)
  have raw := data.text.copy (upto.frame_arr "gapText" (by decide))
  obtain ⟨t,chars,letters⟩ := chars_native w a'' (by simp [a'']) raw (by omega) lim.alphabet one
    (by rw [array_length upto];have := space "cmpLetters";omega)
  have endRun := reset.seq chars
  have tail := weaveRun.seq endRun
  have fromRows := states.seq tail
  have run := seed.seq (priorities.seq fromRows)
  refine ⟨t,run.mono (by change (2+8)+(_+(_+(_+(2+_)))) ≤ _;unfold historyTime maskCount;omega),?_,
    rows.copy (fromRows.frame_arr _ (by decide)),ends.copy (tail.frame_arr _ (by decide)),enc.copy (endRun.frame_arr _ (by decide)),letters⟩
  exact ((priorities.seq fromRows).frame_var _ (by decide)).trans (show a'.vars "cmpM"=M by simp [a',a])
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.DecoratedIndexBuild
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
def historyBanks := ["prRows","suffixStates","decValues","cmpLetters"]
theorem HistoryIndex.copy {r : Reg q} {w : Word q} {s t : Env} (h : HistoryIndex s r w) (count : t.vars "cmpM"=s.vars "cmpM")
    (banks : ∀ k∈historyBanks,t.arrs k=s.arrs k) : HistoryIndex t r w :=
  ⟨count.trans h.count,h.priorities.copy (banks _ (by decide)),h.states.copy (banks _ (by decide)),
    h.stream.copy (banks _ (by decide)),h.letters.copy (banks _ (by decide))⟩
theorem text_slots_native {B : ℕ} (r : Reg q) (w : Word q) (s : Env) (len : s.vars "gpN"=w.length) (h : HistoryIndex s r w)
    (lim : IndexLimits B (maskCount r+q) (coloured r w).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command (textSlots q)) s t 13 ∧ t.vars "length"=(coloured r w).length ∧
      t.vars "alphabetPlusOne"=(maskCount r+q)+1 := by
  let a := coloured r w
  have size : a.length=2*w.length+1 := decorate_length .. 
  have nf := lim.words
  have key := lim.keys
  change 2*(a.length+1)+1 < B at nf
  change maskCount r+q+a.length+1 < B at key
  have two : 2 < B := by omega
  have twice := evalB_bin (op := .mul) (evalB_lit (σ := s) two) (read_scalar len (by omega : w.length < B)) (show 2*w.length < B by omega)
  have decor := (evalB_bin (op := .add) twice (evalB_lit (show 1 < B by omega)) (show 2*w.length+1 < B by omega)).trans (congrArg some size.symm)
  have alphabet := evalB_bin (op := .add) (read_scalar h.count (by omega)) (evalB_lit (show q < B by omega)) (show maskCount r+q < B by omega)
  have alph := evalB_bin (op := .add) alphabet (evalB_lit (show 1 < B by omega)) (show maskCount r+q+1 < B by omega)
  let cert : List ScalarAssignments.Certificate := [
    ("length",.add (.mul (.lit 2) (.var "gpN")) (.lit 1),a.length),
    ("alphabetPlusOne",.add (.add (.var "cmpM") (.lit q)) (.lit 1),(maskCount r+q)+1)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact decor
    · exact alph
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent (textSlots 0)=true;decide)
    (by change ((textSlots 0).map Prod.fst).Nodup;decide) verified
  exact ⟨t,run.mono (by change ScalarAssignments.cost (textSlots 0) ≤ 13;decide),results ("length",.add (.mul (.lit 2) (.var "gpN")) (.lit 1),a.length) (by simp [cert]),
    results ("alphabetPlusOne",.add (.add (.var "cmpM") (.lit q)) (.lit 1),(maskCount r+q)+1) (by simp [cert])⟩
theorem decorated_index_native {B : ℕ} (r : Reg q) (w : Word q) (s : Env) (len : s.vars "gpN"=w.length) (h : HistoryIndex s r w)
    (lim : IndexLimits B (maskCount r+q) (coloured r w).length) (room : ∀ k,indexSpace (maskCount r+q) (coloured r w).length ≤ (s.arrs k).length) :
    let a := coloured r w
    ∃ t,Lax808846Proofs.Reasoning.Run B (decoratedIndex q) s t (decoratedTime q (maskCount r) w.length) ∧ SuffixTables t a nativeNames ∧
      QuerySpace B a.length t ∧ Window t "logs" (logCapacity a.length) (fun i => i.val.log2) := by
  intro a
  have size : a.length=2*w.length+1 := decorate_length .. 
  obtain ⟨v,inputs,l,al⟩ := text_slots_native r w s len h lim
  have nf := lim.words
  have key := lim.keys
  have alpha : maskCount r+q < B := by omega
  have arr : v.arrs "decValues"=s.arrs "decValues" := inputs.frame_arr _ (by change "decValues"∉([] : List String);decide)
  have original := h.stream.copy arr
  obtain ⟨z,move,chars⟩ := copy_range (B := B) (dstName := "letters") (by decide) original
    (fun i => (a[i.val]).isLt.trans alpha) l (show (coloured r w).length < B by omega) (by
      change (coloured r w).length ≤ (v.arrs "letters").length
      rw [array_length inputs];have large := room "letters";unfold indexSpace at large;omega)
  have prep := inputs.seq move
  obtain ⟨t,go,idx,qs,logs⟩ := prepare_index_native a z chars ((move.frame_var _ (by decide)).trans l)
    ((move.frame_var _ (by decide)).trans al) lim (fun k => by rw [array_length prep];exact room _)
  refine ⟨t,(inputs.seq (move.seq go)).mono ?_,idx,qs,logs⟩
  change 13+(12*a.length+6+indexCost (maskCount r+q) a.length) ≤ _
  rw [size];unfold decoratedTime;omega
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.BoxIndexBuild
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
structure QueryHeader (s : Env) (r : Reg q) (w : Word q) : Prop where
  size : s.vars "primarySize"=(coloured r w).length+1
  last : s.vars "primaryLast"=(coloured r w).length
  rounds : s.vars "searchRounds"=queryRounds w.length
  text : s.vars "textSize"=w.length
theorem box_slots_native {B : ℕ} (C D : Reg q) (w : Word q) (s : Env) (len : s.vars "gpN"=w.length)
    (qs : QuerySpace B (coloured D w).length s) (bud : BoxLimits B C D w (queryRounds w.length)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (ScalarAssignments.command boxSlots) s t 40 ∧ QueryHeader t D w ∧
      Wavelet.Native.Header t (queryHeight w.length) (gapPoints C D w).length := by
  let a := coloured D w
  let H := queryHeight w.length
  have size : a.length=2*w.length+1 := decorate_length ..
  have wide := bud.stride
  have rounds := bud.rounds
  change a.length+1+2^(H+1) < B at wide
  have pf := Nat.two_pow_pos (H+1)
  have hf : H+1 < B := rounds
  have strideVal := read_scalar qs.stride (by change a.length+1 < B;omega)
  have textVal := read_scalar len (show w.length < B by omega)
  have idx := evalB_bin (op := .add) textVal (evalB_lit (show 1 < B by omega)) (show w.length+1 < B by omega)
  have al : w.length+1 < a.length+1 := by omega
  have logVal := evalB_get idx (qs.logs.get ⟨w.length+1,al⟩) (show (w.length+1).log2 < B by change (w.length+1).log2+1+1 < B at hf;omega)
  have heightVal := evalB_bin (op := .add) logVal (evalB_lit (show 1 < B by omega)) (show H < B by omega)
  have roundVal := evalB_bin (op := .add) logVal (evalB_lit (show 2 < B by omega)) (show (w.length+1).log2+2 < B from hf)
  have widthVal := evalB_bin (op := .add) strideVal (evalB_lit (show 1 < B by omega)) (show a.length+2 < B by omega)
  let cert : List ScalarAssignments.Certificate := [
    ("wvHeight",.add levelExpr (.lit 1),H),
    ("wvWidth",.add (.var "stride") (.lit 1),a.length+2),
    ("wvLen",.var "stride",a.length+1),
    ("searchRounds",.add levelExpr (.lit 2),H+1),
    ("primaryLast",.var "length",a.length),
    ("primarySize",.var "stride",a.length+1),
    ("textSize",.var "gpN",w.length)]
  have verified : ScalarAssignments.Verified (B := B) s cert := by
    intro p hp
    simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact heightVal
    · exact widthVal
    · exact strideVal
    · exact roundVal
    · exact read_scalar qs.length (show a.length < B by omega)
    · exact strideVal
    · exact textVal
  obtain ⟨t,run,results⟩ := ScalarAssignments.batch_native s cert (by change ScalarAssignments.independent boxSlots=true;decide)
    (by change (boxSlots.map Prod.fst).Nodup;decide) verified
  have plen : (gapPoints C D w).length=a.length+1 := pointRow_length ..
  refine ⟨t,run.mono (by change ScalarAssignments.cost boxSlots ≤ 40;decide),⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact results ("primarySize",.var "stride",a.length+1) (by simp [cert])
  · exact results ("primaryLast",.var "length",a.length) (by simp [cert])
  · exact results ("searchRounds",.add levelExpr (.lit 2),H+1) (by simp [cert])
  · exact results ("textSize",.var "gpN",w.length) (by simp [cert])
  · exact results ("wvHeight",.add levelExpr (.lit 1),H) (by simp [cert])
  · rw [plen];exact results ("wvWidth",.add (.var "stride") (.lit 1),a.length+2) (by simp [cert])
  · rw [plen];exact results ("wvLen",.var "stride",a.length+1) (by simp [cert])
theorem set_box_native {B : ℕ} (C D : Reg q) (w : Word q) (s : Env) (len : s.vars "gpN"=w.length)
    (qs : QuerySpace B (coloured D w).length s) (bud : BoxLimits B C D w (queryRounds w.length)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B setBox s t 46 ∧ QueryHeader t D w ∧ Wavelet.Native.Header t (queryHeight w.length) (gapPoints C D w).length ∧
      t.vars "initialStride"=2^(queryRounds w.length) ∧ t.vars "length"=(coloured D w).length+1 := by
  obtain ⟨u,slots,h,head⟩ := box_slots_native C D w s len qs bud
  have wide := bud.stride
  have power := evalB_bin (op := .shiftl) (evalB_lit (σ := u) (show 1 < B by have := qs.fits;omega)) (read_scalar h.rounds bud.rounds)
    (show 1*2^(queryRounds w.length) < B by rw [one_mul];omega)
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "initialStride") (power.trans (congrArg some (one_mul _)))
  have length := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar ((set.frame_var _ (by decide)).trans h.size) qs.fits)
  have both := set.seq length
  refine ⟨_,slots.seq both,⟨(both.frame_var _ (by decide)).trans h.size,(both.frame_var _ (by decide)).trans h.last,
    (both.frame_var _ (by decide)).trans h.rounds,(both.frame_var _ (by decide)).trans h.text⟩,⟨(both.frame_var _ (by decide)).trans head.height,
    (both.frame_var _ (by decide)).trans head.width,(both.frame_var _ (by decide)).trans head.length⟩,by simp,by simp⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.LongJobDecision
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem conditional_square_native {B cap : ℕ} (j : BranchJob q) (w : Word q) (s : Env)
    (ctx : MatchContext cap 1 j.first j.copy j.last w s) (lim : MatchLimits B cap 1 j.first j.copy j.last w.length)
    (power : RecordBuffer s (records (suffixPowerIndex w))) (rf : recordLimit w.length < B)
    (flag : s.vars "jobSquare"=j.adjacent.toNat) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B maybeSquare s t (adjacentTime j.first j.copy j.last w.length+6) ∧
       t.vars "decision"=(j.adjacent && adjacentBit j.first j.copy j.last w).toNat := by
  have test := evalB_condEq (read_scalar flag (bool_word _ one)) (evalB_lit (σ := s) one)
  cases b : j.adjacent
  · rw [b] at test
    have skip := Lax808846Proofs.Reasoning.Run.assign (x := "decision") (evalB_lit (σ := s) (show 0 < B by omega))
    have cond : (Cond.eq (.var "jobSquare") (.lit 1)).evalB B s=some false := test
    have no := Lax808846Proofs.Reasoning.Run.ite_false (c := adjacentCode) cond skip
    exact ⟨_,no.mono (by change 4+2 ≤ _;omega),by simp⟩
  · rw [b] at test
    obtain ⟨t,work,bit⟩ := adjacent_native j.first j.copy j.last w s ctx lim power rf
    have cond : (Cond.eq (.var "jobSquare") (.lit 1)).evalB B s=some true := test
    have yes := Lax808846Proofs.Reasoning.Run.ite_true (d := noSquare) cond work
    exact ⟨t,yes.mono (by change 4+_ ≤ _;omega),by simpa using bit⟩
theorem job_decision_native {B cap : ℕ} (j : BranchJob q) (w : Word q) (s : Env) (back : Bool) (dir : j.backwards=back)
    (valid : back=true → j.adjacent=false) (data : ScanData s cap (queryRounds w.length) j.first j.copy j.middle j.last w (orientedText back w))
    (lim : ScanLimits B cap (queryRounds w.length) j.first j.copy j.middle j.last (orientedText back w))
    (power : RecordBuffer s (records (suffixPowerIndex w))) (rf : recordLimit w.length < B) (flag : s.vars "jobSquare"=j.adjacent.toNat) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (jobDecision back) s t (jobDecisionTime j w.length) ∧ t.vars "jobHit"=(j.check w).toNat := by
  obtain ⟨u,scan,found⟩ := oriented_scan_native back j.first j.copy j.middle j.last w s data lim
  have one : 1 < B := by have h := lim.probe.width;change 2*(orientedText back w).length+3 < B at h;omega
  have rest : ∃ t,Lax808846Proofs.Reasoning.Run B (if back then noSquare else maybeSquare) u t (adjacentTime j.first j.copy j.last w.length+6) ∧
      t.vars "decision"=(j.adjacent && adjacentBit j.first j.copy j.last w).toNat := by
    cases back
    · have cu := data.front.frame scan (by decide)
      have po := power.frame (scan.frame_var _ (by decide)) (preserve_arrays scan (regs := []) (banks := recordBanks) (by decide))
      exact conditional_square_native j w u cu lim.front po rf ((scan.frame_var _ (by decide)).trans flag) one
    · have skip := Lax808846Proofs.Reasoning.Run.assign (x := "decision") (evalB_lit (σ := u) (show 0 < B by omega))
      exact ⟨_,skip.mono (by change 2 ≤ _;omega),by simp [valid rfl]⟩
  obtain ⟨v,square,hit⟩ := rest
  have ori := (square.frame_var "orientationHit" (by cases back <;> decide)).trans found
  have both := evalB_bin (op := .or) (read_scalar hit (bool_word _ one)) (read_scalar ori (bool_word _ one))
    (by rw [or_word];exact bool_word _ one)
  rw [or_word] at both
  have write := Lax808846Proofs.Reasoning.Run.assign (x := "jobHit") both
  exact ⟨_,(scan.seq (square.seq write)).mono (by unfold jobDecisionTime;change _+(_+6+4) ≤ _;omega),by simp [BranchJob.check,dir]⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RectangleIndexMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem log2_mono {x y : ℕ} (le : x ≤ y) : x.log2 ≤ y.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) le
theorem keep_gap {B K m f : ℕ} {s t : Env} {c : Com} {δ : Fin q → ℕ → ℕ} {w : Word q}
    (h : LayerGap.Native.GapIndex s δ w m f) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (safe : preserves c [] ["gapWeights","gapStart"]=true) : LayerGap.Native.GapIndex t δ w m f :=
  ⟨fun x xf u => by rw [preserve_arrays run safe _ (by decide)];exact h.widths x xf u,
    fun x xf u => by rw [preserve_arrays run safe _ (by decide)];exact h.starts x xf u⟩
theorem wave_header_after {B K H n : ℕ} {s t : Env} {c : Com} (h : Wavelet.Native.Header s H n)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c tableRegs []=true) : Wavelet.Native.Header t H n :=
  ⟨(preserve_vars run safe _ (by decide)).trans h.height,(preserve_vars run safe _ (by decide)).trans h.width,(preserve_vars run safe _ (by decide)).trans h.length⟩
def headerRegs := ["primarySize","primaryLast","searchRounds","textSize"]
theorem QueryHeader.frame {B K : ℕ} {s t : Env} {c : Com} {r : Reg q} {w : Word q} (h : QueryHeader s r w)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c headerRegs []=true) : QueryHeader t r w :=
  ⟨(preserve_vars run safe _ (by decide)).trans h.size,(preserve_vars run safe _ (by decide)).trans h.last,
    (preserve_vars run safe _ (by decide)).trans h.rounds,(preserve_vars run safe _ (by decide)).trans h.text⟩
theorem build_rectangles_native {B : ℕ} (C D : Reg q) (w : Word q) (s : Env) (len : s.vars "gpN"=w.length)
    (qs : QuerySpace B (coloured D w).length s) (bud : BoxLimits B C D w (queryRounds w.length))
    (cut : LayerGap.Native.GapIndex s (natStep C) w (maskCount C) (finalMask C).val) (width : s.vars "gapM"=maskCount C)
    (seed : s.vars "gapSeed"=(finalMask C).val) (order : Window s "starts" ((coloured D w).length+1) (fun i => startAt (coloured D w) i.val))
    (room : ∀ bank,(queryHeight w.length+1)*((gapPoints C D w).length+1) ≤ (s.arrs bank).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B buildRectangles s t (rectangleIndexTime w.length) ∧ RectangleTables t C D w ∧ QueryHeader t D w ∧
      t.vars "initialStride"=2^(queryRounds w.length) := by
  let H := queryHeight w.length
  let a := coloured D w
  let pts := gapPoints C D w
  have size : a.length=2*w.length+1 := decorate_length ..
  have N : pts.length=a.length+1 := pointRow_length ..
  obtain ⟨u,init,header,wh,pow,n⟩ := set_box_native C D w s len qs bud
  have small (k : String) : pts.length+1 ≤ (s.arrs k).length := by have bound := room k;change (H+1)*(pts.length+1) ≤ _ at bound;rw [Nat.succ_mul] at bound;omega
  have uc := keep_gap cut init (by decide)
  obtain ⟨v,points,vs⟩ := create_points_native "starts" (by decide) (natStep C) w a size u uc (order.copy (init.frame_arr _ (by decide))) n
    ((init.frame_var _ (by decide)).trans width) ((init.frame_var _ (by decide)).trans seed) header.text (finalMask C).isLt
    (fun z v _ => nat_step_small C z v) qs.fits bud.gap (by rw [array_length init,←N];exact (Nat.le_succ _).trans (small _))
  have prep := init.seq points
  have vh := wave_header_after wh points (by decide)
  have lower := log2_mono (show w.length+1 ≤ a.length by omega)
  have powers (j : ℕ) (jf : j < H) : (v.arrs "powers")[j]?=some (2^j) := by
    rw [prep.frame_arr _ (by decide)]
    exact qs.powers.get ⟨j,by change j < (w.length+1).log2+1 at jf;change j < a.length.log2+1;omega⟩
  have sp : Wavelet.Native.BuildSpace v H pts.length := ⟨by rw [array_length prep];exact room _,
    by rw [array_length prep];exact small _,by rw [array_length prep];exact (Nat.le_succ _).trans (small _),
    by rw [array_length prep];exact (Nat.le_succ _).trans (small _)⟩
  obtain ⟨t,wavelet,tables⟩ := Wavelet.Native.build_wavelet_native pts v vh (gap_points_fit C D w) bud.levels bud.power bud.capacity powers vs sp
  have finish := points.seq wavelet
  have all := init.seq finish
  refine ⟨t,all.mono ?_,⟨keep_gap cut all (by decide),tables,wave_header_after vh wavelet (by decide)⟩,
    header.frame finish (by decide),(finish.frame_var _ (by decide)).trans pow⟩
  change 46+(42*(a.length+1)+6+((130*(pts.length+1)+68)*H+6)) ≤ _
  rw [N,size];dsimp only [rectangleIndexTime,H];apply le_of_eq;ring
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.QueryIndexAssembly
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM
variable {q : ℕ}
theorem smaller_window {m n : ℕ} {s : Env} {bank : String} (f : ℕ → ℕ) (h : Window s bank m (fun i => f i.val)) (le : n ≤ m) :
    Window s bank n (fun i => f i.val) := ⟨le.trans h.size,fun i => h.get ⟨i.val,i.isLt.trans_le le⟩⟩
def portRegs := ["widthX","widthY","widthZ"]
def allPortBanks := portBanks xPort++portBanks yPort++portBanks zPort
theorem move_triple {A E D : Reg q} {w : Word q} {s t : Env} (h : TripleIndex s A E D w)
    (regs : ∀ k∈portRegs,t.vars k=s.vars k) (banks : ∀ k∈allPortBanks,t.arrs k=s.arrs k) : TripleIndex t A E D w :=
  ⟨h.first.copy (regs _ (by decide)) (fun k hk => banks _ (by simp [allPortBanks,hk])),
    h.middle.copy (regs _ (by decide)) (fun k hk => banks _ (by simp [allPortBanks,hk])),
    h.last.copy (regs _ (by decide)) (fun k hk => banks _ (by simp [allPortBanks,hk]))⟩
def mirrorSources := [mirrorNames.ranks,mirrorNames.starts,mirrorNames.heights,mirrorNames.minimumRanks]
theorem complete_index_native {B cap : ℕ} (A E C D : Reg q) (w : Word q) (s : Env)
    (ports : TripleIndex s A E D w) (original : SuffixTables s w mirrorNames) (history : HistoryIndex s D w)
    (cut : LayerGap.Native.GapIndex s (natStep C) w (maskCount C) (finalMask C).val)
    (text : s.vars "gpN"=w.length) (width : s.vars "gapM"=maskCount C) (seed : s.vars "gapSeed"=(finalMask C).val)
    (lim : IndexLimits B (maskCount D+q) (coloured D w).length) (bud : BoxLimits B C D w (queryRounds w.length))
    (matrixSpace : (positions D).length*(positions D).length+(positions D).length ≤ cap)
    (sufSpace : indexSpace (maskCount D+q) (coloured D w).length ≤ cap)
    (pointsSpace : (queryHeight w.length+1)*((gapPoints C D w).length+1) ≤ cap) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (completeIndex q) s t (decoratedTime q (maskCount D) w.length+rectangleIndexTime w.length+4) ∧
      MatchContext cap 1 A E D w t ∧ QueryIndex t C D w (queryRounds w.length) := by
  let a := coloured D w
  have size : a.length=2*w.length+1 := decorate_length ..
  obtain ⟨v,dec,idx,qs,logs⟩ := decorated_index_native D w s text history lim (fun k => sufSpace.trans (room k))
  have vc := keep_gap cut dec (by change preserves (decoratedIndex 0) [] ["gapWeights","gapStart"]=true;decide)
  have text' := (dec.frame_var "gpN" (by change "gpN"∉(decoratedIndex 0).wvars;decide)).trans text
  have width' := (dec.frame_var "gapM" (by change "gapM"∉(decoratedIndex 0).wvars;decide)).trans width
  have seed' := (dec.frame_var "gapSeed" (by change "gapSeed"∉(decoratedIndex 0).wvars;decide)).trans seed
  obtain ⟨z,rectangle,data,head,stride⟩ := build_rectangles_native C D w v text' qs bud vc width' seed' idx.order
    (fun k => by rw [array_length dec];exact pointsSpace.trans (room k))
  have wide := lim.words
  have c := Lax808846Proofs.Reasoning.Run.assign (x := "count") (evalB_lit (σ := z) (show 2 < B by omega))
  have o := Lax808846Proofs.Reasoning.Run.assign (x := "origin") (evalB_lit (σ := z.setVar "count" 2) (show 0 < B by omega))
  have finish := c.seq o
  have last := rectangle.seq finish
  have all := dec.seq last
  let t := (z.setVar "count" 2).setVar "origin" 0
  have protect : preserves (completeIndex q) portRegs allPortBanks=true := by change preserves (completeIndex 0) portRegs allPortBanks=true;decide
  have ti : TripleIndex t A E D w := move_triple ports (preserve_vars all protect) (preserve_arrays all protect)
  have th := head.frame finish (by decide)
  have td := data.frame finish (by decide)
  have le : w.length.log2 ≤ a.length.log2 := log2_mono (by omega)
  have logs' : Window t "logs" (logCapacity w.length) (fun i => i.val.log2) := smaller_window Nat.log2 (logs.copy (last.frame_arr _ (by decide)))
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right le 1))
  have pow' : Window t "powers" (w.length.log2+1) (fun i => 2^i.val) := smaller_window (fun k => 2^k)
    (qs.powers.copy (last.frame_arr _ (by decide))) (Nat.add_le_add_right le 1)
  have storage (k : String) : cap ≤ (t.arrs k).length := by change cap ≤ ((_ : Env).arrs k).length;rw [array_length all];exact room _
  have protectedBanks := preserve_arrays all (regs := []) (banks := mirrorSources)
    (by change preserves (completeIndex 0) [] mirrorSources=true;decide)
  have suffixes : SuffixTables t w mirrorNames := ⟨original.rank.copy (protectedBanks _ (by decide)),
    original.order.copy (protectedBanks _ (by decide)),original.heightMin.copy (protectedBanks _ (by decide)),
    original.rankMin.copy (protectedBanks _ (by decide))⟩
  have hist := history.copy (all.frame_var _ (by change "cmpM"∉(completeIndex 0).wvars;decide))
    (preserve_arrays all (regs := []) (banks := historyBanks) (by change preserves (completeIndex 0) [] historyBanks=true;decide))
  have probe : ProbeData t D w := ⟨⟨ti.last,th.text,logs',fun k => matrixSpace.trans (storage k)⟩,
    hist.count,suffixes,pow',hist.priorities,hist.states,hist.letters⟩
  refine ⟨t,all.mono (by change _+(_+(2+2)) ≤ _;omega),⟨ti,th.text,by simp [t],by simp [t],logs',storage⟩,
    probe,td,th.size,th.last,idx.order.copy (last.frame_arr _ (by decide)),(last.frame_var _ (by decide)).trans width',th.rounds,
    (finish.frame_var _ (by decide)).trans stride⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.RegularGapPreparation
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Functional BoundaryHistory BoundaryHistory.Native LayerGap.Native
variable {q : ℕ}
theorem select_pattern_native {B off cap : ℕ} (offset : String) (r : Reg q) (w : Word q) (s : Env) (pattern : PatternAt s off r)
    (atOff : s.vars offset=off) (lim : ParentLimits B off r) (layer : Limits B q w.length (maskCount r))
    (text : s.vars "textSize"=w.length) (raw : Window s "gapText" w.length (fun i => w[i.val].val))
    (small : maskSpace q w.length (positions r).length ≤ cap) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (selectPattern offset q) s t (2+maskTableTime q (positions r).length) ∧
      LayerInput t (natStep r) w (maskCount r) (finalMask r).val := by
  have cap' := lim.packed
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "patternPtr") (read_scalar atOff (show off < B by omega))
  let a := s.setVar "patternPtr" off
  obtain ⟨t,init,data⟩ := prepare_masks_native r w a (pattern.copy rfl) (by simp [a]) lim layer.alphabet (by have := layer.text;omega)
    (by simpa [a] using text) (raw.setVar ..) (fun k => small.trans (room k))
  exact ⟨t,set.seq init,data⟩
theorem prepare_gap_native {B cap off : ℕ} (r : Reg q) (w : Word q) (s : Env) (pattern : PatternAt s off r)
    (atOff : s.vars "offsetC"=off) (lim : ParentLimits B off r) (layer : Limits B q w.length (maskCount r))
    (text : s.vars "textSize"=w.length) (raw : Window s "gapText" w.length (fun i => w[i.val].val))
    (small : maskSpace q w.length (positions r).length ≤ cap) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareGap q) s t (prepareGapTime q (positions r).length w.length) ∧
      GapIndex t (natStep r) w (maskCount r) (finalMask r).val ∧ t.vars "gapM"=maskCount r ∧ t.vars "gapSeed"=(finalMask r).val := by
  obtain ⟨v,prepare,info⟩ := select_pattern_native "offsetC" r w s pattern atOff lim layer text raw small room
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "gapM") (read_scalar info.pieces layer.width)
  have seed := Lax808846Proofs.Reasoning.Run.assign (x := "gapSeed") (read_scalar ((count.frame_var _ (by decide)).trans info.terminal)
    ((finalMask r).isLt.trans layer.width))
  have save := count.seq seed
  obtain ⟨z,work,table⟩ := build_gap_native (natStep r) w _ (info.after save (by decide)) layer (finalMask r).isLt (fun a v _ => nat_step_small r a v)
  exact ⟨z,(prepare.seq (save.seq work)).mono (by change (2+_)+(4+_) ≤ _;unfold prepareGapTime maskCount;omega),table,
    (work.frame_var _ (by decide)).trans (by simp), (work.frame_var _ (by decide)).trans (by simp)⟩
theorem prepare_history_native {B cap off : ℕ} (r : Reg q) (w : Word q) (s : Env) (pattern : PatternAt s off r)
    (atOff : s.vars "offsetD"=off) (lim : ParentLimits B off r) (layer : Limits B q w.length (maskCount r))
    (text : s.vars "textSize"=w.length) (raw : Window s "gapText" w.length (fun i => w[i.val].val))
    (small : maskSpace q w.length (positions r).length ≤ cap) (rf : alphabetRange (maskCount r) < B) (nf : 2*w.length+2 < B)
    (alph : maskCount r+q < B) (histFit : alphabetRange (maskCount r)+(2*w.length+2) ≤ cap) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareHistory q) s t (prepareHistoryTime q (positions r).length w.length) ∧ HistoryIndex t r w ∧
      t.vars "gpN"=w.length := by
  obtain ⟨v,prep,data⟩ := select_pattern_native "offsetD" r w s pattern atOff lim layer text raw small room
  obtain ⟨t,go,idx⟩ := build_history_native r w v data layer rf nf alph (fun k => by rw [array_length prep];exact histFit.trans (room k))
  exact ⟨t,prep.seq go,idx,(go.frame_var _ (by decide)).trans data.length⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.PatternQueryPreparation
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask BoundaryHistory BoundaryHistory.Native Repetition.IndexRAM LayerGap.Native
variable {q : ℕ}
theorem prepare_query_native {B cap oc od : ℕ} (A E C D : Reg q) (w : Word q) (s : Env)
    (ports : TripleIndex s A E D w) (original : SuffixTables s w mirrorNames)
    (cpat : PatternAt s oc C) (dpat : PatternAt s od D) (cp : s.vars "offsetC"=oc) (dp : s.vars "offsetD"=od)
    (text : s.vars "textSize"=w.length) (raw : Window s "gapText" w.length (fun i => w[i.val].val))
    (cl : GapGeometry B cap oc C w.length) (dl : GapGeometry B cap od D w.length) (geo : RectangleGeometry B cap C D w)
    (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareQuery q) s t (prepareQueryTime C D w.length) ∧
      MatchContext cap 1 A E D w t ∧ QueryIndex t C D w (queryRounds w.length) := by
  obtain ⟨v,gap,gindex,width,seed⟩ := prepare_gap_native C w s cpat cp cl.parent cl.layer text raw cl.storage room
  have vp := dpat.copy (gap.frame_arr _ (by change "returnWords"∉(prepareGap 0).warrs;decide))
  have vo := (gap.frame_var _ (by change "offsetD"∉(prepareGap 0).wvars;decide)).trans dp
  have vt := (gap.frame_var _ (by change "textSize"∉(prepareGap 0).wvars;decide)).trans text
  have vw := raw.copy (gap.frame_arr _ (by change "gapText"∉(prepareGap 0).warrs;decide))
  obtain ⟨z,hist,history,sz⟩ := prepare_history_native D w v vp vo dl.parent dl.layer vt vw dl.storage geo.radix geo.text geo.alphabet
    geo.history (fun k => by rw [array_length gap];exact room k)
  have before := gap.seq hist
  have g := keep_gap gindex hist (by change preserves (prepareHistory 0) [] ["gapWeights","gapStart"]=true;decide)
  have gw := (hist.frame_var _ (by change "gapM"∉(prepareHistory 0).wvars;decide)).trans width
  have gs := (hist.frame_var _ (by change "gapSeed"∉(prepareHistory 0).wvars;decide)).trans seed
  have safe : preserves (.seq (prepareGap q) (prepareHistory q)) portRegs allPortBanks=true := by
    change preserves (.seq (prepareGap 0) (prepareHistory 0)) portRegs allPortBanks=true;decide
  have p := move_triple ports (preserve_vars before safe) (preserve_arrays before safe)
  have mirrors := table_frame original before (by change preserves (.seq (prepareGap 0) (prepareHistory 0)) [] (suffixBanks mirrorNames)=true;decide)
  obtain ⟨t,finish,f,i⟩ := complete_index_native A E C D w z p mirrors history g sz gw gs geo.index geo.box geo.matrix geo.suffix geo.points
    (fun k => by rw [array_length before];exact room k)
  exact ⟨t,(gap.seq (hist.seq finish)).mono (by unfold prepareQueryTime;omega),f,i⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.LongJobMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Automata.ResidualMask Functional Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem mirror_job_native {B : ℕ} (w : Word q) (s : Env) (raw : Window s "gapText" w.length (fun i => w[i.val].val))
    (n : s.vars "length"=w.length) (lim : IndexLimits B q w.length) (room : ∀ k,indexSpace q w.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (mirrorForJob q) s t (12*w.length+10+indexCost q w.length) ∧ SuffixTables t w mirrorNames ∧
      t.vars "textSize"=w.length ∧ Window t "logs" (logCapacity w.length) (fun i => i.val.log2) := by
  obtain ⟨v,r,index,space,logs⟩ := mirror_text_native w s raw n lim room
  have nf := space.fits
  have store := Lax808846Proofs.Reasoning.Run.assign (x := "textSize") (read_scalar space.length (show w.length < B by omega))
  exact ⟨_,(r.seq store).mono (by change _+2 ≤ _;omega),table_frame index store (by decide),by simp,logs.copy rfl⟩
theorem long_setup_native {B cap base : ℕ} (j : BranchJob q) (w : Word q) (back : Bool) (s : Env)
    (src : TextSource s w) (atJob : JobAt s base j) (regs : PacketRegs s base j)
    (lim : LongJobLimits B cap base j (orientedText back w)) (room : ∀ k,cap ≤ (s.arrs k).length) :
    let v := orientedText back w
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareLongJob q back) s t (longSetupTime j w.length) ∧
       MatchContext cap 1 j.first j.copy j.last v t ∧ QueryIndex t j.middle j.last v (queryRounds w.length) := by
  intro v
  have n : v.length=w.length := oriented_length ..
  have sf := lim.textIndex.words
  have af := lim.textIndex.keys
  change 2*(v.length+1)+1 < B at sf
  change q+v.length+1 < B at af
  have r : indexSpace q v.length ≤ cap := lim.textRoom
  have fit (k : String) : w.length ≤ (s.arrs k).length := by
    have x := room k
    unfold indexSpace at r
    omega
  obtain ⟨v₁,orient,len,sz,letters,gapText⟩ := orient_text_native (B := B) back w s src (by omega) (by omega) fit
  obtain ⟨u,mirror,original,realSize,logs⟩ := mirror_job_native v v₁ gapText len lim.textIndex (fun k => by rw [array_length orient];exact lim.textRoom.trans (room _))
  have pre := orient.seq mirror
  have ud : InstallationData u v cap := ⟨realSize,
    letters.copy (mirror.frame_arr _ (by change "letters"∉(mirrorForJob 0).warrs;decide)),logs,fun k => by rw [array_length pre];exact room _⟩
  have raw := atJob.copyTo (pre.frame_arr _ (by change "returnWords"∉(Com.seq (orientText back) (mirrorForJob 0)).warrs;cases back <;> decide))
  have ptr := (pre.frame_var _ (by change "patternPtr"∉(Com.seq (orientText back) (mirrorForJob 0)).wvars;cases back <;> decide)).trans regs.first
  obtain ⟨z,install,ports,_⟩ := install_job_native j v u ud raw ptr lim.install (by omega) lim.packed
  have before := pre.seq install
  have gi := atJob.copyTo (before.frame_arr _ (by change "returnWords"∉(Com.seq (.seq (orientText back) (mirrorForJob 0)) (installJob 0)).warrs;cases back <;> decide))
  have offC := (before.frame_var _ (by change "offsetC"∉(Com.seq (.seq (orientText back) (mirrorForJob 0)) (installJob 0)).wvars;cases back <;> decide)).trans regs.middle
  have offD := (before.frame_var _ (by change "offsetD"∉(Com.seq (.seq (orientText back) (mirrorForJob 0)) (installJob 0)).wvars;cases back <;> decide)).trans regs.last
  have other := mirror.seq install
  have zw := gapText.copy (other.frame_arr _ (by change "gapText"∉(Com.seq (mirrorForJob 0) (installJob 0)).warrs;decide))
  have zn := (install.frame_var _ (by change "textSize"∉(installJob 0).wvars;decide)).trans realSize
  have suffix := table_frame original install (by change preserves (installJob 0) [] (suffixBanks mirrorNames)=true;decide)
  obtain ⟨t,finish,f,index⟩ := prepare_query_native j.first j.copy j.middle j.last v z ports suffix gi.middle gi.last offC offD zn zw
    lim.gap lim.history lim.rectangles (fun k => by rw [array_length before];exact room _)
  exact ⟨t,(orient.seq (mirror.seq (install.seq finish))).mono (by unfold longSetupTime;rw [n];omega),f,by simpa only [n] using index⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem run_long_job_native {B cap base : ℕ} (j : BranchJob q) (w : Word q) (back : Bool) (s : Env)
    (data : BaseText s w) (atJob : JobAt s base j) (regs : PacketRegs s base j)
    (dir : j.backwards=back) (valid : back=true → j.adjacent=false)
    (lim : LongJobLimits B cap base j (orientedText back w)) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (runLongJob q back) s t (longJobTime j w.length) ∧ t.vars "jobHit"=(j.check w).toNat := by
  obtain ⟨v,setup,ctx,idx⟩ := long_setup_native j w back s data.source atJob regs lim room
  have stable := data.frame setup (by change preserves (prepareLongJob 0 back) baseRegisters baseArrays=true;cases back <;> decide)
  have flag := (setup.frame_var _ (by change "jobSquare"∉(prepareLongJob 0 back).wvars;cases back <;> decide)).trans regs.square
  have n := oriented_length back w
  have scan := lim.scan
  rw [n] at scan
  obtain ⟨t,go,correct⟩ := job_decision_native j w v back dir valid ⟨ctx,idx,stable.cuts⟩ scan stable.repetitions
    (by simpa only [n] using lim.records) flag
  exact ⟨t,setup.seq go,correct⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MatchingJobKernel
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
def packetRegsBank := baseRegisters++["returnCount"]
def protectedArrays (short : Bool) := baseArrays++["returnWords"]++(if short then suffixBanks nativeNames else [])
theorem JobWorkspace.copy {s t : Env} {short : Bool} {cap : ℕ} {w : Word q} {stream : List ℕ} (h : JobWorkspace s short cap w stream)
    (reg : ∀ k∈packetRegsBank,t.vars k=s.vars k) (arr : ∀ k∈protectedArrays short,t.arrs k=s.arrs k)
    (size : ∀ k,(t.arrs k).length=(s.arrs k).length) : JobWorkspace t short cap w stream := by
  have a (k : String) (mem : k∈baseArrays) := arr k (by simp [protectedArrays,mem])
  have r (k : String) (mem : k∈baseRegisters) := reg k (by simp [packetRegsBank,mem])
  have src := h.base.source
  refine ⟨⟨⟨(r _ (by decide)).trans src.length,src.forward.copy (a _ (by decide)),src.backward.copy (a _ (by decide))⟩,
    h.base.cuts.copy (fun k mem => a k (by simp [baseArrays,mem])),
    h.base.repetitions.frame (r _ (by decide)) (fun k mem => a k (by simp [baseArrays,mem]))⟩,?_,
    (reg _ (by decide)).trans h.count,h.words.copy (arr _ (by simp [protectedArrays])),fun k => by rw [size];exact h.space k⟩
  intro sh
  have sf := h.suffix sh
  have keep (k : String) (mem : k∈suffixBanks nativeNames) := arr k (by simp [protectedArrays,sh,mem])
  exact ⟨⟨sf.index.rank.copy (keep _ (by decide)),sf.index.order.copy (keep _ (by decide)),
    sf.index.heightMin.copy (keep _ (by decide)),sf.index.rankMin.copy (keep _ (by decide))⟩,
    sf.logs.copy (keep _ (by decide)),sf.powers.copy (keep _ (by decide))⟩
theorem JobWorkspace.frame {s t : Env} {short : Bool} {cap B K : ℕ} {w : Word q} {stream : List ℕ} {code : Com}
    (h : JobWorkspace s short cap w stream) (r : Lax808846Proofs.Reasoning.Run B code s t K)
    (safe : preserves code packetRegsBank (protectedArrays short)=true) : JobWorkspace t short cap w stream :=
  h.copy (preserve_vars r safe) (preserve_arrays r safe) (array_length r)
theorem JobWorkspace.set {s : Env} {short : Bool} {cap : ℕ} {w : Word q} {stream : List ℕ} (h : JobWorkspace s short cap w stream)
    (k : String) (x : ℕ) (free : k∉packetRegsBank) : JobWorkspace (s.setVar k x) short cap w stream :=
  h.copy (fun n hn => by have ne : n≠k := fun eq => free (eq ▸ hn);simp [Env.setVar,ne]) (fun _ _ => rfl) (fun _ => rfl)
theorem select_long_native {B cap base : ℕ} (j : BranchJob q) (w : Word q) (s : Env) (data : BaseText s w)
    (atJob : JobAt s base j) (regs : PacketRegs s base j) (valid : j.backwards=true → j.adjacent=false)
    (lim : LongJobLimits B cap base j (orientedText j.backwards w)) (room : ∀ k,cap ≤ (s.arrs k).length) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (selectLong q) s t (longJobTime j w.length+4) ∧ t.vars "jobHit"=(j.check w).toNat := by
  have flag := evalB_condEq (read_scalar regs.back (bool_word _ one)) (evalB_lit (σ := s) one)
  cases b : j.backwards
  · rw [b] at flag lim
    obtain ⟨t,run,ok⟩ := run_long_job_native j w false s data atJob regs b (by simp) lim room
    have cond : (Cond.eq (.var "jobBack") (.lit 1)).evalB B s=some false := flag
    exact ⟨t,(Lax808846Proofs.Reasoning.Run.ite_false (c := runLongJob q true) cond run).mono (by change 4+_ ≤ _;omega),ok⟩
  · rw [b] at flag lim
    obtain ⟨t,run,ok⟩ := run_long_job_native j w true s data atJob regs b (fun _ => valid b) lim room
    have cond : (Cond.eq (.var "jobBack") (.lit 1)).evalB B s=some true := flag
    exact ⟨t,(Lax808846Proofs.Reasoning.Run.ite_true (d := runLongJob q false) cond run).mono (by change 4+_ ≤ _;omega),ok⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem matching_kernel_native {B cap base : ℕ} (short : Bool) (w : Word q) (j : BranchJob q) (stream : List ℕ) (s : Env)
    (ctx : JobWorkspace s short cap w stream) (ptr : s.vars "jobCursor"=base) (atJob : JobAt s base j)
    (bounds : Feasible B cap base short j w) (fit : nextOffset base j < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (matchingKernel q short) s t (kernelTime short j w.length) ∧ JobWorkspace t short cap w stream ∧
      t.vars "nextJob"=nextOffset base j ∧ t.vars "jobHit"=(plannedBit short j w).toNat := by
  obtain ⟨v,setup,regs⟩ := packet_slots_native j s atJob ptr fit
  have work := ctx.frame setup (by cases short <;> decide)
  have atV := atJob.copyTo (setup.frame_arr _ (by decide))
  cases short
  · obtain ⟨valid,lim⟩ := bounds
    have size := lim.textIndex.words
    obtain ⟨t,run,out⟩ := select_long_native j w v work.base atV regs valid lim work.space (by omega)
    exact ⟨t,setup.seq run,work.frame run (by change preserves (selectLong 0) packetRegsBank (protectedArrays false)=true;decide),
      (run.frame_var _ (by change "nextJob"∉(selectLong 0).wvars;decide)).trans regs.next,out⟩
  · obtain ⟨p,rfl,lim⟩ := bounds
    obtain ⟨t,run,out⟩ := run_short_job_native p w v work.base.source (work.suffix rfl) atV regs.first lim work.space
    exact ⟨t,setup.seq run,work.frame run (by change preserves (runShortJob 0) packetRegsBank (protectedArrays true)=true;decide),
      (run.frame_var _ (by change "nextJob"∉(runShortJob 0).wvars;decide)).trans regs.next,out⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.VariablePacketLoop
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
theorem packet_loop_from {B : ℕ} (kernel : Com) (P : Env → Prop) (all : List ℕ) (bits : BranchJob q → Bool) (time : BranchJob q → ℕ)
    (one : 1 < B) (fit : all.length < B) (free : "allHits"∉kernel.wvars)
    (inv : ∀ s,P s→s.vars "returnCount"=all.length ∧ Window s "returnWords" all.length (fun i => all[i.val]))
    (renew : ∀ s a b,P s→P ((s.setVar "allHits" a).setVar "jobCursor" b))
    (legal : BranchJob q → Prop)
    (work : ∀ j,legal j → ∀ base, nextOffset base j ≤ all.length → ∀ s,P s → s.vars "jobCursor"=base → JobAt s base j →
      ∃ t,Lax808846Proofs.Reasoning.Run B kernel s t (time j) ∧ P t ∧ t.vars "nextJob"=nextOffset base j ∧ t.vars "jobHit"=(bits j).toNat)
    (js : List (BranchJob q)) (valid : ∀ j∈js,legal j) (pre : List ℕ) (parts : all=pre++js.flatMap BranchJob.words) (s : Env)
    (ok : P s) (cursor : s.vars "jobCursor"=pre.length) (old : Bool) (found : s.vars "allHits"=old.toNat) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (packetLoop kernel) s t (packetLoopCost time js) ∧ t.vars "allHits"=(old || js.any bits).toNat := by
  induction js generalizing pre s old with
  | nil =>
    have size : pre.length=all.length := by simp_all
    have cond := evalB_condLt (read_scalar cursor (size ▸ fit)) (read_scalar (inv s ok).1 fit)
    have halt := Lax808846Proofs.Reasoning.Run.while_false (c := .seq kernel advancePacket) (cond.trans (congrArg some (by simp [size])))
    exact ⟨s,halt,by simpa using found⟩
  | cons j js ih =>
    let next := pre++j.words
    have split : all=pre++j.words++js.flatMap BranchJob.words := by simpa only [List.flatMap_cons,List.append_assoc] using parts
    have endPos : next.length=nextOffset pre.length j := by rw [next_offset];simp [next]
    have fits : next.length ≤ all.length := by rw [split];simp [next]
    have positive : 0 < j.words.length := by simp [BranchJob.words,Functional.packetWords]
    have lt : pre.length < all.length := by have z : next.length=pre.length+j.words.length := List.length_append;omega
    have cond := evalB_condLt (read_scalar cursor (lt.trans fit)) (read_scalar (inv s ok).1 fit)
    have yes : (Cond.lt (.var "jobCursor") (.var "returnCount")).evalB B s=some true := cond.trans (by simp [lt])
    have stored := job_at (inv s ok).2 pre (js.flatMap BranchJob.words) j split
    obtain ⟨u,item,good,step,answer⟩ := work j (valid _ (by simp)) pre.length (endPos ▸ fits) s ok cursor stored
    have prior := (item.frame_var _ free).trans found
    have value := evalB_bin (op := .or) (read_scalar prior (bool_word _ one)) (read_scalar answer (bool_word _ one))
      (by rw [or_word];exact bool_word _ one)
    rw [or_word] at value
    have put := Lax808846Proofs.Reasoning.Run.assign (x := "allHits") value
    let v := u.setVar "allHits" (old || bits j).toNat
    have pointer : v.vars "nextJob"=next.length := by simpa [v,endPos] using step
    have advance := Lax808846Proofs.Reasoning.Run.assign (x := "jobCursor") (read_scalar pointer (fits.trans_lt fit))
    let z := v.setVar "jobCursor" next.length
    obtain ⟨t,sub,final⟩ := ih (fun x h => valid x (List.mem_cons_of_mem j h)) next split z (renew u _ _ good)
      (by simp [z]) (old || bits j) (by simp [z,v])
    obtain ⟨i,ic,irun⟩ := item.seq (put.seq advance)
    obtain ⟨k,kc,krun⟩ := sub
    refine ⟨t,⟨_,?_,BigStepB.while_true yes irun krun⟩,by simpa only [List.any_cons,Bool.or_assoc] using final⟩
    change i ≤ time j+(4+2) at ic
    change 1+3+i+k ≤ _
    simp only [packetLoopCost,List.map_cons,List.sum_cons] at kc ⊢
    omega
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.MatchingPlanMachine
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem run_plan_native {B cap : ℕ} (short : Bool) (w : Word q) (js : List (BranchJob q)) (s : Env)
    (ctx : JobWorkspace s short cap w (js.flatMap BranchJob.words)) (one : 1 < B)
    (fit : (js.flatMap BranchJob.words).length < B)
    (bounds : ∀ j∈js,∀ base,nextOffset base j ≤ (js.flatMap BranchJob.words).length → Feasible B cap base short j w) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (runPlan q short) s t (4+packetLoopCost (fun j => kernelTime short j w.length) js) ∧
      t.vars "allHits"=(js.any (fun j => plannedBit short j w)).toNat := by
  let stream := js.flatMap BranchJob.words
  have start := Lax808846Proofs.Reasoning.Run.assign (x := "jobCursor") (evalB_lit (σ := s) (show 0 < B by omega))
  let u := s.setVar "jobCursor" 0
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := "allHits") (evalB_lit (σ := u) (show 0 < B by omega))
  let v := u.setVar "allHits" 0
  have ready : JobWorkspace v short cap w stream := (ctx.set _ _ (by decide)).set _ _ (by decide)
  obtain ⟨t,loop,result⟩ := packet_loop_from (matchingKernel q short) (fun g => JobWorkspace g short cap w stream)
    stream (fun j => plannedBit short j w) (fun j => kernelTime short j w.length) one fit
    (by cases short
        · change "allHits"∉(matchingKernel 0 false).wvars;decide
        · change "allHits"∉(matchingKernel 0 true).wvars;decide)
    (fun _ h => ⟨h.count,h.words⟩) (fun _ _ _ h => (h.set _ _ (by decide)).set _ _ (by decide))
    (fun j => j∈js) (fun j hj base inRange g good ptr atJob =>
      matching_kernel_native short w j stream g good ptr atJob (bounds j hj base inRange) (inRange.trans_lt fit))
    js (fun _ h => h) [] rfl v ready (by simp [v,u]) false (by simp [v])
  exact ⟨t,(start.seq (reset.seq loop)).mono (by change 2+(2+_) ≤ _;omega),by simpa using result⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end


open BackreferenceMatching BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine BackreferenceMatching.SubstringIndex.ContextQueries.Native BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM BackreferenceMatching.Repetition BackreferenceMatching.Repetition.IndexRAM Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem solution {q B cap : ℕ} (short : Bool) (w : Word q) (js : List (BranchJob q)) (s : Env)
    (ctx : JobWorkspace s short cap w (js.flatMap BranchJob.words)) (one : 1 < B)
    (fit : (js.flatMap BranchJob.words).length < B)
    (bounds : ∀ j∈js,∀ base,nextOffset base j ≤ (js.flatMap BranchJob.words).length → Feasible B cap base short j w) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (runPlan q short) s t (4+packetLoopCost (fun j => kernelTime short j w.length) js) ∧
      t.vars "allHits"=(js.any (fun j => plannedBit short j w)).toNat :=
  BackreferenceMatching.SubstringIndex.ContextQueries.Native.run_plan_native short w js s ctx one fit bounds
end
